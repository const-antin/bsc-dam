{-# LANGUAGE CPP #-}
{-# LANGUAGE MultiParamTypeClasses, FunctionalDependencies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables, BangPatterns #-}
{-# OPTIONS_GHC -Werror -fwarn-incomplete-patterns #-}
module BinData ( Byte
               , In
               , putBs, putB, putI
               , getN, getB, getI, getPos
               , skipList, skipMap
               , Bin(..)
               , section
               , encode, encodeToHandle, decode, decodeWith, decodeWithHash
               ) where

{- Routines for converting structures to/from byte strings.

   These routines are carefully crafted to avoid three problem scenarios:
   stack overflows due to thunks within a monad, requiring the
   entire binary stream to be built in memory before it can begin to be
   consumed, and losing structure sharing in the generated binary stream.

   Because of these requirements, this module is designed for
   full laziness and includes a facility for tracking shared structures.
   This allows the conversion to run in bounded space because the byte
   stream is generated lazily and the portion of it
   which has been consumed can be reclaimed by the garbage collector
   before the remainder of the stream has been generated.

   When reconstructing a data structure from its byte stream, we do
   not yet meet the goal of bounded space.  Care must be taken to make
   all of the reader routines sufficiently strict to avoid building
   large trees of thunks that are never evaluated.
-}

import ErrorUtil(internalError)

import FStringCompat
import PreIds(idDefaultClock)
import Id
import Position
import VModInfo
import SchedInfo(SchedInfo(..), MethodConflictInfo(..),
                 extractFromMethodConflictInfo)
import Pragma
import ASyntax
import ISyntax
import Wires
import CType
import IntLit
import Undefined
import Prim hiding(PrimArg(..))

import Util(Hash(..), showHash)

import Control.Monad(replicateM, when)
import Data.Array.Base(unsafeRead, unsafeWrite)
import Data.Array.IArray()
import Data.Array.IO(IOArray, IOUArray, newArray_)
import Data.Array.Unsafe(unsafeFreeze)
import Data.Array.Unboxed
import Data.Bits
import Data.IORef
import Data.Word
import Foreign.Marshal.Alloc(alloca, allocaBytes)
import Foreign.Marshal.Utils(copyBytes)
import Foreign.Ptr(Ptr, castPtr, plusPtr)
import Foreign.Storable(peek, peekByteOff, poke, pokeByteOff)
import System.IO(Handle, hPutBuf)
import System.IO.Unsafe(unsafePerformIO)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Unsafe as BSU
import qualified Data.Text as TS
import qualified Data.Text.Encoding as TES
import qualified Data.Map as M
import qualified Data.Map.Strict as MS
import qualified Data.Set as S

type Byte = Word8

{- To reduce the size of the binary stream and preserve shared
   structures, we want to avoid repeatedly emitting identical
   structures into the binary stream.  But we need to do it in
   a way that still allows full laziness.  So examining the entire
   structure to identify all shared structures before writing out
   the data is not a viable option.  Instead, we take the approach
   of converting (lazily) into this intermediate structure which
   distinguishes shared values from the other converted data.  This
   structure has the advantage of being compositional and easy to
   generate in a fully lazy monad with constant stack usage.

   When the final result is extracted from the monad, the shared
   elements are replaced with the binary representation of
   either a tagged value if it is the first time the value
   has been encountered or a tagged index which identifies the
   number of the value if it has been seen before.

   This process can be done piecewise and lazily, which is what we
   want.
 -}

-- -------------------------------------------------------------
-- Structures used to track shared values during writing and reading

data Known k v = Known !Int !(MS.Map k v)
  deriving Show

unknown :: Known k v
unknown = Known 0 MS.empty

-- Cache of known keys and the index assigned to them
type Cache k = Known k Int

-- Buffered direct writer state for Out monad
data BinWriter = BinWriter
  { bwStringCache   :: !(IORef (Cache FString))
  , bwIdCache       :: !(IORef (Cache IdKey))
  , bwPositionCache :: !(IORef (Cache Position))
  , bwTypeCache     :: !(IORef (Cache TypeKey))
  , bwITypeCache    :: !(IORef (Cache ITypeKey))
  , bwBuf           :: !(Ptr Word8)
  , bwPos           :: !(Ptr Int)
  , bwFlush         :: !(Ptr Word8 -> Int -> IO ())
  }

bwBufSize :: Int
bwBufSize = 65536

-- Mutable growing table for shared values during binary decoding (O(1) read & write)
data ReadTable v = ReadTable
  { rtNext :: !(IORef Int)
  , rtCap  :: !(IORef Int)
  , rtArr  :: !(IORef (IOArray Int v))
  }

newReadTable :: Int -> IO (ReadTable v)
newReadTable initCap = do
  nRef <- newIORef 0
  cRef <- newIORef initCap
  arr  <- newArray_ (0, initCap - 1)
  aRef <- newIORef arr
  return (ReadTable nRef cRef aRef)

-- Direct pointer-based reader state for In monad
data BinReader = BinReader
  { brStringTable   :: !(ReadTable FString)
  , brIdTable       :: !(ReadTable Id)
  , brPositionTable :: !(ReadTable Position)
  , brTypeTable     :: !(ReadTable Type)
  , brITypeTable    :: !(ReadTable IType)
  , brBS            :: !BS.ByteString
  , brPtr           :: !(Ptr Word8)
  , brLen           :: !Int
  , brPos           :: !(Ptr Int)
  }

-- We don't use Id as a key since the Eq instance for Id only
-- compares the strings, but we want to distinguish Ids with
-- different properties, positions, etc.
data IdKey = IK !FString !FString !Position ![IdProp]
  deriving (Eq, Ord, Show)

id_key :: Id -> IdKey
id_key i = IK (getIdBase i) (getIdQual i) (getIdPosition i) (getIdProps i)

-- We don't use the Type as a key since the Eq instance for some
-- elements of Type (like TyVar) ignore Kinds in the equaliy test.
data TypeKey = TKV !IdKey !Int !Kind
             | TKC !IdKey !(Maybe Kind) !TISort
             | TKN !Integer !Position
             | TKS !FString !Position
             | TKA !TypeKey !TypeKey
             | TKG !Position !Int
  deriving (Eq, Ord, Show)

type_key :: Type -> TypeKey
type_key (TVar (TyVar i n k))  = TKV (id_key i) n k
type_key (TCon (TyCon i mk s)) = TKC (id_key i) mk s
type_key (TCon (TyNum n p))    = TKN n p
type_key (TCon (TyStr s p))    = TKS s p
type_key (TAp t1 t2)           = TKA (type_key t1) (type_key t2)
type_key (TGen p n)            = TKG p n
type_key (TDefMonad _) = internalError $ "BinData.type_key: TDefMonad"

-- We don't use the IType as a key since the Eq instance for some
-- variants (like ITForAll) ignore Kinds in the equality test.
data ITypeKey = ITKF !IdKey !IKind !ITypeKey
              | ITKA !ITypeKey !ITypeKey
              | ITKV !IdKey
              | ITKC !IdKey !IKind !TISort
              | ITKN !Integer
              | ITKS !FString
  deriving (Eq, Ord, Show)

itype_key :: IType -> ITypeKey
itype_key (ITForAll i k t) = ITKF (id_key i) k (itype_key t)
itype_key (ITAp t1 t2)     = ITKA (itype_key t1) (itype_key t2)
itype_key (ITVar i)        = ITKV (id_key i)
itype_key (ITCon i k s)    = ITKC (id_key i) k s
itype_key (ITNum n)        = ITKN n
itype_key (ITStr s)        = ITKS s

-- -------------------------------------------------------------
-- The Out monad streams bytes directly into a 64 KB buffer

newtype Out a = Out { unOut :: BinWriter -> IO a }

instance Functor Out where
  {-# INLINE fmap #-}
  fmap f (Out g) = Out $ \bw -> fmap f (g bw)

instance Applicative Out where
  {-# INLINE pure #-}
  pure x = Out $ \_ -> pure x
  {-# INLINE (<*>) #-}
  Out f <*> Out x = Out $ \bw -> do
    fn <- f bw
    a <- x bw
    pure (fn a)
  {-# INLINE (*>) #-}
  Out a *> Out b = Out $ \bw -> a bw >> b bw

instance Monad Out where
  {-# INLINE return #-}
  return = pure
  {-# INLINE (>>=) #-}
  Out a >>= f = Out $ \bw -> do
    x <- a bw
    unOut (f x) bw
  {-# INLINE (>>) #-}
  (>>) = (*>)

-- Insert one byte into the byte stream
{-# INLINE putB #-}
putB :: Byte -> Out ()
putB !b = Out $ \bw -> do
  let !posPtr = bwPos bw
  !pos <- peek posPtr
  pokeByteOff (bwBuf bw) pos b
  let !pos' = pos + 1
  if pos' >= bwBufSize
    then do
      bwFlush bw (bwBuf bw) pos'
      poke posPtr 0
    else poke posPtr pos'

-- Insert some bytes into the byte stream
{-# INLINE putBs #-}
putBs :: [Byte] -> Out ()
putBs = mapM_ putB

-- Insert a strict ByteString directly into the byte buffer
putByteString :: BS.ByteString -> Out ()
putByteString bs
  | BS.null bs = return ()
  | otherwise = Out $ \bw -> do
      let !posPtr = bwPos bw
      !pos <- peek posPtr
      BSU.unsafeUseAsCStringLen bs $ \(srcPtr, len) ->
        if pos + len < bwBufSize
          then do
            copyBytes (bwBuf bw `plusPtr` pos) (castPtr srcPtr) len
            poke posPtr (pos + len)
          else do
            when (pos > 0) $ do
              bwFlush bw (bwBuf bw) pos
              poke posPtr 0
            if len >= bwBufSize
              then bwFlush bw (castPtr srcPtr) len
              else do
                copyBytes (bwBuf bw) (castPtr srcPtr) len
                poke posPtr len

-- Insert an Int value (between 0 and 255) into the byte stream
{-# INLINE putI #-}
putI :: Int -> Out ()
putI !n = if (n >= 0) && (n < 256)
          then putB (fromIntegral n)
          else internalError $ "BinData.putI value out of range: " ++ (show n)

{-# INLINE section #-}
section :: String -> Out () -> Out ()
section _ action = action

{-# INLINE writeShared #-}
writeShared :: (Ord k, Bin v) => (BinWriter -> IORef (Cache k)) -> k -> v -> Out ()
writeShared getRef !k x = Out $ \bw -> do
  let !ref = getRef bw
  Known !n !m <- readIORef ref
  case MS.lookup k m of
    Just !idx -> unOut (putI 1 >> writeBytes idx) bw
    Nothing -> do
      let !n' = n + 1
          !m' = MS.insert k n m
      writeIORef ref (Known n' m')
      unOut (putI 0 >> writeBytes x) bw

-- -------------------------------------------------------------
-- The In monad parses directly from a pinned ByteString pointer with O(1) shared tables

newtype In a = In { unIn :: BinReader -> IO a }

instance Functor In where
  {-# INLINE fmap #-}
  fmap f (In g) = In $ \br -> fmap f (g br)

instance Applicative In where
  {-# INLINE pure #-}
  pure x = In $ \_ -> pure x
  {-# INLINE (<*>) #-}
  In f <*> In x = In $ \br -> do
    fn <- f br
    a <- x br
    pure (fn a)
  {-# INLINE (*>) #-}
  In a *> In b = In $ \br -> a br >> b br

instance Monad In where
  {-# INLINE return #-}
  return = pure
  {-# INLINE (>>=) #-}
  In v >>= f = In $ \br -> do
    x <- v br
    unIn (f x) br
  {-# INLINE (>>) #-}
  (>>) = (*>)

getN :: Int -> In [Byte]
getN n = replicateM n getB

{-# INLINE getB #-}
getB :: In Byte
getB = In $ \br -> do
  let !posPtr = brPos br
  !pos <- peek posPtr
  if pos >= brLen br
    then internalError "BinData.getB: unexpected end of byte stream"
    else do
      !b <- peekByteOff (brPtr br) pos
      poke posPtr (pos + 1)
      return b

{-# INLINE getBS #-}
getBS :: Int -> In BS.ByteString
getBS !n = In $ \br -> do
  let !posPtr = brPos br
  !pos <- peek posPtr
  let !end = pos + n
  if n < 0 || end > brLen br
    then internalError "BinData.getBS: unexpected end of byte stream"
    else do
      poke posPtr end
      return $! BS.take n (BS.drop pos (brBS br))

-- get an Int value (between 0 and 255)
{-# INLINE getI #-}
getI :: In Int
getI = In $ \br -> do
  !b <- unIn getB br
  return (fromIntegral b)

{-# INLINE getPos #-}
getPos :: In Int
getPos = In $ \br -> peek (brPos br)

-- ------------------------------------------------------------------
-- Direct pointer-based shared-table reader (avoids Shared dictionary passing,
-- (idx, undefined) tuple allocation, and monadic bind overhead on hot lookups).

growReadTable :: ReadTable v -> Int -> IO ()
growReadTable tbl !cap = do
  let !newCap = cap * 2
  oldArr <- readIORef (rtArr tbl)
  newArr <- newArray_ (0, newCap - 1)
  let copyLoop !i
        | i >= cap = return ()
        | otherwise = do
            v <- unsafeRead oldArr i
            unsafeWrite newArr i v
            copyLoop (i + 1)
  copyLoop 0
  writeIORef (rtArr tbl) newArr
  writeIORef (rtCap tbl) newCap

readSharedTbl :: (BinReader -> ReadTable v) -> In v -> In v
readSharedTbl getTbl (In readV) = In (readSharedRaw getTbl readV)

readSharedRaw :: (BinReader -> ReadTable v) -> (BinReader -> IO v) -> BinReader -> IO v
readSharedRaw getTbl readV br = do
  let !posPtr = brPos br
  !pos <- peek posPtr
  if pos >= brLen br
    then internalError "BinData.readShared: unexpected end of byte stream"
    else do
      !tag <- peekByteOff (brPtr br) pos :: IO Word8
      poke posPtr (pos + 1)
      let !tbl = getTbl br
      case tag of
        1 -> do
          !idx <- readIntRaw br
          !n <- readIORef (rtNext tbl)
          if idx < 0 || idx >= n
            then internalError $ "BinData.lookupIdx: invalid index " ++ show idx
            else do
              arr <- readIORef (rtArr tbl)
              unsafeRead arr idx
        0 -> do
          !n <- readIORef (rtNext tbl)
          !cap <- readIORef (rtCap tbl)
          when (n >= cap) $ growReadTable tbl cap
          writeIORef (rtNext tbl) (n + 1)
          v <- readV br
          arr <- readIORef (rtArr tbl)
          unsafeWrite arr n v
          return v
        _ -> internalError $ "BinData.readShared: invalid tag " ++ show tag

-- ------------------------------------------------------------------
-- The Bin typeclass defines automatic conversions to/from a
-- byte stream.  We include instances for common types.

class Bin a where
  -- these support sharing for some data types
  toBin :: a -> Out ()
  fromBin :: In a

  -- these are direct binary write/read with no sharing
  -- (although sub-structures may be shared)
  writeBytes :: a -> Out ()
  readBytes :: In a

  -- default definitions for toBin & fromBin provide no sharing
  toBin   = writeBytes
  fromBin = readBytes


instance Bin Word8 where
  writeBytes c = putB c
  readBytes    = getB

instance Bin Bool where
  writeBytes False = putI 0
  writeBytes True  = putI 1
  readBytes = do i <- getI
                 case i of
                   0 -> return False
                   1 -> return True
                   n -> internalError $ "BinData.Bin(Bool).readBytes: " ++ show n

instance Bin Double where
  writeBytes i = do let (m,n) = decodeFloat i
                    toBin m; toBin n
  readBytes = do m <- fromBin; n <- fromBin; return (encodeFloat m n)

readIntRaw :: BinReader -> IO Int
readIntRaw br = do
    let !posPtr = brPos br
        !len = brLen br
        !ptr = brPtr br
    !pos0 <- peek posPtr
    go ptr len posPtr pos0 0
  where
    go :: Ptr Word8 -> Int -> Ptr Int -> Int -> Int -> IO Int
    go !ptr !len !posPtr !pos !acc
      | pos >= len = internalError "BinData.Bin(Int).readBytes: unexpected end of byte stream"
      | otherwise = do
          !b <- peekByteOff ptr pos :: IO Word8
          let !pos' = pos + 1
          if b == endPos
            then do poke posPtr pos'; return acc
            else if b == endNeg
                   then do poke posPtr pos'; return (-acc)
                   else go ptr len posPtr pos' (acc * 254 + fromIntegral b)

readIntegerRaw :: BinReader -> IO Integer
readIntegerRaw br = do
    let !posPtr = brPos br
        !len = brLen br
        !ptr = brPtr br
    !pos0 <- peek posPtr
    goSmall ptr len posPtr pos0 0 0
  where
    goSmall :: Ptr Word8 -> Int -> Ptr Int -> Int -> Int -> Int -> IO Integer
    goSmall !ptr !len !posPtr !pos !digits !acc
      | pos >= len = internalError "BinData.Bin(Integer).readBytes: unexpected end of byte stream"
      | otherwise = do
          !b <- peekByteOff ptr pos :: IO Word8
          let !pos' = pos + 1
          if b == endPos
            then do poke posPtr pos'; return $! toInteger acc
            else if b == endNeg
                   then do poke posPtr pos'; return $! toInteger (-acc)
                   else if digits < (7 :: Int)
                          then goSmall ptr len posPtr pos' (digits + 1) (acc * 254 + fromIntegral b)
                          else goBig ptr len posPtr pos' (toInteger acc * baseI + toInteger b)
    goBig :: Ptr Word8 -> Int -> Ptr Int -> Int -> Integer -> IO Integer
    goBig !ptr !len !posPtr !pos !acc
      | pos >= len = internalError "BinData.Bin(Integer).readBytes: unexpected end of byte stream"
      | otherwise = do
          !b <- peekByteOff ptr pos :: IO Word8
          let !pos' = pos + 1
          if b == endPos
            then do poke posPtr pos'; return acc
            else if b == endNeg
                   then do poke posPtr pos'; return (-acc)
                   else goBig ptr len posPtr pos' (acc * baseI + toInteger b)

instance Bin Int where
  {-# INLINE writeBytes #-}
  writeBytes !i
    | i == 0 = putB endPos
    | i > 0 && i < 254 = putB (fromIntegral i) >> putB endPos
    | i >= 254 && i < 64516 =
        let (q, r) = quotRem i 254
        in putB (fromIntegral q) >> putB (fromIntegral r) >> putB endPos
    | otherwise = writeBytes (toInteger i)
  readBytes = In readIntRaw

instance Bin Integer where
  writeBytes i
    | i == 0 = putB endPos
    | i > 0 && i < 254 = putB (fromInteger i) >> putB endPos
    | i < 0 = putBs (emit (-i) [endNeg])
    | otherwise = putBs (emit i [endPos])
    where emit 0 bs = bs
          emit n bs = let (q, r) = quotRem n baseI
                      in emit q (fromInteger r : bs)
  readBytes = In readIntegerRaw

endNeg, endPos :: Word8
endNeg = 255
endPos = 254
baseI :: Integer
baseI = 254

-- Write a Word32 value as 4 bytes with LSB first
instance Bin Word32 where
  writeBytes x = do
    putB (fromIntegral (x .&. 255))
    putB (fromIntegral ((shiftR x 8) .&. 255))
    putB (fromIntegral ((shiftR x 16) .&. 255))
    putB (fromIntegral ((shiftR x 24) .&. 255))
  {-# INLINE readBytes #-}
  readBytes = In $ \br -> do
    let !posPtr = brPos br
    !pos <- peek posPtr
    if pos + 4 > brLen br
      then internalError "BinData.Bin(Word32).readBytes: unexpected end of byte stream"
      else do
        let !ptr = brPtr br
        b0 <- peekByteOff ptr pos       :: IO Word8
        b1 <- peekByteOff ptr (pos + 1) :: IO Word8
        b2 <- peekByteOff ptr (pos + 2) :: IO Word8
        b3 <- peekByteOff ptr (pos + 3) :: IO Word8
        poke posPtr (pos + 4)
        return $! (fromIntegral b0)
              .|. (shiftL (fromIntegral b1) 8)
              .|. (shiftL (fromIntegral b2) 16)
              .|. (shiftL (fromIntegral b3) 24)

-- Fast direct-pointer reader for BitMatrix (UArray Int Word32) avoiding
-- replicateM thunk chains and intermediate [Word32] list allocation.
instance {-# OVERLAPPING #-} Bin (UArray Int Word32) where
  writeBytes x = let (lo,hi) = bounds x
                 in if (lo /= 0)
                    then internalError "BinData.Bin(UArray Int Word32).writeBytes: not 0-indexed"
                    else do toBin (toInteger (hi+1))
                            mapM_ toBin (elems x)
  readBytes = In $ \br -> do
    !len <- readIntRaw br
    if len <= 0
      then return $ listArray (0, len - 1) []
      else do
        let !posPtr = brPos br
        !pos0 <- peek posPtr
        let !bytesNeeded = len * 4
        if pos0 + bytesNeeded > brLen br
          then internalError "BinData.Bin(UArray Int Word32).readBytes: unexpected end of byte stream"
          else do
            marr <- newArray_ (0, len - 1) :: IO (IOUArray Int Word32)
            let !ptr = brPtr br
                go :: Ptr Word8 -> Int -> Int -> Int -> IO ()
                go !p !l !i !off
                  | i >= l = return ()
                  | otherwise = do
                      b0 <- peekByteOff p off       :: IO Word8
                      b1 <- peekByteOff p (off + 1) :: IO Word8
                      b2 <- peekByteOff p (off + 2) :: IO Word8
                      b3 <- peekByteOff p (off + 3) :: IO Word8
                      let !w = (fromIntegral b0)
                           .|. (shiftL (fromIntegral b1) 8)
                           .|. (shiftL (fromIntegral b2) 16)
                           .|. (shiftL (fromIntegral b3) 24)
                      unsafeWrite marr i w
                      go p l (i + 1) (off + 4)
            go ptr len 0 pos0
            poke posPtr (pos0 + bytesNeeded)
            unsafeFreeze marr

-- For list types, we use a representation
-- where each non-nil element is given a 1 prefix and the
-- nil element is represented by 0.  This is not as
-- space-efficient as a length + bytes representation, but
-- it has better laziness properties.
readListRaw :: forall a. (BinReader -> IO a) -> BinReader -> IO [a]
readListRaw readElem br = go (brPtr br) (brLen br) (brPos br) []
  where
    go :: Ptr Word8 -> Int -> Ptr Int -> [a] -> IO [a]
    go !ptr !len !posPtr acc = do
      !pos <- peek posPtr
      if pos >= len
        then internalError "BinData.Bin([a]).readBytes: unexpected end of byte stream"
        else do
          !tag <- peekByteOff ptr pos :: IO Word8
          poke posPtr (pos + 1)
          case tag of
            0 -> return $! case acc of { [] -> []; _ -> reverse acc }
            1 -> do x <- readElem br
                    go ptr len posPtr (x : acc)
            n -> internalError $ "BinData.Bin([a]).readBytes: " ++ show n

instance {-# OVERLAPPABLE #-} (Bin a) => Bin [a] where
  {-# INLINE writeBytes #-}
  writeBytes = go
    where
      go []     = putB 0
      go (x:xs) = putB 1 >> toBin x >> go xs
  readBytes = In (readListRaw (unIn fromBin))

-- For array types, we use a length + values representation
instance {-# OVERLAPPABLE #-} (IArray arr a, Ix i, Num i, Integral i, Bin a) => Bin (arr i a) where
  writeBytes x = let (lo,hi) = bounds x
                 in if (lo /= 0)
                    then internalError $ "BinData.Bin(Array).writeBytes: not 0-indexed"
                    else do toBin (toInteger (hi+1))
                            mapM_ toBin (elems x)
  readBytes = do len <- fromBin
                 xs <- replicateM (fromInteger len) fromBin
                 return $ listArray (0,fromInteger (len-1)) xs

instance {-# OVERLAPPING #-} (Bin a, Bin b) => Bin (a,b) where
  writeBytes (x,y) = do { toBin x; toBin y }
  readBytes = do x <- fromBin
                 y <- fromBin
                 return (x,y)

instance (Bin a, Bin b, Bin c) => Bin (a,b,c) where
  writeBytes (x,y,z) = do { toBin x; toBin y; toBin z }
  readBytes = do x <- fromBin
                 y <- fromBin
                 z <- fromBin
                 return (x,y,z)

instance (Bin a, Bin b, Bin c, Bin d) => Bin (a,b,c,d) where
  writeBytes (w,x,y,z) = do { toBin w; toBin x; toBin y; toBin z }
  readBytes = do w <- fromBin
                 x <- fromBin
                 y <- fromBin
                 z <- fromBin
                 return (w,x,y,z)

instance {-# OVERLAPPABLE #-} (Bin a) => Bin (Maybe a) where
  writeBytes Nothing  = putI 0
  writeBytes (Just x) = do { putI 1; toBin x }
  readBytes = do i <- getI
                 case i of
                   0 -> return Nothing
                   1 -> do { x <- fromBin; return (Just x) }
                   n -> internalError $ "BinData.Bin(Maybe a).readBytes: " ++ show n
instance Bin () where
  writeBytes () = return ()
  readBytes     = return ()

instance (Bin a, Bin b) => Bin (Either a b) where
  writeBytes (Left x)  = do { putI 0; toBin x }
  writeBytes (Right y) = do { putI 1; toBin y }
  readBytes = do i <- getI
                 case i of
                   0 -> do { x <- fromBin; return (Left x) }
                   1 -> do { y <- fromBin; return (Right y) }
                   n -> internalError $ "BinData.Bin(Either a b).readBytes: " ++ show n

instance (Ord a, Bin a, Bin b) => Bin (M.Map a b) where
    writeBytes omap = toBin (M.toList omap)
    readBytes       = do { ms <- fromBin; return (M.fromDistinctAscList ms) }

instance (Ord a, Bin a) => Bin (S.Set a) where
    writeBytes set = toBin (S.toList set)
    readBytes      = do { ss <- fromBin; return (S.fromDistinctAscList ss) }

-- ---------
-- Bin Ids, Positions, etc.

instance Bin FString where
  writeBytes = writeBytes . getFString
  readBytes = mkFString <$> readBytes
  -- FStrings are shared
  toBin s = writeShared bwStringCache s s
  fromBin = readSharedTbl brStringTable readBytes

instance {-# OVERLAPPABLE #-} Bin String where
    writeBytes fs = do let bs = TES.encodeUtf8 $ TS.pack fs
                       writeBytes (BS.length bs)
                       putByteString bs
    readBytes     = do len <- fromBin
                       bs <- getBS len
                       return (TS.unpack (TES.decodeUtf8 bs))

instance Bin Position where
    writeBytes (Position fs l c is_stdlib) = section "Position" $ do
        toBin fs
        toBin l
        toBin c
        toBin is_stdlib
    readBytes = do
        fs <- fromBin
        l <- fromBin
        c <- fromBin
        is_stdlib <- fromBin
        return (mkPositionFull fs l c is_stdlib)

    -- Positions are shared
    toBin p = writeShared bwPositionCache p p
    fromBin = readSharedTbl brPositionTable readBytes

instance Bin Id where
    writeBytes i = section "Id" $
                   do let (mfs,fs) = getIdFStrings i
                      toBin (getIdPosition i)
                      toBin mfs
                      toBin fs
                      toBin (getIdProps i)
    readBytes = do pos <- fromBin
                   mfs <- fromBin
                   fs <- fromBin
                   props <- fromBin
                   return (setIdProps (mkQId pos mfs fs) props)

    -- Ids are shared
    toBin i = writeShared bwIdCache (id_key i) i
    fromBin = readSharedTbl brIdTable readBytes

instance Bin IdProp where
    writeBytes IdPCanFire         = putI 0
    writeBytes IdPWillFire        = putI 1
    writeBytes IdPProbe           = putI 2
    writeBytes IdPInternal        = putI 4
    writeBytes IdPReady           = putI 5
    writeBytes IdPGeneratedIfc    = putI 7
    writeBytes IdPMeth            = putI 9
    writeBytes IdPCommutativeTCon = putI 14
    writeBytes IdP_enable         = putI 15
    writeBytes IdP_keep           = putI 17
    writeBytes IdPRule            = putI 18
    writeBytes IdPSplitRule       = putI 19
    writeBytes IdPDict            = putI 20
    writeBytes IdPRenaming        = putI 21
    writeBytes IdP_hide           = putI 22
    writeBytes IdP_hide_all       = putI 23
    writeBytes IdP_suffixed       = putI 24
    writeBytes (IdP_SuffixCount count)
                                  = do putI 25 ; toBin count
    writeBytes IdP_bad_name       = putI 26
    writeBytes IdP_from_rhs       = putI 27
    writeBytes IdP_signed         = putI 28
    writeBytes IdP_NakedInst      = putI 30
    writeBytes (IdPDisplayName name)
                                  = do putI 31 ; toBin name
    writeBytes (IdP_TypeJoin a b) = do putI 32 ; toBin a ; toBin b
    writeBytes IdP_keepEvenUnused = putI 33
    writeBytes IdPMethodPredicate = putI 34
    writeBytes (IdPInlinedPositions poss)
                                  = do putI 35 ; toBin poss
    writeBytes IdPParserGenerated = putI 36
    writeBytes IdPIncoherent      = putI 37
    readBytes = do
        i <- getI
        case i of
          0  -> return IdPCanFire
          1  -> return IdPWillFire
          2  -> return IdPProbe
          4  -> return IdPInternal
          5  -> return IdPReady
          7  -> return IdPGeneratedIfc
          9  -> return IdPMeth
          14 -> return IdPCommutativeTCon
          15 -> return IdP_enable
          17 -> return IdP_keep
          18 -> return IdPRule
          19 -> return IdPSplitRule
          20 -> return IdPDict
          21 -> return IdPRenaming
          22 -> return IdP_hide
          23 -> return IdP_hide_all
          24 -> return IdP_suffixed
          25 -> do k <- fromBin; return (IdP_SuffixCount k)
          26 -> return IdP_bad_name
          27 -> return IdP_from_rhs
          28 -> return IdP_signed
          30 -> return IdP_NakedInst
          31 -> do k <- fromBin; return (IdPDisplayName k)
          32 -> do a <- fromBin; b <- fromBin; return $ IdP_TypeJoin a b
          33 -> return IdP_keepEvenUnused
          34 -> return IdPMethodPredicate
          35 -> do poss <- fromBin; return (IdPInlinedPositions poss)
          36 -> return IdPParserGenerated
          37 -> return IdPIncoherent
          n  -> internalError $ "BinData.Bin(IdProp).readBytes: " ++ show n


-- ---------
-- Bin PProp, Pragmas, etc.

instance Bin PProp where
    writeBytes (PPverilog)              = putI 0
    writeBytes (PPalwaysReady ms)       = do putI 1; toBin ms
    writeBytes (PPalwaysEnabled ms)     = do putI 2; toBin ms
    writeBytes (PPscanInsert i)         = do putI 4; toBin i
    writeBytes (PPbitBlast)             = putI 5
    writeBytes (PPCLK s)                = do putI 6; toBin s
    writeBytes (PPRSTN s)               = do putI 7; toBin s
    writeBytes (PPoptions os)           = do putI 8; toBin os
    writeBytes (PPmethod_scheduling si) = do putI  9; toBin si
    -- 11 is obsolete (used to be PPgate_default_clock)
    writeBytes (PPgate_input_clocks cs) = do putI 12; toBin cs
    writeBytes (PPdoc txt)              = do putI 13; toBin txt
    writeBytes (PPperf_spec ranks)      = do putI 14; toBin ranks
    writeBytes (PPenabledWhenReady ms)  = do putI 15; toBin ms
    writeBytes (PPparam is)             = do putI 16; toBin is
    writeBytes (PPforeignImport i)      = do putI 17; toBin i
    writeBytes (PPinst_name i)          = do putI 18; toBin i
    writeBytes (PPclock_family is)      = do putI 19; toBin is
    writeBytes (PPclock_ancestors ils)  = do putI 20; toBin ils
    writeBytes (PPGATE s)               = do putI 21; toBin s
    writeBytes (PPclock_osc ps)         = do putI 22; toBin ps
    writeBytes (PPclock_gate ps)        = do putI 23; toBin ps
    writeBytes (PPgate_inhigh is)       = do putI 24; toBin is
    writeBytes (PPgate_unused is)       = do putI 25; toBin is
    writeBytes (PPreset_port ps)        = do putI 26; toBin ps
    writeBytes (PParg_param ps)         = do putI 27; toBin ps
    writeBytes (PParg_port ps)          = do putI 28; toBin ps
    writeBytes (PParg_clocked_by ps)    = do putI 29; toBin ps
    writeBytes (PParg_reset_by ps)      = do putI 30; toBin ps
    writeBytes (PPdeprecate txt)        = do putI 31; toBin txt
    writeBytes (PPinst_hide)            = putI 32
    writeBytes (PPinst_hide_all)        = putI 33
    readBytes = do
        i <- getI
        case i of
          0  -> return PPverilog
          1  -> do ms <- fromBin; return (PPalwaysReady ms)
          2  -> do ms <- fromBin; return (PPalwaysEnabled ms)
          4  -> do i <- fromBin; return (PPscanInsert i)
          5  -> return PPbitBlast
          6  -> do i <- fromBin; return (PPCLK i)
          7  -> do i <- fromBin; return (PPRSTN i)
          8  -> do os <- fromBin; return (PPoptions os)
          9  -> do si <- fromBin; return (PPmethod_scheduling si)
          -- for backward compatibility (used to be PPgate_default_clock)
          11 -> return (PPgate_input_clocks [idDefaultClock])
          12 -> do cs <- fromBin; return (PPgate_input_clocks cs)
          13 -> do txt <- fromBin; return (PPdoc txt)
          14 -> do ranks <- fromBin; return (PPperf_spec ranks)
          15 -> do ms <- fromBin; return (PPenabledWhenReady ms)
          16 -> do is <- fromBin; return (PPparam is)
          17 -> do i <- fromBin; return (PPforeignImport i)
          18 -> do i <- fromBin; return (PPinst_name i)
          19 -> do is <- fromBin; return (PPclock_family is)
          20 -> do ils <- fromBin; return (PPclock_ancestors ils)
          21 -> do i <- fromBin; return (PPGATE i)
          22 -> do ps <- fromBin; return (PPclock_osc ps)
          23 -> do ps <- fromBin; return (PPclock_gate ps)
          24 -> do is <- fromBin; return (PPgate_inhigh is)
          25 -> do is <- fromBin; return (PPgate_unused is)
          26 -> do ps <- fromBin; return (PPreset_port ps)
          27 -> do ps <- fromBin; return (PParg_param ps)
          28 -> do ps <- fromBin; return (PParg_port ps)
          29 -> do ps <- fromBin; return (PParg_clocked_by ps)
          30 -> do ps <- fromBin; return (PParg_reset_by ps)
          31 -> do txt <- fromBin; return (PPdeprecate txt)
          32 -> return PPinst_hide
          33 -> return PPinst_hide_all
          n  -> internalError $ "BinData.Bin(PProp).readBytes: " ++ show n

instance Bin PPnm where
    writeBytes (PPnmOne i) = do putI 0; toBin i
    writeBytes (PPnmArray i h l) = do putI 1; toBin i; toBin h; toBin l
    readBytes = do
        i <- getI
        case i of
          0 -> do i <- fromBin; return (PPnmOne i)
          1 -> do i <- fromBin; h <- fromBin; l <- fromBin; return (PPnmArray i h l)
          n -> internalError $ "BinData.Bin(PPnm).readBytes: " ++ show n

instance Bin IfcPragma where
    writeBytes (PIArgNames ids)     = do putI 0 ; toBin ids
    writeBytes (PIPrefixStr fs)     = do putI 1 ; toBin fs
    writeBytes (PIRdySignalName fs) = do putI 2 ; toBin fs
    writeBytes (PIEnSignalName fs)  = do putI 3 ; toBin fs
    writeBytes (PIResultName fs)    = do putI 4 ; toBin fs
    writeBytes (PIAlwaysRdy )       = putI 5
    writeBytes (PIAlwaysEnabled )   = putI 6
    readBytes = do
        i <- getI
        case i of
          0 -> do ids <- fromBin; return (PIArgNames ids )
          1 -> do fs <- fromBin;  return (PIPrefixStr fs)
          2 -> do fs <- fromBin;  return (PIRdySignalName fs)
          3 -> do fs <- fromBin;  return (PIEnSignalName fs)
          4 -> do fs <- fromBin;  return (PIResultName fs)
          5 -> do                 return (PIAlwaysRdy )
          6 -> do                 return (PIAlwaysEnabled)
          n -> internalError $ "BinData.Bin(IfcPragms).readBytes: " ++ show n

instance Bin RulePragma where
    writeBytes RPfireWhenEnabled                = putI 0
    writeBytes RPnoImplicitConditions           = putI 1
    writeBytes RPaggressiveImplicitConditions   = putI 2
    writeBytes RPconservativeImplicitConditions = putI 3
    writeBytes RPnoWarn                         = putI 4
    writeBytes RPwarnAllConflicts                  = putI 5
    writeBytes RPcanScheduleFirst               = putI 6
    writeBytes RPclockCrossingRule              = putI 7
    writeBytes (RPdoc txt)                      = do putI 8; toBin txt
    writeBytes RPhide                           = putI 9
    readBytes = do tag <- getI
                   case tag of
                     0 -> return RPfireWhenEnabled
                     1 -> return RPnoImplicitConditions
                     2 -> return RPaggressiveImplicitConditions
                     3 -> return RPconservativeImplicitConditions
                     4 -> return RPnoWarn
                     5 -> return RPwarnAllConflicts
                     6 -> return RPcanScheduleFirst
                     7 -> return RPclockCrossingRule
                     8 -> do txt <- fromBin; return (RPdoc txt)
                     9 -> return RPhide
                     n -> internalError $ "BinData.Bin(RulePragma).readBytes: " ++ show n

instance (Bin t, Ord t) => Bin (SchedulePragma t) where
    writeBytes (SPUrgency i)           = do putI 0; toBin i
    writeBytes (SPExecutionOrder i)    = do putI 1; toBin i
    writeBytes (SPPreempt ids1 ids2)   = do putI 2; toBin ids1; toBin ids2
    writeBytes (SPSchedule si)         = do putI 3; toBin si
    writeBytes (SPMutuallyExclusive i) = do putI 4; toBin i
    writeBytes (SPConflictFree i)      = do putI 5; toBin i
    readBytes = do tag <- getI
                   case tag of
                     0 -> do i <- fromBin; return (SPUrgency i)
                     1 -> do i <- fromBin; return (SPExecutionOrder i)
                     2 -> do ids1 <- fromBin; ids2 <- fromBin
                             return (SPPreempt ids1 ids2)
                     3 -> do si <- fromBin; return (SPSchedule si)
                     4 -> do i <- fromBin; return (SPMutuallyExclusive i)
                     5 -> do i <- fromBin; return (SPConflictFree i)
                     n -> internalError $ "BinData.Bin(SchedulePragma).readBytes: " ++ show n

-- ----------
-- Bin AClockDomain

instance Bin ClockDomain where
    writeBytes cd = toBin (writeClockDomain cd)
    readBytes     = do { i <- fromBin; return (readClockDomain i) }

instance Bin AClock where
    writeBytes (AClock osc gate) = do toBin osc; toBin gate
    readBytes = do osc <- fromBin
                   gate <- fromBin
                   return (AClock osc gate)

-- ----------
-- Bin AReset

instance Bin ResetId where
    writeBytes cd = toBin (writeResetId cd)
    readBytes = do { i <- fromBin; return (readResetId i) }

instance Bin AReset where
    writeBytes (AReset wire) = toBin wire
    readBytes = do { wire <- fromBin; return (AReset wire) }

-- ----------
-- Bin AInout

instance Bin AInout where
    writeBytes (AInout wire) = toBin wire
    readBytes = do { wire <- fromBin; return (AInout wire) }

-- ----------
-- Bin VWireInfo

instance Bin VWireInfo where
    writeBytes (WireInfo clk rst args) = do toBin clk; toBin rst; toBin args
    readBytes = do clk <- fromBin
                   rst <- fromBin
                   args <- fromBin
                   return (WireInfo clk rst args)

instance Bin VClockInfo where
    writeBytes (ClockInfo in_cs out_cs as ss) =
        do toBin in_cs; toBin out_cs; toBin as; toBin ss
    readBytes = do in_cs <- fromBin
                   out_cs <- fromBin
                   as <- fromBin
                   ss <- fromBin;
                   return (ClockInfo in_cs out_cs as ss)

instance Bin VResetInfo where
    writeBytes (ResetInfo in_rs out_rs) = do toBin in_rs; toBin out_rs
    readBytes = do in_rs <- fromBin
                   out_rs <- fromBin
                   return (ResetInfo in_rs out_rs)

instance Bin VArgInfo where
    writeBytes (Param a)    = do putI 0; toBin a
    writeBytes (Port a b c) = do putI 1; toBin a; toBin b; toBin c
    writeBytes (ClockArg a) = do putI 2; toBin a
    writeBytes (ResetArg a) = do putI 3; toBin a
    writeBytes (InoutArg a b c) = do putI 4; toBin a; toBin b; toBin c
    readBytes = do
        i <- getI
        case i of
          0 -> do a <- fromBin; return (Param a)
          1 -> do a <- fromBin; b <- fromBin; c <- fromBin; return (Port a b c)
          2 -> do a <- fromBin; return (ClockArg a)
          3 -> do a <- fromBin; return (ResetArg a)
          4 -> do a <- fromBin; b <- fromBin; c <- fromBin;
                  return (InoutArg a b c)
          n -> internalError $ "BinData.Bin(VArgInfo).readBytes: " ++ show n

instance Bin VName where
    writeBytes (VName s) = toBin s
    readBytes = do { s <- fromBin; return (VName s) }

-- ----------
-- Bin AType

instance Bin AType where
    writeBytes (ATBit sz)         = do putI 0; toBin sz
    writeBytes (ATString sz)      = do putI 1; toBin sz
    writeBytes (ATReal)           = do putI 2;
    writeBytes (ATArray sz t)     = do putI 3; toBin sz; toBin t
    writeBytes (ATAbstract i szs) = do putI 4; toBin i; toBin szs
    writeBytes (ATTuple ts)       = do putI 5; toBin ts
    readBytes = do
        i <- getI
        case i of
          0 -> do sz <- fromBin; return (ATBit sz)
          1 -> do sz <- fromBin; return (ATString sz)
          2 -> do return ATReal
          3 -> do sz <- fromBin; t <- fromBin; return (ATArray sz t)
          4 -> do i <- fromBin; szs <- fromBin; return (ATAbstract i szs)
          5 -> do ts <- fromBin; return (ATTuple ts)
          n -> internalError $ "GenABin.Bin(AType).readBytes: " ++ show n

-- ----------
-- Bin AExpr

instance Bin AExpr where
    writeBytes (APrim i t op args) = section "AExpr" $
        do putI 0; toBin i; toBin t; toBin op; toBin args
    writeBytes (AMethCall t obj meth args) = section "AExpr" $
        do putI 1; toBin t; toBin obj; toBin meth; toBin args
    writeBytes (AMethValue t obj meth) = section "AExpr" $
        do putI 2; toBin t; toBin obj; toBin meth
    writeBytes (ANoInlineFunCall t obj fun args) = section "AExpr" $
        do putI 3; toBin t; toBin obj; toBin fun; toBin args
    writeBytes (AFunCall t obj fun isC args) = section "AExpr" $
        do putI 4; toBin t; toBin obj; toBin fun; toBin isC; toBin args
    writeBytes (ATaskValue t obj fun isC cookie) = section "AExpr" $
        do putI 5; toBin t; toBin obj; toBin fun; toBin isC; toBin cookie
    writeBytes (ASPort t i)    = section "AExpr" $ do putI  6; toBin t; toBin i
    writeBytes (ASParam t i)   = section "AExpr" $ do putI  7; toBin t; toBin i
    writeBytes (ASDef t i)     = section "AExpr" $ do putI  8; toBin t; toBin i
    writeBytes (ASInt i t val) = section "AExpr" $ do putI  9; toBin i; toBin t; toBin val
    writeBytes (ASStr i t str) = section "AExpr" $ do putI 10; toBin i; toBin t; toBin str
    writeBytes (ASAny t me)       = section "AExpr" $ do putI 11; toBin t; toBin me
    writeBytes (ASClock t clk) = section "AExpr" $ do putI 12; toBin t; toBin clk
    writeBytes (ASReset t rst) = section "AExpr" $ do putI 13; toBin t; toBin rst
    writeBytes (AMGate t obj clk) = section "AExpr" $ do putI 14; toBin t; toBin obj; toBin clk
    writeBytes (ASInout t iot) = section "AExpr" $ do putI 15; toBin t; toBin iot
    writeBytes (ASReal i t val) = section "AExpr" $ do putI 16; toBin i; toBin t; toBin val
    writeBytes (ATupleSel t e idx) = section "AExpr" $ do putI 17; toBin t; toBin e; toBin idx
    writeBytes (ATuple t es) = section "AExpr" $ do putI 18; toBin t; toBin es
    readBytes = do
        i <- getI
        case i of
          0  -> do { i <- fromBin; t <- fromBin; op <- fromBin;
                     args <- fromBin; return (APrim i t op args); }
          1  -> do { t <- fromBin; obj <- fromBin; meth <- fromBin;
                     args <- fromBin; return (AMethCall t obj meth args); }
          2  -> do { t <- fromBin; obj <- fromBin; meth <- fromBin;
                     return (AMethValue t obj meth); }
          3  -> do { t <- fromBin; obj <- fromBin; fun <- fromBin;
                     args <- fromBin;
                     return (ANoInlineFunCall t obj fun args); }
          4  -> do { t <- fromBin; obj <- fromBin; fun <- fromBin;
                     isC <- fromBin; args <- fromBin;
                     return (AFunCall t obj fun isC args); }
          5  -> do { t <- fromBin; obj <- fromBin; fun <- fromBin;
                     isC <- fromBin; cookie <- fromBin;
                     return (ATaskValue t obj fun isC cookie); }
          6  -> do t <- fromBin; i <- fromBin; return (ASPort t i)
          7  -> do t <- fromBin; i <- fromBin; return (ASParam t i)
          8  -> do t <- fromBin; i <- fromBin; return (ASDef t i)
          9  -> do { i <- fromBin; t <- fromBin; val <- fromBin;
                     return (ASInt i t val) }
          10 -> do { i <- fromBin; t <- fromBin; str <- fromBin;
                     return (ASStr i t str) }
          11 -> do t <- fromBin; me <- fromBin; return (ASAny t me)
          12 -> do t <- fromBin; clk <- fromBin; return (ASClock t clk)
          13 -> do t <- fromBin; rst <- fromBin; return (ASReset t rst)
          14 -> do { t <- fromBin; obj <- fromBin; clk <- fromBin;
                     return (AMGate t obj clk); }
          15 -> do t <- fromBin; iot <- fromBin; return (ASInout t iot)
          16 -> do { i <- fromBin; t <- fromBin; val <- fromBin;
                     return (ASReal i t val) }
          17 -> do { t <- fromBin; e <- fromBin; idx <- fromBin;
                     return (ATupleSel t e idx) }
          18 -> do { t <- fromBin; es <- fromBin;
                     return (ATuple t es) }
          n  -> internalError $ "GenABin.Bin(IExpr).readBytes: " ++ show n
    -- toBin e = Out [AExp e] ()
    -- fromBin = readShared

instance Bin IntLit where
    writeBytes (IntLit w b i) = do toBin w; toBin b; toBin i
    readBytes = do w <- fromBin
                   b <- fromBin
                   i <- fromBin
                   return (IntLit w b i)

instance Bin ANoInlineFun where
    writeBytes (ANoInlineFun s ts ps mi) = do toBin s; toBin ts; toBin ps; toBin mi
    readBytes = do s <- fromBin
                   ts <- fromBin
                   ps <- fromBin
                   mi <- fromBin
                   return (ANoInlineFun s ts ps mi)

instance Bin PrimOp where
    writeBytes p = toBin (writePrimOp p)
    readBytes = do n <- fromBin; return (readPrimOp n)

-- ----------
-- Bin ADef

instance Bin ADef where
    writeBytes (ADef i t e p) = do toBin i; toBin t; toBin e; toBin p
    readBytes = do i <- fromBin
                   t <- fromBin
                   e <- fromBin
                   p <- fromBin
                   return (ADef i t e p)

instance Bin DefProp where
    writeBytes (DefP_Rule i) = do putI 0 ; toBin i
    writeBytes (DefP_Method i) = do putI 1 ; toBin i
    writeBytes (DefP_Instance i) = do putI 2 ; toBin i
    writeBytes DefP_NoCSE = putI 3
    readBytes = do
      select <- getI
      case select of
        0 -> do i <- fromBin ; return $ DefP_Rule i
        1 -> do i <- fromBin ; return $ DefP_Method i
        2 -> do i <- fromBin ; return $ DefP_Instance i
        3 -> return DefP_NoCSE
        n -> internalError $ "BinData.Bin(DefProp).readBytes: " ++ show n

-- ------------
-- Bin VModInfo

instance Bin VModInfo where
    writeBytes x = section "VModInfo" $
                   do { toBin (vName x); toBin (vClk x); toBin (vRst x);
                        toBin (vArgs x); toBin (vFields x); toBin (vSched x);
                        toBin (vPath x); }
    readBytes = do { name <- fromBin; clk <- fromBin; rst <- fromBin;
                     args <- fromBin; meths <- fromBin; sch <- fromBin;
                     p <- fromBin;
                     return (mkVModInfoUnchecked name clk rst args meths sch p); }

instance Bin VFieldInfo where
    writeBytes (Method a b c d e f g) =
        do { putI 0; toBin a; toBin b; toBin c; toBin d; toBin e; toBin f;
             toBin g; }
    writeBytes (Clock i) = do putI 1; toBin i
    writeBytes (Reset i) = do putI 2; toBin i
    writeBytes (Inout i p c r) = do putI 3; toBin i; toBin p; toBin c; toBin r
    readBytes = do
        i <- getI
        case i of
          0 -> do a <- fromBin; b <- fromBin; c <- fromBin; d <- fromBin;
                  e <- fromBin; f <- fromBin; g <- fromBin;
                  return (Method a b c d e f g)
          1 -> do a <- fromBin; return (Clock a)
          2 -> do a <- fromBin; return (Reset a)
          3 -> do i <- fromBin; p <- fromBin; c <- fromBin; r <- fromBin;
                  return (Inout i p c r)
          n -> internalError $ "GenABin.Bin(VFieldInfo).readBytes: " ++ show n

instance (Bin a, Ord a) => Bin (SchedInfo a) where
    writeBytes (SchedInfo mci rms rbm ccm) = do toBin mci
                                                toBin rms
                                                toBin rbm
                                                toBin ccm
    readBytes = do mci <- fromBin
                   rms <- fromBin
                   rbm <- fromBin
                   ccm <- fromBin
                   return (SchedInfo mci rms rbm ccm)

instance (Bin a, Ord a) => Bin (MethodConflictInfo a) where
    writeBytes mci@(MethodConflictInfo cfs sbs mes ps sbrs cs exts) =
        section "MethodConflictInfo" $
        do let meths = extractFromMethodConflictInfo mci
               arr :: Array Int a
               arr = listArray (0,length(meths)-1) meths
               arr_map = M.fromList (zip meths [0..])
           toBin arr -- write array of methods
           -- write list of pairs using compact bit matrix representations
           toBin (toBitMatrix arr_map cfs)
           toBin (toBitMatrix arr_map sbs)
           toBin mes
           toBin (toBitMatrix arr_map ps)
           toBin (toBitMatrix arr_map sbrs)
           toBin (toBitMatrix arr_map cs)
           toBin exts
    readBytes =
        do -- read method array
           arr <- (fromBin :: In (Array Int a))
           -- read lists of pairs from bit-matrix representations
           cfs0  <- fromBin
           let cfs = fromBitMatrix arr cfs0
           sbs0  <- fromBin
           let sbs = fromBitMatrix arr sbs0
           mes   <- fromBin
           ps0   <- fromBin
           let ps = fromBitMatrix arr ps0
           sbrs0 <- fromBin
           let sbrs = fromBitMatrix arr sbrs0
           cs0   <- fromBin
           let cs = fromBitMatrix arr cs0
           exts  <- fromBin;
           return (MethodConflictInfo cfs sbs mes ps sbrs cs exts)

type BitMatrix = UArray Int Word32

toBitMatrix :: (Ord a) => (M.Map a Int) -> [(a,a)] -> BitMatrix
toBitMatrix m ps =
    let n           = M.size m
        total_bits  = n * n
        total_words = (total_bits + 31) `quot` 32
        getIndex i = M.findWithDefault (internalError $ "toBitMatrix: bad index") i m
        idxs = [(getIndex a) * n + (getIndex b) | (a,b) <- ps]
    in accumArray (.|.) 0 (0,total_words-1) [ (i `quot` 32, bit (i `rem` 32))
                                            | i <- idxs
                                            ]

fromBitMatrix :: (Array Int a) -> BitMatrix -> [(a,a)]
fromBitMatrix marr mtx =
    let (_,n) = bounds marr
        len = n+1
        bits_of x = filter (testBit x) [0..31]
        ps = concat [ zip (repeat i) (bits_of w)
                    | (i,w) <- assocs mtx
                    , w /= 0
                    ]
    in [ (marr!row, marr!col)
       | (wi,bi) <- ps
       , let idx = wi*32 + bi
       , let row = idx `quot` len
       , let col = idx `rem` len
       ]

instance Bin VPathInfo where
    writeBytes (VPathInfo v) = section "VPathInfo" $ do toBin v
    readBytes = do v <- fromBin; return (VPathInfo v)

instance Bin VeriPortProp where
    writeBytes VPreg = putI 0
    writeBytes VPclock = putI 1
    writeBytes VPconst = putI 2
    writeBytes VPunused = putI 3
    writeBytes VPinhigh = putI 4
    writeBytes VPouthigh = putI 5
    writeBytes VPreset = putI 6
    writeBytes VPclockgate = putI 7
    writeBytes VPinout = putI 8
    readBytes = do
        i <- getI
        case i of
          0 -> return VPreg
          1 -> return VPclock
          2 -> return VPconst
          3 -> return VPunused
          4 -> return VPinhigh
          5 -> return VPouthigh
          6 -> return VPreset
          7 -> return VPclockgate
          8 -> return VPinout
          n -> internalError $ "GenABin.Bin(VeriPortProp).readBytes: " ++ show n

{-
instance Bin AStateLocPathComponent where
    writeBytes loc@(AStateLocPathComponent id1 id2 t) =
        section "AStateLocPathComponent" $
        do toBin id1; toBin id2; (section "CType" (toBin t))
    readBytes = do id1 <- fromBin; id2 <- fromBin; t <- fromBin;
                   return (AStateLocPathComponent id1 id2 t)

    -- AStateLocPathComponent is shared
    toBin l = Out [ASL l] ()
    fromBin = readShared
-}

-- ------------
-- Bin CType / CQType

-- AStateLocPathComponent contains CType
-- ABinModInfo also contains a CQType

instance Bin Type where
    writeBytes (TVar tvar) = do putI 0; toBin tvar
    writeBytes (TCon tcon) = do putI 1; toBin tcon
    writeBytes (TAp t1 t2) = do putI 2; toBin t1; toBin t2;
    writeBytes (TGen pos i) = do putI 3; toBin pos; toBin i
    writeBytes (TDefMonad pos) = internalError $ "BinData.write: TDefMonad"
    readBytes =
        do i <- getI
           case i of
             0 -> do tvar <- fromBin; return (TVar tvar)
             1 -> do tcon <- fromBin; return (TCon tcon)
             2 -> do t1 <- fromBin; t2 <- fromBin; return (TAp t1 t2)
             3 -> do pos <- fromBin; i <- fromBin; return (TGen pos i)
             n -> internalError $ "BinData.Bin(Type).readBytes: " ++ show n

    -- Type is shared
    toBin t = writeShared bwTypeCache (type_key t) t
    fromBin = readSharedTbl brTypeTable readBytes

instance Bin TyVar where
    writeBytes (TyVar i n k) = do toBin i; toBin n; toBin k
    readBytes = do i <- fromBin; n <- fromBin; k <- fromBin;
                   return (TyVar i n k)

instance Bin TyCon where
    writeBytes (TyCon i mk s) = do putI 0; toBin i; toBin mk; toBin s
    writeBytes (TyNum i pos) = do putI 1; toBin i; toBin pos
    writeBytes (TyStr s pos) = do putI 2; toBin s; toBin pos
    readBytes =
        do i <- getI
           case i of
             0 -> do i <- fromBin; mk <- fromBin; s <- fromBin;
                     return (TyCon i mk s)
             1 -> do i <- fromBin; pos <- fromBin; return (TyNum i pos)
             2 -> do s <- fromBin; pos <- fromBin; return (TyStr s pos)
             n -> internalError $ "BinData.Bin(TyCon).readBytes: " ++ show n

instance Bin TISort where
    writeBytes (TItype i t)     = do putI 0; toBin i; toBin t
    writeBytes (TIdata is enum) = do putI 1; toBin is; toBin enum
    writeBytes (TIstruct su is) = do putI 2; toBin su; toBin is
    writeBytes (TIabstract)     = do putI 3
    writeBytes (TIatf c ps t)   = do putI 4; toBin c; toBin ps; toBin t
    readBytes = do
        i <- getI
        case i of
          0 -> do i <- fromBin; t <- fromBin; return (TItype i t)
          1 -> do is <- fromBin; enum <- fromBin; return (TIdata is enum)
          2 -> do su <- fromBin; is <- fromBin; return (TIstruct su is)
          3 -> return TIabstract
          4 -> do c <- fromBin; ps <- fromBin; t <- fromBin;
                  return (TIatf c ps t)
          n -> internalError $ "BinData.Bin(TISort).readBytes: " ++ show n

instance Bin StructSubType where
    writeBytes SStruct           = putI 0
    writeBytes SClass            = putI 1
    writeBytes (SDataCon i nm)   = do putI 2 ; toBin i; toBin nm
    writeBytes (SInterface ps)   = do putI 3 ; toBin ps
    writeBytes (SPolyWrap i c f) = do putI 4; toBin i; toBin c; toBin f
    readBytes = do
        i <- getI
        case i of
          0 -> return SStruct
          1 -> return SClass
          2 -> do i  <- fromBin ; nm <- fromBin; return (SDataCon i nm)
          3 -> do ps <- fromBin ; return (SInterface ps)
          4 -> do i <- fromBin; c <- fromBin; f <- fromBin; return (SPolyWrap i c f)
          n -> internalError $ "BinData.Bin(StructSubType).readBytes: " ++ show n

instance Bin Kind where
  writeBytes KStar = putI 0
  writeBytes KNum = putI 1
  writeBytes (Kfun k1 k2) = do putI 2; toBin k1; toBin k2
  writeBytes (KVar i) = do putI 3; toBin i
  writeBytes KStr = putI 4
  readBytes =
      do i <- getI
         case i of
           0 -> return KStar
           1 -> return KNum
           2 -> do k1 <- fromBin; k2 <- fromBin; return (Kfun k1 k2)
           3 -> do i <- fromBin; return (KVar i)
           4 -> return KStr
           n -> internalError $ "BinData.Bin(Kind).readBytes: " ++ show n

instance Bin CQType where
    writeBytes (CQType ps t) = do toBin ps; toBin t
    readBytes = do ps <- fromBin; t <- fromBin; return (CQType ps t)

instance Bin CPred where
    writeBytes (CPred c ts) = do toBin c; toBin ts
    readBytes = do c <- fromBin; ts <- fromBin; return (CPred c ts)

instance Bin CTypeclass where
    writeBytes (CTypeclass i) = toBin i
    readBytes = do i <- fromBin; return (CTypeclass i)


-- ------------
-- Bin IType, IKind, etc.

instance Bin IType where
    writeBytes (ITForAll i k t) = do putI 0; toBin i; toBin k; toBin t
    writeBytes (ITAp t1 t2)     = do putI 1; toBin t1; toBin t2
    writeBytes (ITVar i)        = do putI 2; toBin i
    writeBytes (ITCon i k s)    = do putI 3; toBin i; toBin k; toBin s
    writeBytes (ITNum n)        = do putI 4; toBin n
    writeBytes (ITStr s)        = do putI 5; toBin s
    readBytes = do tag <- getI
                   case tag of
                     0 -> do i <- fromBin; k <- fromBin; t <- fromBin
                             return $ ITForAll i k t
                     1 -> do t1 <- fromBin; t2 <- fromBin
                             return $ ITAp t1 t2
                     2 -> do i <- fromBin; return $ ITVar i
                     3 -> do i <- fromBin; k <- fromBin; s <- fromBin
                             return $ ITCon i k s
                     4 -> do n <- fromBin; return $ ITNum n
                     5 -> do s <- fromBin; return $ ITStr s
                     n -> internalError $ "BinData.Bin(IType).readBytes: " ++ show n

    -- IType is shared
    toBin t = writeShared bwITypeCache (itype_key t) t
    fromBin = readSharedTbl brITypeTable readBytes

instance Bin IKind where
    writeBytes IKStar        = do putI 0
    writeBytes IKNum         = do putI 1
    writeBytes (IKFun k1 k2) = do putI 2; toBin k1; toBin k2
    writeBytes IKStr         = do putI 3
    readBytes = do tag <- getI
                   case tag of
                     0 -> return IKStar
                     1 -> return IKNum
                     2 -> do k1 <- fromBin; k2 <- fromBin; return (IKFun k1 k2)
                     3 -> return IKStr
                     n -> internalError $ "BinData.Bin(IKind).readBytes: " ++ show n

instance Bin UndefKind where
    writeBytes UNotUsed  = putI 0
    writeBytes UDontCare = putI 1
    writeBytes UNoMatch  = putI 2
    readBytes = do tag <- getI
                   case tag of
                     0 -> return UNotUsed
                     1 -> return UDontCare
                     2 -> return UNoMatch
                     n -> internalError $ "BinData.Bin(UndefKind).readBytes: " ++ show n

-- ------------------------------------------------------------------
-- Running the buffered Out writer

runBinWriter :: (Ptr Word8 -> Int -> IO ()) -> Out () -> IO ()
runBinWriter flushFn act = do
  sRef  <- newIORef unknown
  iRef  <- newIORef unknown
  pRef  <- newIORef unknown
  tRef  <- newIORef unknown
  itRef <- newIORef unknown
  allocaBytes bwBufSize $ \buf ->
    alloca $ \posPtr -> do
      poke posPtr 0
      let bw = BinWriter
            { bwStringCache   = sRef
            , bwIdCache       = iRef
            , bwPositionCache = pRef
            , bwTypeCache     = tRef
            , bwITypeCache    = itRef
            , bwBuf           = buf
            , bwPos           = posPtr
            , bwFlush         = flushFn
            }
      unOut act bw
      !remPos <- peek posPtr
      when (remPos > 0) $
        flushFn buf remPos

-- Stream encoded binary directly to an open binary Handle
encodeToHandle :: (Bin a) => Handle -> a -> IO ()
encodeToHandle hdl x = runBinWriter (hPutBuf hdl) (toBin x)

-- Convenience function for encoding structures in the Bin typeclass
encode :: (Bin a) => a -> [Byte]
encode x = unsafePerformIO $ do
  chunksRef <- newIORef []
  let collect ptr len = do
        bs <- BS.packCStringLen (castPtr ptr, len)
        modifyIORef' chunksRef (bs :)
  runBinWriter collect (toBin x)
  chunks <- readIORef chunksRef
  return (concatMap BS.unpack (reverse chunks))

hashBytesPtr :: Ptr Word8 -> Int -> IO Hash
hashBytesPtr !ptr !len = go ptr len 0 0 4000000063
  where
    go :: Ptr Word8 -> Int -> Int -> Word32 -> Word32 -> IO Hash
    go !p !l !i !x !y
      | i >= l = return (Hash x y)
      | otherwise = do
          !c <- peekByteOff p i :: IO Word8
          let !y' = rotate x 5 + fromIntegral c
              !x' = y + y' + 1442968193
          go p l (i + 1) x' y'

runIn :: In a -> BS.ByteString -> Bool -> (a, Int, String)
runIn (In f) bs do_hash = unsafePerformIO $ do
  sTbl  <- newReadTable 4096
  iTbl  <- newReadTable 4096
  pTbl  <- newReadTable 1024
  tTbl  <- newReadTable 512
  itTbl <- newReadTable 512
  BSU.unsafeUseAsCStringLen bs $ \(cptr, len) ->
    alloca $ \posPtr -> do
      poke posPtr 0
      let !uptr = castPtr cptr
          br = BinReader sTbl iTbl pTbl tTbl itTbl bs uptr len posPtr
      x <- f br
      !off <- peek posPtr
      hstr <- if do_hash
                then showHash <$> hashBytesPtr uptr off
                else return ""
      return (x, off, hstr)

decode :: (Bin a) => BS.ByteString -> a
decode = decodeWith fromBin

decodeWith :: In a -> BS.ByteString -> a
decodeWith reader s = let (x, off, _) = runIn reader s False
                      in if off == BS.length s
                         then x
                         else internalError "BinData.decode: unused trailing bytes"

-- Stream-skip a serialized list without allocating cons cells or retaining heap
skipList :: forall a. (Bin a) => In [a]
skipList = go >> return []
  where
    go = do
      i <- getI
      case i of
        0 -> return ()
        1 -> do _ <- (fromBin :: In a)
                go
        n -> internalError $ "BinData.skipList: " ++ show n

-- Stream-skip a serialized Map without building a list or Map in heap
skipMap :: forall k v. (Bin k, Bin v) => In (M.Map k v)
skipMap = go >> return M.empty
  where
    go = do
      i <- getI
      case i of
        0 -> return ()
        1 -> do _ <- (fromBin :: In k)
                _ <- (fromBin :: In v)
                go
        n -> internalError $ "BinData.skipMap: " ++ show n

decodeWithHash :: (Bin a) => BS.ByteString -> (a,String)
decodeWithHash s = let (x, off, hstr) = runIn fromBin s True
                   in if off == BS.length s
                      then (x, hstr)
                      else internalError "BinData.decodeWithHash: unused trailing bytes"
