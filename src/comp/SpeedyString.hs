{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE BangPatterns #-}
module SpeedyString(SString, toString, fromString, (++), concat, filter) where

import Prelude hiding((++), concat, filter)
import qualified Prelude((++), filter)
import Data.IORef(IORef, newIORef, readIORef, atomicModifyIORef')
import System.IO.Unsafe(unsafePerformIO)
import qualified Data.IntMap.Strict as M
-- import qualified NotSoSpeedyString
import ErrorUtil (internalError)
import qualified Data.Generics as Generic


data SString = SString !Int -- unique id
   deriving (Generic.Data, Generic.Typeable)

instance Eq SString where
    (SString i) == (SString i') = i == i'

-- note that Ord is not the usual string ordering
instance Ord SString where
    compare (SString i) (SString i') = compare i i'

instance Show SString where
    show = show . toString

-- public

toString :: SString -> String
toString (SString id) = unsafePerformIO $ do
    SSTable _ sm _ <- readIORef ssTable
    return $ M.findWithDefault err id sm

fromString :: String -> SString
fromString s = unsafePerformIO $ do
    let !h = hashStr s
    SSTable _ _ ssm <- readIORef ssTable
    case M.lookup h ssm >>= lookup s of
      Just ss -> return ss
      Nothing -> atomicModifyIORef' ssTable $ \t@(SSTable nxt sm ssm') ->
        case M.lookup h ssm' >>= lookup s of
          Just ss -> (t, ss)
          Nothing ->
            let !ss    = SString nxt
                !nxt'  = nxt + 1
                !sm'   = M.insert nxt s sm
                !ssm'' = M.insertWith (Prelude.++) h [(s, ss)] ssm'
            in (SSTable nxt' sm' ssm'', ss)

(++) :: SString -> SString -> SString
s ++ s' = fromString $ (toString s) Prelude.++ (toString s')

concat :: [SString] -> SString
concat = fromString . concatMap toString

filter :: (Char -> Bool) -> SString -> SString
filter pred s = fromString $ Prelude.filter pred (toString s)

-- private

err :: a
err = internalError "SpeedyString: inconsistent representation"

-- internal representation (single atomic table for thread-safe interning)

data SSTable = SSTable !Int !(M.IntMap String) !(M.IntMap [(String, SString)])

{-# NOINLINE ssTable #-}
ssTable :: IORef SSTable
ssTable = unsafePerformIO $ newIORef (SSTable 0 M.empty M.empty)

-- string hash function, stolen from FString

hashStr :: String -> Int
hashStr s = f s 0
        where f "" r = r
              f (c:cs) r = f cs (r*16+r+fromEnum c)
