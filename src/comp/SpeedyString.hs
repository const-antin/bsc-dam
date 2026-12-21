{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE BangPatterns #-}
module SpeedyString(SString, toString, fromString, (++), concat, filter) where

import Prelude hiding((++), concat, filter)
import qualified Prelude((++), filter)
import Control.Concurrent.MVar(MVar, newMVar, modifyMVar)
import Data.Array(Array, listArray, (!))
import Data.Bits((.&.), (.|.), shiftL, shiftR)
import Data.IORef(IORef, newIORef, readIORef, writeIORef)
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
toString (SString sid) = unsafePerformIO $ do
    let !shIdx = sid .&. shardMask
        !locId = sid `shiftR` shardBits
        Shard r _ = ssShards ! shIdx
    ShardTable _ sm _ <- readIORef r
    return $ M.findWithDefault err locId sm

fromString :: String -> SString
fromString s = unsafePerformIO $ do
    let !h = hashStr s
        !shIdx = h .&. shardMask
        Shard r mv = ssShards ! shIdx
    ShardTable _ _ ssm <- readIORef r
    case M.lookup h ssm >>= lookup s of
      Just ss -> return ss
      Nothing -> modifyMVar mv $ \t@(ShardTable nxt sm ssm') ->
        case M.lookup h ssm' >>= lookup s of
          Just ss -> return (t, ss)
          Nothing -> do
            let !sid   = (nxt `shiftL` shardBits) .|. shIdx
                !ss    = SString sid
                !nxt'  = nxt + 1
                !sm'   = M.insert nxt s sm
                !ssm'' = M.insertWith (Prelude.++) h [(s, ss)] ssm'
                !t'    = ShardTable nxt' sm' ssm''
            writeIORef r t'
            return (t', ss)

(++) :: SString -> SString -> SString
s ++ s' = fromString $ (toString s) Prelude.++ (toString s')

concat :: [SString] -> SString
concat = fromString . concatMap toString

filter :: (Char -> Bool) -> SString -> SString
filter pred s = fromString $ Prelude.filter pred (toString s)

-- private

err :: a
err = internalError "SpeedyString: inconsistent representation"

-- internal representation (64-way sharded table for lock-free reads and low-contention parallel interning)

shardBits, numShards, shardMask :: Int
shardBits = 6
numShards = 64
shardMask = 63

data ShardTable = ShardTable !Int !(M.IntMap String) !(M.IntMap [(String, SString)])
data Shard = Shard !(IORef ShardTable) !(MVar ShardTable)

{-# NOINLINE ssShards #-}
ssShards :: Array Int Shard
ssShards = unsafePerformIO $ do
    shs <- mapM (\_ -> do
             let !emptyTbl = ShardTable 0 M.empty M.empty
             r <- newIORef emptyTbl
             m <- newMVar emptyTbl
             return (Shard r m)) [0 .. numShards - 1]
    return (listArray (0, numShards - 1) shs)

-- string hash function, stolen from FString

hashStr :: String -> Int
hashStr s = f s 0
        where f "" r = r
              f (c:cs) r = f cs (r*16+r+fromEnum c)
