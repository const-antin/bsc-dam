{-# LANGUAGE BangPatterns #-}
module ParUtil
    ( getParWorkers
    , parMapIO
    , parMapIONF
    , parConcatMapIO
    , parMapNF
    ) where

import Control.Concurrent (forkIO, getNumCapabilities)
import Control.Concurrent.MVar (newEmptyMVar, putMVar, takeMVar)
import qualified Control.Exception as CE
import Control.Monad (replicateM_)
import Data.IORef (newIORef, atomicModifyIORef')
import Eval (NFData, rnf)
import System.Environment (lookupEnv)
import System.IO.Unsafe (unsafePerformIO)
import Text.Read (readMaybe)

-- | Determine the number of worker threads to use for parallel passes.
-- Respects GHC RTS capabilities (+RTS -N...) and optional BSC_JOBS env var.
getParWorkers :: IO Int
getParWorkers = do
    caps <- getNumCapabilities
    if caps <= 1
      then return 1
      else do
        mJobs <- lookupEnv "BSC_JOBS"
        case mJobs >>= readMaybe of
          Just n | n >= 1 -> return n
          _               -> return (min caps 32)

-- | Execute an IO action over a list in parallel using a bounded worker pool,
-- preserving the exact input order and propagating the first exception cleanly.
parMapIO :: (a -> IO b) -> [a] -> IO [b]
parMapIO _ []  = return []
parMapIO f [x] = do
    y <- f x
    return [y]
parMapIO f xs = do
    workers <- getParWorkers
    if workers <= 1
      then mapM f xs
      else do
        resVars <- mapM (\_ -> newEmptyMVar) xs
        let tasks = zip resVars xs
            numWorkers = min workers (length tasks)
        queueRef <- newIORef tasks
        let worker :: IO ()
            worker = do
                mItem <- atomicModifyIORef' queueRef $ \q ->
                           case q of
                             []     -> ([], Nothing)
                             (t:ts) -> (ts, Just t)
                case mItem of
                  Nothing -> return ()
                  Just (mv, x) -> do
                      r <- trySome (f x)
                      putMVar mv r
                      worker
        replicateM_ numWorkers (forkIO worker)
        results <- mapM takeMVar resVars
        collectResults results
  where
    trySome :: IO c -> IO (Either CE.SomeException c)
    trySome = CE.try
    collectResults :: [Either CE.SomeException b] -> IO [b]
    collectResults [] = return []
    collectResults (Left err : _) = CE.throwIO err
    collectResults (Right y : rest) = do
        ys <- collectResults rest
        return (y : ys)

-- | Like 'parMapIO', but strictly evaluates each result to normal form
-- inside the worker thread so pure computation happens in parallel.
parMapIONF :: NFData b => (a -> IO b) -> [a] -> IO [b]
parMapIONF f = parMapIO $ \x -> do
    y <- f x
    _ <- CE.evaluate (rnf y)
    return y

-- | Parallel 'concatMapM', preserving deterministic output order.
parConcatMapIO :: (a -> IO [b]) -> [a] -> IO [b]
parConcatMapIO f xs = fmap concat (parMapIO f xs)

-- | Pure parallel map evaluating each element to normal form in worker threads.
{-# NOINLINE parMapNF #-}
parMapNF :: NFData b => (a -> b) -> [a] -> [b]
parMapNF _ []  = []
parMapNF f [x] = let !y = f x in rnf y `seq` [y]
parMapNF f xs  = unsafePerformIO (parMapIONF (return . f) xs)
