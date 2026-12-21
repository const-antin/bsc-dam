{-# LANGUAGE BangPatterns #-}
module ParUtil
    ( getParWorkers
    , getParProcessWorkers
    , enableParCapabilities
    , parMapIO
    , parMapIONF
    , parConcatMapIO
    , parMapNF
    ) where

import Control.Concurrent (forkIO, getNumCapabilities, setNumCapabilities)
import Control.Concurrent.MVar (newEmptyMVar, putMVar, takeMVar)
import qualified Control.Exception as CE
import Control.Monad (replicateM_, when)
import Data.IORef (newIORef, atomicModifyIORef')
import Eval (NFData, rnf)
import GHC.Conc (getNumProcessors)
import System.Environment (lookupEnv)
import System.IO.Unsafe (unsafePerformIO)
import Text.Read (readMaybe)

-- | Determine the number of in-process worker threads to use for parallel passes.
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
          _               -> return (min caps 16)

-- | Determine the number of parallel worker processes for bsc -u.
-- Uses OS processor count (independent of parent RTS -N1) capped at 32,
-- unless overridden by BSC_JOBS.
getParProcessWorkers :: IO Int
getParProcessWorkers = do
    mJobs <- lookupEnv "BSC_JOBS"
    case mJobs >>= readMaybe of
      Just n | n >= 1 -> return n
      _               -> do
        procs <- getNumProcessors
        return (min (max 1 procs) 32)

-- | Dynamically scale GHC RTS capabilities strictly ONE-WAY upward (1 -> min(procs, 16))
-- when entering multi-threaded in-process passes (bsc -e). Never lowers capabilities
-- (avoiding the GHC 9.6 Linux futex deadlock on downward setNumCapabilities) and
-- leaves single-threaded passes (MHS/NODEWORKER) at -N1 with zero STW GC overhead.
enableParCapabilities :: IO ()
enableParCapabilities = do
    caps <- getNumCapabilities
    when (caps == 1) $ do
      mJobs <- lookupEnv "BSC_JOBS"
      procs <- getNumProcessors
      let maxProcs = max 1 procs
          target = case mJobs >>= readMaybe of
                     Just n | n >= 1 -> min n maxProcs
                     _               -> min maxProcs 16
      when (target > 1) $ setNumCapabilities target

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
