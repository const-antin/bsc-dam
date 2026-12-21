{-# LANGUAGE CPP, ScopedTypeVariables #-}
module DisjointTest(
                    DisjointTestState,
                    initDisjointTestState,
                    addADefToDisjointTestState,
                    checkDisjointExpr,
                    checkDisjointExprWithCtx,
                    checkDisjointExprWithCtxInfo,
                    checkDisjointExprWithCtxBatch,
                    genDisjointSet,
                    RuleDisjointTest
                   ) where

import qualified Data.Set as S
import qualified Data.Map.Strict as M
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BSC
import Control.Monad(foldM)
import Data.Bits(shiftR, shiftL, (.&.))
import Data.List (foldl', genericIndex)
import System.Environment(lookupEnv)
import Text.Read(readMaybe)
#if !defined(mingw32_HOST_OS)
import Control.Concurrent(forkIO, newEmptyMVar, putMVar, takeMVar)
import Control.Exception(SomeException, catch)
import GHC.Conc(getNumCapabilities, getNumProcessors)
import System.Exit(ExitCode(..))
import System.IO(hClose, hFlush)
import System.Posix.IO(createPipe, closeFd, fdToHandle)
import System.Posix.Process(forkProcess, getProcessStatus, exitImmediately, ProcessStatus(..))
#endif

import Error(ErrorHandle, internalError)
import Pretty
import PPrint(PPrint(..), ppReadable)

import Flags
import Id(dummy_id)
import ASyntax
import ASyntaxUtil(AExprs(..), aAnd)
import Prim(PrimOp(PrimBAnd, PrimBOr, PrimBNot, PrimEQ, PrimExtract, PrimULT, PrimULE))
import IntLit(IntLit(..))
import Pragma

import VModInfo(VModInfo)
import AExpr2Util(getMethodOutputPorts)

import qualified AExpr2STP as STP
         (SState, initSState, addADefToSState,
          checkDisjointRulePair, checkDisjointExpr)
import qualified AExpr2Yices as Yices
         (YState, initYState, addADefToYState, freshYStateForFork,
          checkDisjointRulePair, checkDisjointExpr)

-- -------------------------

type RuleDisjointTest = ARuleId -> ARuleId -> Bool

-- Precomputed per-rule structural facts for exact support factoring and
-- syntactic disjointness pre-filtering.
-- Support leaves are interned to dense Int IDs for fast IntSet operations.
data RuleFact = RuleFact
    { rfSupport     :: !IS.IntSet
    , rfPinned      :: !(IM.IntMap Integer)
    , rfNeqPins     :: !(IM.IntMap (S.Set Integer))
    , rfBounds      :: !(IM.IntMap (Maybe Integer, Maybe Integer))
    , rfFreeSupport :: !IS.IntSet
    , rfPosDefs     :: !(S.Set AId)
    , rfNegDefs     :: !(S.Set AId)
    , rfExprEqs     :: !(M.Map AExpr Integer)
    , rfExprNeqs    :: !(M.Map AExpr (S.Set Integer))
    , rfOrs         :: ![[AExpr]]
    , rfTrivUnsat   :: !Bool
    , rfAllPinned   :: !Bool  -- True iff every conjunct was a pure non-overlapping 0-ary leaf/slice pin
    }

data DisjointMeta = DisjointMeta
    { dmRuleFacts  :: !(M.Map ARuleId RuleFact)
    , dmIdToDef    :: !(M.Map AId ADef)
    , dmPortMap    :: !(M.Map AId VModInfo)
    , dmLeafToInt  :: !(M.Map ASupport Int)
    , dmIntToLeaf  :: !(IM.IntMap ASupport)
    }

-- A single data type for either of the disjoint-testing state
data DisjointTestState = DTS_Yices !DisjointMeta !Yices.YState
                       | DTS_STP   !DisjointMeta !STP.SState

-- -------------------------

initDisjointTestState ::
    String -> ErrorHandle -> Flags ->
    [ADef] -> [AVInst] -> [(ARuleId, [AExpr], Maybe ARuleId)] ->
    IO DisjointTestState
initDisjointTestState str errh flags ds avis rs = do
    let meta = buildDisjointMeta ds avis rs
    case (satBackend flags) of
      SAT_Yices -> do
          yices_state <- Yices.initYState str flags True ds avis rs
          return (DTS_Yices meta yices_state)
      SAT_STP -> do
          stp_state <- STP.initSState str flags True ds avis rs
          return (DTS_STP meta stp_state)


addADefToDisjointTestState :: DisjointTestState -> [ADef] ->
                              IO DisjointTestState
addADefToDisjointTestState (DTS_Yices meta yices_state) ds = do
    yices_state' <- Yices.addADefToYState yices_state ds
    let idMap' = foldl' (\m d@(ADef i _ _ _) -> M.insert i d m) (dmIdToDef meta) ds
    return (DTS_Yices (meta { dmIdToDef = idMap' }) yices_state')
addADefToDisjointTestState (DTS_STP meta stp_state) ds = do
    stp_state' <- STP.addADefToSState stp_state ds
    let idMap' = foldl' (\m d@(ADef i _ _ _) -> M.insert i d m) (dmIdToDef meta) ds
    return (DTS_STP (meta { dmIdToDef = idMap' }) stp_state')

-- -------------------------

-- Fast syntactic disjointness / satisfiability check for arbitrary AExpr pairs.
-- Returns:
--   Just True  -> provably disjoint (UNSAT)
--   Just False -> provably non-disjoint (SAT: all conjuncts are consistent non-overlapping pins)
--   Nothing    -> inconclusive, fall back to SMT solver
fastCheckDisjointExprs :: DisjointMeta -> AExpr -> AExpr -> Maybe Bool
fastCheckDisjointExprs meta e1 e2
  | isFalse e1 || isFalse e2 = Just True
  | isTrue e1 && isTrue e2   = Just False
  | isDirectNeg e1 e2        = Just True
  | otherwise =
      let lf = collectLeafFacts (dmIdToDef meta) (dmPortMap meta) [e1, e2]
      in  if lfUnsat lf
          then Just True
          else if lfAllPin lf && noCrossSliceOverlap (lfPin lf)
               then Just False
               else Nothing
  where
    isDirectNeg (APrim _ _ PrimBNot [x]) y = x == y
    isDirectNeg x (APrim _ _ PrimBNot [y]) = x == y
    isDirectNeg _ _                        = False

checkDisjointExprRaw :: DisjointTestState -> AExpr -> AExpr ->
                        IO (Maybe Bool, DisjointTestState)
checkDisjointExprRaw dts e1 e2 =
    case dts of
      DTS_Yices meta yices_state -> do
          (res, yices_state') <- Yices.checkDisjointExpr yices_state e1 e2
          return (res, DTS_Yices meta yices_state')
      DTS_STP meta stp_state -> do
          (res, stp_state') <- STP.checkDisjointExpr stp_state e1 e2
          return (res, DTS_STP meta stp_state')

checkDisjointExpr :: DisjointTestState -> AExpr -> AExpr ->
                     IO (Maybe Bool, DisjointTestState)
checkDisjointExpr dts e1 e2 =
    case fastCheckDisjointExprs (getMeta dts) e1 e2 of
      Just b  -> return (Just b, dts)
      Nothing -> checkDisjointExprRaw dts e1 e2

checkDisjointExprWithCtx ::
    DisjointTestState -> AExpr -> AExpr -> AExpr -> AExpr ->
    IO (Maybe Bool, DisjointTestState)
checkDisjointExprWithCtx dts ctx1 ctx2 e1 e2 = do
    (res, _, dts') <- checkDisjointExprWithCtxInfo dts ctx1 ctx2 e1 e2
    return (res, dts')

-- Like checkDisjointExprWithCtx, also returning True iff (e1, e2) was proven
-- disjoint without needing ctx1/ctx2 (safe to cache context-free across rules).
checkDisjointExprWithCtxInfo ::
    DisjointTestState -> AExpr -> AExpr -> AExpr -> AExpr ->
    IO (Maybe Bool, Bool, DisjointTestState)
checkDisjointExprWithCtxInfo dts ctx1 ctx2 e1 e2
  | isTrue e1 && isTrue e2 = do
      (res, dts') <- checkDisjointExpr dts ctx1 ctx2
      return (res, False, dts')
  | isTrue ctx1 && isTrue ctx2 = do
      (res, dts') <- checkDisjointExpr dts e1 e2
      return (res, res == Just True, dts')
  | otherwise =
      let meta = getMeta dts
          fast12 = fastCheckDisjointExprs meta e1 e2
      in case fast12 of
           Just True -> return (Just True, True, dts)
           _ ->
             let e1' = aAnd ctx1 e1
                 e2' = aAnd ctx2 e2
             in case fastCheckDisjointExprs meta e1' e2' of
                  Just b  -> return (Just b, False, dts)
                  Nothing ->
                    if e1 == e2 || fast12 == Just False
                    then do
                      (res, dts') <- checkDisjointExprRaw dts e1' e2'
                      return (res, False, dts')
                    else do
                      (res, dts') <- checkDisjointExprRaw dts e1 e2
                      case res of
                        Just True -> return (res, True, dts')
                        _         -> do
                          (res2, dts'') <- checkDisjointExprRaw dts' e1' e2'
                          return (res2, False, dts'')

-- Determine worker count for process-parallel Yices evaluation.
-- Only enabled on Unix when GHC RTS has 1 capability (-N1, default for bsc -u)
-- so forkProcess is 100% safe and deadlock-free.
getParYicesWorkers :: Int -> Int -> IO Int
getParYicesWorkers minThresh nItems
  | nItems < minThresh = return 1
  | otherwise = do
#if !defined(mingw32_HOST_OS)
      caps <- getNumCapabilities
      if caps /= 1
        then return 1
        else do
          mEnv <- lookupEnv "BSC_PAR_YICES"
          procs <- getNumProcessors
          let req = case mEnv of
                      Just "0"     -> 1
                      Just "false" -> 1
                      Just s       -> maybe (min 32 procs) (max 1 . min 64) (readMaybe s)
                      Nothing      -> min 32 procs
          return (min req (max 1 (nItems `div` max 16 (minThresh `div` 2))))
#else
      return 1
#endif

-- Split a list into k roughly-equal contiguous chunks (preserving locality).
splitContiguous :: Int -> [a] -> [[a]]
splitContiguous k xs
  | k <= 1 || null xs = [xs]
  | otherwise =
      let n = length xs
          (q, r) = n `quotRem` k
          go _ [] = []
          go idx ys =
              let sz = q + (if idx < r then 1 else 0)
                  (h, t) = splitAt sz ys
              in h : go (idx + 1) t
      in filter (not . null) (go 0 xs)

-- Run independent worker computations in forked child processes over OS pipes.
-- Returns Nothing if unavailable or if any child fails (triggering clean sequential fallback).
forkParChunks :: [[a]] -> ([a] -> IO BS.ByteString) -> IO (Maybe [BS.ByteString])
#if !defined(mingw32_HOST_OS)
forkParChunks chunks work = do
    let spawnOne chunk = do
          (rdFd, wrFd) <- createPipe
          pid <- forkProcess $ do
            closeFd rdFd
            wrH <- fdToHandle wrFd
            (do bs <- work chunk
                BS.hPut wrH bs
                hFlush wrH
                hClose wrH
                exitImmediately ExitSuccess)
              `catch` (\(_ :: SomeException) -> exitImmediately (ExitFailure 1))
          closeFd wrFd
          rdH <- fdToHandle rdFd
          mv <- newEmptyMVar
          _ <- forkIO $ do
            bs <- BS.hGetContents rdH
            hClose rdH
            putMVar mv bs
          return (pid, mv)
    spawned <- mapM spawnOne chunks
    results <- mapM (takeMVar . snd) spawned
    statuses <- mapM (\(pid, _) -> getProcessStatus True False pid) spawned
    let allOk = all (\st -> st == Just (Exited ExitSuccess)) statuses
    if allOk then return (Just results) else return Nothing
#else
forkParChunks _ _ = return Nothing
#endif

-- Batch-check [(rp, c1, c2)] queries (used by verifyDisjointActions).
-- Runs pure-Haskell fast paths first, then shards unresolved Yices queries across
-- forked worker processes (each with a fresh isolated Yices context) when large.
checkDisjointExprWithCtxBatch ::
    DisjointTestState -> [(AExpr, AExpr, AExpr)] ->
    IO ([Maybe Bool], DisjointTestState)
checkDisjointExprWithCtxBatch dts0 queries = do
    let meta = getMeta dts0
        indexed = zip [(0 :: Int)..] queries
        classify (resolved, unres) (idx, (rp, c1, c2))
          | isTrue c1 && isTrue c2 =
              case fastCheckDisjointExprs meta rp rp of
                Just b  -> (IM.insert idx (Just b) resolved, unres)
                Nothing -> (resolved, (idx, rp, rp, rp, Just False) : unres)
          | isTrue rp =
              case fastCheckDisjointExprs meta c1 c2 of
                Just b  -> (IM.insert idx (Just b) resolved, unres)
                Nothing -> (resolved, (idx, rp, c1, c2, Nothing) : unres)
          | otherwise =
              let fast12 = fastCheckDisjointExprs meta c1 c2
              in case fast12 of
                   Just True -> (IM.insert idx (Just True) resolved, unres)
                   _ ->
                     let e1' = aAnd rp c1
                         e2' = aAnd rp c2
                     in case fastCheckDisjointExprs meta e1' e2' of
                          Just b  -> (IM.insert idx (Just b) resolved, unres)
                          Nothing -> (resolved, (idx, rp, c1, c2, fast12) : unres)
        (resolved0, unresRev) = foldl' classify (IM.empty, []) indexed
        unres = reverse unresRev

        solveOneYices ys (idx, rp, c1, c2, fast12) =
            let e1' = if isTrue rp then c1 else aAnd rp c1
                e2' = if isTrue rp then c2 else aAnd rp c2
            in if isTrue rp || c1 == c2 || fast12 == Just False
               then do
                 (res, ys') <- Yices.checkDisjointExpr ys e1' e2'
                 return ((idx, res), ys')
               else do
                 (res1, ys1) <- Yices.checkDisjointExpr ys c1 c2
                 case res1 of
                   Just True -> return ((idx, res1), ys1)
                   _ -> do
                     (res2, ys2) <- Yices.checkDisjointExpr ys1 e1' e2'
                     return ((idx, res2), ys2)

        encodeRes Nothing      = '0'
        encodeRes (Just False) = '1'
        encodeRes (Just True)  = '2'
        decodeRes '1' = Just False
        decodeRes '2' = Just True
        decodeRes _   = Nothing

    workers <- getParYicesWorkers 64 (length unres)
    case (dts0, workers >= 2) of
      (DTS_Yices _ ystate0, True) -> do
          let chunks = splitContiguous workers unres
              runChunk chunk = do
                ys0 <- Yices.freshYStateForFork ystate0
                let go acc _ [] = return (reverse acc)
                    go acc ys (q:qs) = do
                      ((idx, r), ys') <- solveOneYices ys q
                      go (BSC.pack (show idx ++ ":" ++ [encodeRes r] ++ "\n") : acc) ys' qs
                linesBs <- go [] ys0 chunk
                return (BS.concat linesBs)
          mRes <- forkParChunks chunks runChunk
          case mRes of
            Just bss -> do
                let parseLine m ln =
                      case BSC.break (== ':') ln of
                        (kBs, vBs) | not (BS.null vBs) ->
                          case BSC.readInt kBs of
                            Just (idx, _) ->
                              let c = BSC.index vBs 1
                              in IM.insert idx (decodeRes c) m
                            Nothing -> m
                        _ -> m
                    resolved1 = foldl' (\m bs -> foldl' parseLine m (BSC.lines bs)) resolved0 bss
                    out = [ IM.findWithDefault Nothing idx resolved1 | (idx, _) <- indexed ]
                return (out, dts0)
            Nothing -> runSeq resolved0 unres
      _ -> runSeq resolved0 unres
  where
    runSeq resolved0 unres = do
        let step (m, st) (idx, rp, c1, c2, _) = do
              (r, st') <- checkDisjointExprWithCtx st rp rp c1 c2
              return (IM.insert idx r m, st')
        (resolved1, dts1) <- foldM step (resolved0, dts0) unres
        let out = [ IM.findWithDefault Nothing idx resolved1
                  | idx <- [0 .. length queries - 1] ]
        return (out, dts1)

-- -------------------------

genDisjointSet :: DisjointTestState -> [ARuleId] -> [ASchedulePragma] ->
                  IO (S.Set (ARuleId, ARuleId), DisjointTestState)
genDisjointSet dt_state ruleNames pragmas = do
  let meta = getMeta dt_state
      rfMap = dmRuleFacts meta
      intToLeaf = dmIntToLeaf meta
      ruleVec = IM.fromList (zip [0..] ruleNames)
      ruleIdxMap = M.fromList (zip ruleNames [0..])
      numRules = IM.size ruleVec

      -- Step 1: Insert all SPMutuallyExclusive pragma pairs directly (O(|ME pairs|))
      mePairs = extractPragmaMEPairs ruleIdxMap pragmas
      rset0 = foldl' (\s (r1, r2) ->
                         if r1 == r2
                         then s
                         else S.insert (r1, r2) (S.insert (r2, r1) s))
                     S.empty mePairs

      lookupFact :: Int -> RuleFact
      lookupFact i =
          let r = ruleVec IM.! i
          in  M.findWithDefault emptyRuleFact r rfMap

      -- Step 2: Determine individual rule satisfiability for rules that are not
      -- trivially SAT (all-pinned consistent) and not trivially UNSAT.
      (trivUnsatRules, satCheckIdsRev) =
          foldl' (\(uSet, chk) i ->
                    let rf = lookupFact i
                    in if rfTrivUnsat rf
                       then (IS.insert i uSet, chk)
                       else if rfAllPinned rf || IS.null (rfSupport rf)
                            then (uSet, chk)
                            else (uSet, i : chk))
                 (IS.empty, [])
                 [0 .. numRules - 1]
      satCheckIds = reverse satCheckIdsRev
      checkOneRuleSatSeq (unsatSet, unknownSet, st) i = do
          let r = ruleVec IM.! i
          (res, st') <- checkDisjointRulePair st (r, r)
          case res of
            Just True  -> return (IS.insert i unsatSet, unknownSet, st')
            Just False -> return (unsatSet, unknownSet, st')
            Nothing    -> return (unsatSet, IS.insert i unknownSet, st')

  satWorkers <- getParYicesWorkers 256 (length satCheckIds)
  (unsatRules, unknownRules, dt_state1) <-
      case (dt_state, satWorkers >= 2) of
        (DTS_Yices _ ystate0, True) -> do
            let chunks = splitContiguous satWorkers satCheckIds
                runSatChunk chunk = do
                  ys0 <- Yices.freshYStateForFork ystate0
                  let go acc _ [] = return (reverse acc)
                      go acc ys (i:is) = do
                        let r = ruleVec IM.! i
                        (res, ys') <- Yices.checkDisjointRulePair ys (r, r)
                        let acc' = case res of
                                     Just True  -> BSC.pack (show i ++ ":1\n") : acc
                                     Nothing    -> BSC.pack (show i ++ ":2\n") : acc
                                     Just False -> acc
                        go acc' ys' is
                  linesBs <- go [] ys0 chunk
                  return (BS.concat linesBs)
            mRes <- forkParChunks chunks runSatChunk
            case mRes of
              Just bss -> do
                  let parseLine (uS, unkS) ln =
                        case BSC.break (== ':') ln of
                          (kBs, vBs) | BS.length vBs >= 2 ->
                            case BSC.readInt kBs of
                              Just (i, _) ->
                                case BSC.index vBs 1 of
                                  '1' -> (IS.insert i uS, unkS)
                                  '2' -> (uS, IS.insert i unkS)
                                  _   -> (uS, unkS)
                              Nothing -> (uS, unkS)
                          _ -> (uS, unkS)
                      (uS', unkS') = foldl' (\acc bs -> foldl' parseLine acc (BSC.lines bs))
                                            (trivUnsatRules, IS.empty) bss
                  return (uS', unkS', dt_state)
              Nothing -> foldM checkOneRuleSatSeq (trivUnsatRules, IS.empty, dt_state) satCheckIds
        _ -> foldM checkOneRuleSatSeq (trivUnsatRules, IS.empty, dt_state) satCheckIds

  -- Step 3: Build inverted indices over interned ASupport leaf IDs.
  --   * allByLeaf:    leafId -> rules whose full support contains leafId
  --   * freeByLeaf:   leafId -> SAT rules with leafId in rfFreeSupport
  --   * pinnedByLeaf: leafId -> Map Integer [Int] (SAT rules pinning leafId == val)
  let addRuleToIdx (freeMap, pinMap, allMap) i =
          let rf = lookupFact i
              allMap' = IS.foldl' (\m l -> IM.insertWith (++) l [i] m) allMap (rfSupport rf)
          in  if IS.member i unsatRules || IS.member i unknownRules
              then (freeMap, pinMap, allMap')
              else let freeMap' = IS.foldl' (\m l -> IM.insertWith (++) l [i] m) freeMap (rfFreeSupport rf)
                       pinMap'  = IM.foldlWithKey'
                                    (\m l v -> IM.insertWith (M.unionWith (++)) l (M.singleton v [i]) m)
                                    pinMap (rfPinned rf)
                   in  (freeMap', pinMap', allMap')

      (freeByLeaf, pinnedByLeaf, allByLeaf) =
          foldl' addRuleToIdx (IM.empty, IM.empty, IM.empty) [0 .. numRules - 1]

      -- Group active leaf IDs by their base ASupport to detect any cross-slice overlaps
      -- (e.g. cfg[7:0] vs cfg[3:0] or whole cfg vs cfg[7:0]). Disjoint bit-slices
      -- (e.g. cfg[7:0] vs cfg[15:8]) do NOT overlap and generate zero pairs.
      leavesByBase :: M.Map ASupport [(Int, ASupport)]
      leavesByBase =
          IM.foldlWithKey'
            (\m lid _ ->
               let leaf = intToLeaf IM.! lid
                   base = baseOfSupport leaf
               in  M.insertWith (++) base [(lid, leaf)] m)
            M.empty allByLeaf

      -- Map each leafId to other distinct leafIds on the same base that overlap its bits.
      overlappingLeafIds :: IM.IntMap [Int]
      overlappingLeafIds =
          M.foldl'
            (\acc grp ->
               case grp of
                 []  -> acc
                 [_] -> acc
                 _   -> foldl' (\acc' (id1, l1) ->
                                  let ovs = [ id2 | (id2, l2) <- grp, id2 /= id1, supportsOverlap l1 l2 ]
                                  in  if null ovs then acc' else IM.insert id1 ovs acc')
                               acc grp)
            IM.empty leavesByBase

      -- Step 4a: Pairs from definitely UNSAT rules (any rule sharing an overlapping leaf
      -- with an UNSAT rule is immediately disjoint).
      rset1 = IS.foldl' (\acc i ->
                  let r1 = ruleVec IM.! i
                      rf1 = lookupFact i
                      peers = IS.foldl' (\ps lid ->
                                  let ovLids = lid : IM.findWithDefault [] lid overlappingLeafIds
                                  in  foldl' (\ps' l ->
                                                foldl' (flip IS.insert) ps' (IM.findWithDefault [] l allByLeaf))
                                             ps ovLids)
                                IS.empty (rfSupport rf1)
                  in  IS.foldl' (\s j ->
                          if j == i then s
                          else let r2 = ruleVec IM.! j
                               in  S.insert (r1, r2) (S.insert (r2, r1) s))
                        acc peers)
                rset0 unsatRules

      -- Step 4b: Pairs from conflicting pinned leaf values on the same leafId.
      -- Guaranteed disjoint without any SAT call!
      addDiffValPairs acc valMap =
          let groups = M.elems valMap
              go s [] = s
              go s (g:gs) =
                  let s' = foldl' (\s1 i ->
                              let r1 = ruleVec IM.! i
                              in  foldl' (\s2 g2 ->
                                      foldl' (\s3 j ->
                                          let r2 = ruleVec IM.! j
                                          in  S.insert (r1, r2) (S.insert (r2, r1) s3))
                                        s2 g2)
                                    s1 gs)
                            s g
                  in  go s' gs
          in  if M.size valMap <= 1 then acc else go acc groups

      rset2 = IM.foldl' addDiffValPairs rset1 pinnedByLeaf

      -- Step 5: Collect candidate pairs that require SAT (or syntactic) checking.
      insertCandPair :: IM.IntMap IS.IntSet -> Int -> Int -> IM.IntMap IS.IntSet
      insertCandPair m a b
        | a == b    = m
        | a < b     = IM.insertWith IS.union a (IS.singleton b) m
        | otherwise = IM.insertWith IS.union b (IS.singleton a) m

      -- 5a: Pairs sharing a leafId in rfFreeSupport (free-free) and (free-pinned)
      addFreeLeafCands acc lid freeRs =
          let goFF m [] = m
              goFF m (i:is) =
                  let m' = foldl' (\acc' j -> insertCandPair acc' i j) m is
                  in  goFF m' is
              acc1 = goFF acc freeRs
              pinGroups = M.elems (IM.findWithDefault M.empty lid pinnedByLeaf)
              acc2 = foldl' (\m1 i ->
                         foldl' (\m2 grp ->
                             foldl' (\m3 j -> insertCandPair m3 i j) m2 grp)
                           m1 pinGroups)
                       acc1 freeRs
          in  acc2

      candMap0 = IM.foldlWithKey' addFreeLeafCands IM.empty freeByLeaf

      -- 5b: Pairs from distinct overlapping bit-slices / whole-vs-slice on the same base
      candMap1 = IM.foldlWithKey'
                   (\acc lid1 ovLids ->
                      let rs1 = IM.findWithDefault [] lid1 allByLeaf
                      in  foldl' (\acc' lid2 ->
                                    if lid1 < lid2
                                    then let rs2 = IM.findWithDefault [] lid2 allByLeaf
                                         in  foldl' (\m1 i ->
                                                       foldl' (\m2 j -> insertCandPair m2 i j) m1 rs2)
                                                    acc' rs1
                                    else acc')
                                 acc ovLids)
                   candMap0 overlappingLeafIds

      -- 5c: Pairs involving unknown-satisfiability rules (conservative fallback)
      candMap = IS.foldl' (\acc i ->
                    let rf1 = lookupFact i
                        peers = IS.foldl' (\ps lid ->
                                    let ovLids = lid : IM.findWithDefault [] lid overlappingLeafIds
                                    in  foldl' (\ps' l ->
                                                  foldl' (flip IS.insert) ps' (IM.findWithDefault [] l allByLeaf))
                                               ps ovLids)
                                  IS.empty (rfSupport rf1)
                    in  IS.foldl' (\m j -> insertCandPair m i j) acc peers)
                  candMap1 unknownRules

      -- Step 6: Check remaining candidate pairs (skipping those already in rset2,
      -- then syntactic pre-filter, then SAT solver).
      hasPinNeqConflict pins neqs =
          not (IM.null pins) && not (IM.null neqs) &&
          IM.foldrWithKey (\k v acc -> acc || case IM.lookup k neqs of
                                                Just s  -> S.member v s
                                                Nothing -> False) False pins
      hasExprNeqConflict eqs neqs =
          not (M.null eqs) && not (M.null neqs) &&
          M.foldrWithKey (\k v acc -> acc || case M.lookup k neqs of
                                               Just s  -> S.member v s
                                               Nothing -> False) False eqs
      hasPinBoundConflict pins bnds =
          not (IM.null pins) && not (IM.null bnds) &&
          IM.foldrWithKey (\k v acc -> acc || case IM.lookup k bnds of
                                                Just (mLo, mHi) ->
                                                    maybe False (v <) mLo || maybe False (v >) mHi
                                                Nothing -> False) False pins
      hasBoundBoundConflict b1 b2 =
          not (IM.null b1) && not (IM.null b2) &&
          IM.foldrWithKey (\k (lo1, hi1) acc ->
                             acc || case IM.lookup k b2 of
                                      Just (lo2, hi2) ->
                                          (case (lo1, hi2) of { (Just a, Just b) -> a > b; _ -> False }) ||
                                          (case (lo2, hi1) of { (Just a, Just b) -> a > b; _ -> False })
                                      Nothing -> False) False b1
      hasOverlapPinConflict p1 p2 =
          not (IM.null overlappingLeafIds) && not (IM.null p1) && not (IM.null p2) &&
          IM.foldrWithKey (\lid1 v1 acc ->
                             acc || case IM.lookup lid1 overlappingLeafIds of
                                      Nothing -> False
                                      Just ovs ->
                                        let l1 = intToLeaf IM.! lid1
                                        in any (\lid2 ->
                                                  case IM.lookup lid2 p2 of
                                                    Just v2 -> slicesConflict l1 v1 (intToLeaf IM.! lid2) v2
                                                    Nothing -> False) ovs) False p1
      orContradictsFact disj rfOther =
          let baseLf = LeafFacts
                { lfPin      = IM.foldlWithKey' (\m lid v -> M.insert (intToLeaf IM.! lid) v m) M.empty (rfPinned rfOther)
                , lfNeqPin   = IM.foldlWithKey' (\m lid s -> M.insert (intToLeaf IM.! lid) s m) M.empty (rfNeqPins rfOther)
                , lfPosDefs  = rfPosDefs rfOther
                , lfNegDefs  = rfNegDefs rfOther
                , lfExprEqs  = rfExprEqs rfOther
                , lfExprNeqs = rfExprNeqs rfOther
                , lfBounds   = IM.foldlWithKey' (\m lid b -> M.insert (intToLeaf IM.! lid) b m) M.empty (rfBounds rfOther)
                , lfOrs      = []
                , lfUnsat    = False
                , lfAllPin   = False
                , lfVis      = S.empty
                }
          in all (\br -> lfUnsat (extendLeafFacts (dmIdToDef meta) (dmPortMap meta) baseLf br)) disj

      syntacticDisjointRules rf1 rf2 =
          not (S.disjoint (rfPosDefs rf1) (rfNegDefs rf2))
          || not (S.disjoint (rfNegDefs rf1) (rfPosDefs rf2))
          || hasConflictingMap (rfExprEqs rf1) (rfExprEqs rf2)
          || hasPinNeqConflict (rfPinned rf1) (rfNeqPins rf2)
          || hasPinNeqConflict (rfPinned rf2) (rfNeqPins rf1)
          || hasExprNeqConflict (rfExprEqs rf1) (rfExprNeqs rf2)
          || hasExprNeqConflict (rfExprEqs rf2) (rfExprNeqs rf1)
          || hasPinBoundConflict (rfPinned rf1) (rfBounds rf2)
          || hasPinBoundConflict (rfPinned rf2) (rfBounds rf1)
          || hasBoundBoundConflict (rfBounds rf1) (rfBounds rf2)
          || hasOverlapPinConflict (rfPinned rf1) (rfPinned rf2)
          || (not (null (rfOrs rf1)) && any (`orContradictsFact` rf2) (rfOrs rf1))
          || (not (null (rfOrs rf2)) && any (`orContradictsFact` rf1) (rfOrs rf2))

      candPairs = [ (i, j) | (i, js) <- IM.toList candMap, j <- IS.toList js ]

      -- Pre-filter candPairs in pure Haskell (skip already-known & syntactic disjoints)
      -- before dispatching only the remaining Yices-only pairs.
      (rset3, yicesPairsRev) =
          foldl' (\(rset, yps) (i, j) ->
                    let r1 = ruleVec IM.! i
                        r2 = ruleVec IM.! j
                    in if S.member (r1, r2) rset
                       then (rset, yps)
                       else let rf1 = lookupFact i
                                rf2 = lookupFact j
                            in if syntacticDisjointRules rf1 rf2
                               then (S.insert (r1, r2) (S.insert (r2, r1) rset), yps)
                               else (rset, (i, j) : yps))
                 (rset2, [])
                 candPairs
      yicesPairs = reverse yicesPairsRev

      checkYicesPairSeq (rset, st) (i, j) = do
          let r1 = ruleVec IM.! i
              r2 = ruleVec IM.! j
          (res, st') <- checkDisjointRulePair st (r1, r2)
          let rset' = case res of
                        Just True -> S.insert (r1, r2) (S.insert (r2, r1) rset)
                        _         -> rset
          return (rset', st')

  pairWorkers <- getParYicesWorkers 256 (length yicesPairs)
  (rsetFinal, dt_state2) <-
      case (dt_state1, pairWorkers >= 2) of
        (DTS_Yices _ ystate1, True) -> do
            let chunks = splitContiguous pairWorkers yicesPairs
                runPairChunk chunk = do
                  ys0 <- Yices.freshYStateForFork ystate1
                  let go acc _ [] = return (reverse acc)
                      go acc ys ((i, j):ps) = do
                        let r1 = ruleVec IM.! i
                            r2 = ruleVec IM.! j
                        (res, ys') <- Yices.checkDisjointRulePair ys (r1, r2)
                        let acc' = case res of
                                     Just True -> BSC.pack (show i ++ " " ++ show j ++ "\n") : acc
                                     _         -> acc
                        go acc' ys' ps
                  linesBs <- go [] ys0 chunk
                  return (BS.concat linesBs)
            mRes <- forkParChunks chunks runPairChunk
            case mRes of
              Just bss -> do
                  let parsePair s ln =
                        case BSC.readInt ln of
                          Just (i, rest) ->
                            case BSC.readInt (BSC.drop 1 rest) of
                              Just (j, _) ->
                                let r1 = ruleVec IM.! i
                                    r2 = ruleVec IM.! j
                                in S.insert (r1, r2) (S.insert (r2, r1) s)
                              Nothing -> s
                          Nothing -> s
                      rsetOut = foldl' (\s bs -> foldl' parsePair s (BSC.lines bs)) rset3 bss
                  return (rsetOut, dt_state1)
              Nothing -> foldM checkYicesPairSeq (rset3, dt_state1) yicesPairs
        _ -> foldM checkYicesPairSeq (rset3, dt_state1) yicesPairs
  return (rsetFinal, dt_state2)


checkDisjointRulePair :: DisjointTestState -> (ARuleId, ARuleId) ->
                         IO (Maybe Bool, DisjointTestState)
checkDisjointRulePair (DTS_Yices meta yices_state) p = do
    (res, yices_state') <- Yices.checkDisjointRulePair yices_state p
    return (res, DTS_Yices meta yices_state')
checkDisjointRulePair (DTS_STP meta stp_state) p = do
    (res, stp_state') <- STP.checkDisjointRulePair stp_state p
    return (res, DTS_STP meta stp_state')

-- -------------------------

extractPragmaMEPairs :: M.Map ARuleId Int -> [ASchedulePragma] -> [(ARuleId, ARuleId)]
extractPragmaMEPairs ruleIdxMap spms = concatMap goPragma spms
  where
    goPragma (SPMutuallyExclusive idss) = goGroups idss
    goPragma _                          = []
    goGroups [] = []
    goGroups ([]:rest) = goGroups rest
    goGroups (ids:rest) =
        let validIds = filter (`M.member` ruleIdxMap) ids
            otherIds = [ r | grp <- rest, r <- grp, M.member r ruleIdxMap ]
        in  [ (r1, r2) | r1 <- validIds, r2 <- otherIds ] ++ goGroups rest

-- -------------------------
-- Support map and structural fact extraction

data ASupport = DMethod AId AId -- state port
                | DLeaf AId
                | DDef ADef AId
                | DClkGate AId AId
                | DTask AId
                | DBitSlice ASupport !Integer !Integer -- (baseLeaf, hi, lo) with hi >= lo >= 0
                deriving (Show, Eq, Ord)

emptyRuleFact :: RuleFact
emptyRuleFact = RuleFact IS.empty IM.empty IM.empty IM.empty IS.empty S.empty S.empty M.empty M.empty [] False True

isLeafDef :: ASupport -> Bool
isLeafDef (DDef _ _) = False
isLeafDef _          = True

baseOfSupport :: ASupport -> ASupport
baseOfSupport (DBitSlice b _ _) = b
baseOfSupport x                 = x

supportsOverlap :: ASupport -> ASupport -> Bool
supportsOverlap (DBitSlice b1 hi1 lo1) (DBitSlice b2 hi2 lo2) =
    b1 == b2 && lo1 <= hi2 && lo2 <= hi1
supportsOverlap (DBitSlice b1 _ _) l2 = b1 == l2
supportsOverlap l1 (DBitSlice b2 _ _) = l1 == b2
supportsOverlap l1 l2                 = l1 == l2

-- Returns True iff no two distinct keys in the pinned map overlap on the same base leaf.
noCrossSliceOverlap :: M.Map ASupport Integer -> Bool
noCrossSliceOverlap pin
  | M.size pin <= 1 = True
  | otherwise =
      let byBase = M.foldlWithKey'
                     (\m k _ -> M.insertWith (++) (baseOfSupport k) [k] m)
                     M.empty pin
          grpOk []  = True
          grpOk [_] = True
          grpOk (x:xs) = all (not . supportsOverlap x) xs && grpOk xs
      in  all grpOk (M.elems byBase)

hasConflictingMap :: (Ord k, Eq v) => M.Map k v -> M.Map k v -> Bool
hasConflictingMap m1 m2
  | M.null m1 || M.null m2 = False
  | M.size m1 <= M.size m2 =
      M.foldrWithKey (\k v acc -> acc || case M.lookup k m2 of
                                           Just v2 -> v /= v2
                                           Nothing -> False) False m1
  | otherwise = hasConflictingMap m2 m1

-- Resolve an expression to a whole 0-ary ASupport leaf (following ASDef aliases).
-- Only 0-ary leaves (no method call arguments) can be safely pinned as constants.
exprToBaseLeaf :: M.Map AId ADef -> M.Map AId VModInfo -> Int -> AExpr -> Maybe ASupport
exprToBaseLeaf _ _ 0 _ = Nothing
exprToBaseLeaf idToDef portMap depth (ASDef _ i) =
    case M.lookup i idToDef of
      Just (ADef _ _ rhs _) -> exprToBaseLeaf idToDef portMap (depth - 1) rhs
      Nothing               -> Nothing
exprToBaseLeaf _ portMap _ e@(AMethCall { ae_args = [] }) =
    case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
      [vlogport] -> Just (DMethod (ae_objid e) vlogport)
      _          -> Nothing
exprToBaseLeaf _ portMap _ e@(AMethValue {}) =
    case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
      [vlogport] -> Just (DMethod (ae_objid e) vlogport)
      _          -> Nothing
exprToBaseLeaf _ portMap _ (ATupleSel _ e@(AMethCall { ae_args = [] }) idx) =
    let ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
    in  Just (DMethod (ae_objid e) (genericIndex ports (idx - 1)))
exprToBaseLeaf _ portMap _ (ATupleSel _ e@(AMethValue {}) idx) =
    let ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
    in  Just (DMethod (ae_objid e) (genericIndex ports (idx - 1)))
exprToBaseLeaf _ _ _ (ASPort { ae_objid = i })            = Just (DLeaf i)
exprToBaseLeaf _ _ _ (ASParam { ae_objid = i })           = Just (DLeaf i)
exprToBaseLeaf _ _ _ (ATaskValue { ae_objid = i })        = Just (DTask i)
exprToBaseLeaf _ _ _ (AMGate { ae_objid = i, ae_clkid = clk }) = Just (DClkGate i clk)
exprToBaseLeaf _ _ _ _                                    = Nothing

-- Resolve an expression to either a whole 0-ary leaf or a constant bit-slice of one.
exprToLeaf :: M.Map AId ADef -> M.Map AId VModInfo -> Int -> AExpr -> Maybe ASupport
exprToLeaf _ _ 0 _ = Nothing
exprToLeaf idToDef portMap depth (ASDef _ i) =
    case M.lookup i idToDef of
      Just (ADef _ _ rhs _) -> exprToLeaf idToDef portMap (depth - 1) rhs
      Nothing               -> Nothing
exprToLeaf idToDef portMap depth
    (APrim _ _ PrimExtract [base, ASInt _ _ (IntLit _ _ hi), ASInt _ _ (IntLit _ _ lo)])
  | hi >= lo && lo >= 0 =
      case exprToBaseLeaf idToDef portMap (depth - 1) base of
        Just baseLeaf -> Just (DBitSlice baseLeaf hi lo)
        Nothing       -> Nothing
exprToLeaf idToDef portMap depth e = exprToBaseLeaf idToDef portMap depth e

-- Check if two pinned values on overlapping ASupports (same base) conflict on their
-- overlapping bit range.
slicesConflict :: ASupport -> Integer -> ASupport -> Integer -> Bool
slicesConflict l1 v1 l2 v2 =
    case (l1, l2) of
      (DBitSlice b1 hi1 lo1, DBitSlice b2 hi2 lo2)
        | b1 == b2 ->
            let ovLo = max lo1 lo2
                ovHi = min hi1 hi2
            in if ovLo <= ovHi
               then let w = fromIntegral (ovHi - ovLo + 1) :: Int
                        mask = (1 `shiftL` w) - 1
                        bits1 = (v1 `shiftR` fromIntegral (ovLo - lo1)) .&. mask
                        bits2 = (v2 `shiftR` fromIntegral (ovLo - lo2)) .&. mask
                    in bits1 /= bits2
               else False
        | otherwise -> False
      (DBitSlice b1 hi1 lo1, b2)
        | b1 == b2 ->
            let w = fromIntegral (hi1 - lo1 + 1) :: Int
                mask = (1 `shiftL` w) - 1
                bits1 = v1 .&. mask
                bits2 = (v2 `shiftR` fromIntegral lo1) .&. mask
            in bits1 /= bits2
        | otherwise -> False
      (b1, DBitSlice b2 hi2 lo2)
        | b1 == b2 ->
            let w = fromIntegral (hi2 - lo2 + 1) :: Int
                mask = (1 `shiftL` w) - 1
                bits1 = (v1 `shiftR` fromIntegral lo2) .&. mask
                bits2 = v2 .&. mask
            in bits1 /= bits2
        | otherwise -> False
      _ -> l1 == l2 && v1 /= v2

-- Check if any two distinct keys in the pinned map have conflicting overlapping bits.
hasSlicePinConflict :: M.Map ASupport Integer -> Bool
hasSlicePinConflict pin
  | M.size pin <= 1 = False
  | otherwise =
      let byBase = M.foldlWithKey'
                     (\m k v -> M.insertWith (++) (baseOfSupport k) [(k, v)] m)
                     M.empty pin
          grpConflict [] = False
          grpConflict [_] = False
          grpConflict ((k1, v1):xs) =
              any (\(k2, v2) -> slicesConflict k1 v1 k2 v2) xs || grpConflict xs
      in any grpConflict (M.elems byBase)

data LeafFacts = LeafFacts
    { lfPin      :: !(M.Map ASupport Integer)
    , lfNeqPin   :: !(M.Map ASupport (S.Set Integer))
    , lfPosDefs  :: !(S.Set AId)
    , lfNegDefs  :: !(S.Set AId)
    , lfExprEqs  :: !(M.Map AExpr Integer)
    , lfExprNeqs :: !(M.Map AExpr (S.Set Integer))
    , lfBounds   :: !(M.Map ASupport (Maybe Integer, Maybe Integer))
    , lfOrs      :: ![[AExpr]]
    , lfUnsat    :: !Bool
    , lfAllPin   :: !Bool
    , lfVis      :: !(S.Set AId)
    }

emptyLeafFacts :: LeafFacts
emptyLeafFacts = LeafFacts M.empty M.empty S.empty S.empty M.empty M.empty M.empty [] False True S.empty

extendLeafFacts :: M.Map AId ADef -> M.Map AId VModInfo -> LeafFacts -> AExpr -> LeafFacts
extendLeafFacts idToDef portMap st0 e0 = go st0 e0
  where
    insertPin k v m neqs bnds u =
        let uNeq = case M.lookup k neqs of
                     Just s  -> S.member v s
                     Nothing -> False
            uBnd = case M.lookup k bnds of
                     Just (mLo, mHi) -> maybe False (v <) mLo || maybe False (v >) mHi
                     Nothing         -> False
        in case M.lookup k m of
             Just v0 -> (m, u || v0 /= v || uNeq || uBnd)
             Nothing -> (M.insert k v m, u || uNeq || uBnd)

    insertNeq k v m pins u =
        let uPin = case M.lookup k pins of
                     Just v0 -> v0 == v
                     Nothing -> False
            m' = M.insertWith S.union k (S.singleton v) m
        in (m', u || uPin)

    insertExprEq k v m neqs u =
        let uNeq = case M.lookup k neqs of
                     Just s  -> S.member v s
                     Nothing -> False
        in case M.lookup k m of
             Just v0 -> (m, u || v0 /= v || uNeq)
             Nothing -> (M.insert k v m, u || uNeq)

    insertExprNeq k v m eqs u =
        let uEq = case M.lookup k eqs of
                    Just v0 -> v0 == v
                    Nothing -> False
            m' = M.insertWith S.union k (S.singleton v) m
        in (m', u || uEq)

    insertBound k newLo newHi bnds pins u =
        let (oldLo, oldHi) = M.findWithDefault (Nothing, Nothing) k bnds
            lo' = case (oldLo, newLo) of
                    (Just a, Just b) -> Just (max a b)
                    (Just a, Nothing) -> Just a
                    (Nothing, Just b) -> Just b
                    (Nothing, Nothing) -> Nothing
            hi' = case (oldHi, newHi) of
                    (Just a, Just b) -> Just (min a b)
                    (Just a, Nothing) -> Just a
                    (Nothing, Just b) -> Just b
                    (Nothing, Nothing) -> Nothing
            uRange = case (lo', hi') of
                       (Just a, Just b) -> a > b
                       _                -> False
            uPin = case M.lookup k pins of
                     Just v0 -> maybe False (v0 <) lo' || maybe False (v0 >) hi'
                     Nothing -> False
        in (M.insert k (lo', hi') bnds, u || uRange || uPin)

    mkNot x = APrim dummy_id aTBool PrimBNot [x]

    go st _ | lfUnsat st = st
    go st e
      | isFalse e = st { lfUnsat = True, lfAllPin = False }
      | isTrue e  = st
    go st (ASDef _ i) =
        let u' = lfUnsat st || S.member i (lfNegDefs st)
            p' = S.insert i (lfPosDefs st)
        in if u' || S.member i (lfVis st)
           then st { lfPosDefs = p', lfUnsat = u' }
           else case M.lookup i idToDef of
                  Just (ADef _ _ rhs _) ->
                      go (st { lfPosDefs = p', lfUnsat = u', lfVis = S.insert i (lfVis st) }) rhs
                  Nothing ->
                      st { lfPosDefs = p', lfUnsat = u', lfAllPin = False, lfVis = S.insert i (lfVis st) }
    go st (APrim _ _ PrimBAnd es) = foldl' go st es
    go st e@(APrim _ _ PrimBOr es) =
        let (eqs', u1) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
            ors' = if length es >= 2 && length es <= 8 then es : lfOrs st else lfOrs st
        in st { lfExprEqs = eqs', lfOrs = ors', lfUnsat = u1, lfAllPin = False }
    go st (APrim _ _ PrimBNot [inner])
      | isTrue inner  = st { lfUnsat = True, lfAllPin = False }
      | isFalse inner = st
      | APrim _ _ PrimBNot [inner2] <- inner = go st inner2
      | APrim _ _ PrimBOr es <- inner = foldl' go st (map mkNot es)
      | otherwise =
          let (n', u1) = case inner of
                           ASDef _ i -> (S.insert i (lfNegDefs st), lfUnsat st || S.member i (lfPosDefs st))
                           _         -> (lfNegDefs st, lfUnsat st)
              st1 = st { lfNegDefs = n', lfUnsat = u1 }
          in if u1 then st1
             else case inner of
                    ASDef _ i | Just (ADef _ _ rhs _) <- M.lookup i idToDef ->
                        case rhs of
                          APrim _ _ PrimBNot [inner2] -> go st1 inner2
                          APrim _ _ PrimBOr es        -> foldl' go st1 (map mkNot es)
                          APrim _ _ PrimEQ [lhs, ASInt _ _ (IntLit _ _ v)] ->
                              handleNotEq st1 inner lhs v
                          APrim _ _ PrimEQ [ASInt _ _ (IntLit _ _ v), rhs'] ->
                              handleNotEq st1 inner rhs' v
                          APrim _ _ PrimULT [lhs, ASInt _ _ (IntLit _ _ c)] ->
                              handleNotULT st1 inner lhs c
                          APrim _ _ PrimULE [lhs, ASInt _ _ (IntLit _ _ c)] ->
                              handleNotULE st1 inner lhs c
                          _ -> handleNotLeafOrExpr st1 inner
                    APrim _ _ PrimEQ [lhs, ASInt _ _ (IntLit _ _ v)] ->
                        handleNotEq st1 inner lhs v
                    APrim _ _ PrimEQ [ASInt _ _ (IntLit _ _ v), rhs'] ->
                        handleNotEq st1 inner rhs' v
                    APrim _ _ PrimULT [lhs, ASInt _ _ (IntLit _ _ c)] ->
                        handleNotULT st1 inner lhs c
                    APrim _ _ PrimULE [lhs, ASInt _ _ (IntLit _ _ c)] ->
                        handleNotULE st1 inner lhs c
                    _ -> handleNotLeafOrExpr st1 inner
    go st e@(APrim _ _ PrimEQ [lhs, ASInt _ _ (IntLit _ _ v)]) =
        let (eqs1, u0) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
            (eqs2, u1) = insertExprEq lhs v eqs1 (lfExprNeqs st) u0
        in case exprToLeaf idToDef portMap 8 lhs of
             Just leaf ->
                 let (pin', u2) = insertPin leaf v (lfPin st) (lfNeqPin st) (lfBounds st) u1
                 in st { lfPin = pin', lfExprEqs = eqs2, lfUnsat = u2 }
             Nothing -> st { lfExprEqs = eqs2, lfUnsat = u1, lfAllPin = False }
    go st e@(APrim _ _ PrimEQ [ASInt _ _ (IntLit _ _ v), rhs]) =
        let (eqs1, u0) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
            (eqs2, u1) = insertExprEq rhs v eqs1 (lfExprNeqs st) u0
        in case exprToLeaf idToDef portMap 8 rhs of
             Just leaf ->
                 let (pin', u2) = insertPin leaf v (lfPin st) (lfNeqPin st) (lfBounds st) u1
                 in st { lfPin = pin', lfExprEqs = eqs2, lfUnsat = u2 }
             Nothing -> st { lfExprEqs = eqs2, lfUnsat = u1, lfAllPin = False }
    go st e@(APrim _ _ PrimULT [lhs, ASInt _ _ (IntLit _ _ c)]) =
        let (eqs1, u0) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
        in if c <= 0
           then st { lfExprEqs = eqs1, lfUnsat = True, lfAllPin = False }
           else case exprToLeaf idToDef portMap 8 lhs of
                  Just leaf ->
                      let (bnds', u1) = insertBound leaf Nothing (Just (c - 1)) (lfBounds st) (lfPin st) u0
                      in st { lfExprEqs = eqs1, lfBounds = bnds', lfUnsat = u1, lfAllPin = False }
                  Nothing -> st { lfExprEqs = eqs1, lfUnsat = u0, lfAllPin = False }
    go st e@(APrim _ _ PrimULE [lhs, ASInt _ _ (IntLit _ _ c)]) =
        let (eqs1, u0) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
        in case exprToLeaf idToDef portMap 8 lhs of
             Just leaf ->
                 let (bnds', u1) = insertBound leaf Nothing (Just c) (lfBounds st) (lfPin st) u0
                 in st { lfExprEqs = eqs1, lfBounds = bnds', lfUnsat = u1, lfAllPin = False }
             Nothing -> st { lfExprEqs = eqs1, lfUnsat = u0, lfAllPin = False }
    go st e =
        case exprToLeaf idToDef portMap 8 e of
          Just leaf ->
              let (pin', u1) = insertPin leaf 1 (lfPin st) (lfNeqPin st) (lfBounds st) (lfUnsat st)
              in st { lfPin = pin', lfUnsat = u1 }
          Nothing ->
              let (eqs', u1) = insertExprEq e 1 (lfExprEqs st) (lfExprNeqs st) (lfUnsat st)
              in st { lfExprEqs = eqs', lfUnsat = u1, lfAllPin = False }

    handleNotLeafOrExpr st1 inner =
        case exprToLeaf idToDef portMap 8 inner of
          Just leaf ->
              let (pin', u2) = insertPin leaf 0 (lfPin st1) (lfNeqPin st1) (lfBounds st1) (lfUnsat st1)
              in st1 { lfPin = pin', lfUnsat = u2 }
          Nothing ->
              let (eqs', u2) = insertExprEq inner 0 (lfExprEqs st1) (lfExprNeqs st1) (lfUnsat st1)
              in st1 { lfExprEqs = eqs', lfUnsat = u2, lfAllPin = False }

    handleNotEq st1 inner lhs v =
        let (eqs', u1) = insertExprEq inner 0 (lfExprEqs st1) (lfExprNeqs st1) (lfUnsat st1)
            (eneqs', u2) = insertExprNeq lhs v (lfExprNeqs st1) eqs' u1
        in case exprToLeaf idToDef portMap 8 lhs of
             Just leaf ->
                 let (neqs', u3) = insertNeq leaf v (lfNeqPin st1) (lfPin st1) u2
                 in st1 { lfNeqPin = neqs', lfExprEqs = eqs', lfExprNeqs = eneqs', lfUnsat = u3, lfAllPin = False }
             Nothing ->
                 st1 { lfExprEqs = eqs', lfExprNeqs = eneqs', lfUnsat = u2, lfAllPin = False }

    handleNotULT st1 inner lhs c =
        let (eqs', u1) = insertExprEq inner 0 (lfExprEqs st1) (lfExprNeqs st1) (lfUnsat st1)
        in case exprToLeaf idToDef portMap 8 lhs of
             Just leaf ->
                 let (bnds', u2) = insertBound leaf (Just c) Nothing (lfBounds st1) (lfPin st1) u1
                 in st1 { lfExprEqs = eqs', lfBounds = bnds', lfUnsat = u2, lfAllPin = False }
             Nothing -> st1 { lfExprEqs = eqs', lfUnsat = u1, lfAllPin = False }

    handleNotULE st1 inner lhs c =
        let (eqs', u1) = insertExprEq inner 0 (lfExprEqs st1) (lfExprNeqs st1) (lfUnsat st1)
        in case exprToLeaf idToDef portMap 8 lhs of
             Just leaf ->
                 let (bnds', u2) = insertBound leaf (Just (c + 1)) Nothing (lfBounds st1) (lfPin st1) u1
                 in st1 { lfExprEqs = eqs', lfBounds = bnds', lfUnsat = u2, lfAllPin = False }
             Nothing -> st1 { lfExprEqs = eqs', lfUnsat = u1, lfAllPin = False }

-- Collect pinned 0-ary leaf/slice assignments, negated equalities, unsigned bounds,
-- positive/negative def IDs, expression equalities, small disjunctions, syntactic UNSAT
-- flag, and whether all conjuncts were pure 0-ary leaf/slice pins.
collectLeafFacts :: M.Map AId ADef -> M.Map AId VModInfo -> [AExpr] -> LeafFacts
collectLeafFacts idToDef portMap es0 =
    let st0 = foldl' (extendLeafFacts idToDef portMap) emptyLeafFacts es0
        st1 = if not (lfUnsat st0) && hasSlicePinConflict (lfPin st0)
              then st0 { lfUnsat = True, lfAllPin = False }
              else st0
        st2 = if not (lfUnsat st1) && not (null (lfOrs st1))
              then let base = st1 { lfOrs = [] }
                       branchDead br =
                           let s = extendLeafFacts idToDef portMap base br
                           in lfUnsat s || hasSlicePinConflict (lfPin s)
                       anyOrDead = any (all branchDead) (lfOrs st1)
                   in if anyOrDead then st1 { lfUnsat = True, lfAllPin = False } else st1
              else st1
    in st2

buildDisjointMeta :: [ADef] -> [AVInst] -> [(ARuleId, [AExpr], Maybe ARuleId)] -> DisjointMeta
buildDisjointMeta adefs avis rs =
    DisjointMeta { dmRuleFacts  = ruleFacts
                 , dmIdToDef    = idToDef
                 , dmPortMap    = portMap
                 , dmLeafToInt  = leafToIntFinal
                 , dmIntToLeaf  = intToLeafFinal
                 }
  where
    idToDef :: M.Map AId ADef
    idToDef = M.fromList [ (i, def) | def@(ADef i _ _ _) <- adefs ]

    err i = error $ "DisjointTest::buildSupportMap Invalid lookup in idtodefmap: " ++ show i ++ "\n" ++ show idToDef

    portMap :: M.Map AId VModInfo
    portMap = M.fromList [ (avi_vname avi, avi_vmi avi) | avi <- avis ]

    -- Intern ASupport leaves to dense Int IDs while building support sets as IntSet
    internLeaf :: (M.Map ASupport Int, IM.IntMap ASupport, Int) -> ASupport ->
                  (Int, (M.Map ASupport Int, IM.IntMap ASupport, Int))
    internLeaf st@(l2i, i2l, nxt) l =
        case M.lookup l l2i of
          Just lid -> (lid, st)
          Nothing  -> (nxt, (M.insert l nxt l2i, IM.insert nxt l i2l, nxt + 1))

    internLeaves :: (M.Map ASupport Int, IM.IntMap ASupport, Int) -> [ASupport] ->
                    (IS.IntSet, (M.Map ASupport Int, IM.IntMap ASupport, Int))
    internLeaves st0 ls =
        foldl' (\(s, st) l -> let (lid, st') = internLeaf st l in (IS.insert lid s, st'))
               (IS.empty, st0) ls

    (supportMap, (leafToInt0, intToLeaf0, nextLeafId0)) =
        foldl' generator (M.empty, (M.empty, IM.empty, 0)) [ (i, es) | (i, es, _) <- rs ]

    generator :: (AExprs a) =>
                 (M.Map AId IS.IntSet, (M.Map ASupport Int, IM.IntMap ASupport, Int)) ->
                 (AId, a) ->
                 (M.Map AId IS.IntSet, (M.Map ASupport Int, IM.IntMap ASupport, Int))
    generator acc@(m, _) (i, es)
      | M.member i m = acc
      | otherwise    = (m'', internSt2)
      where
        fanins = findAExprs findSupport es
        faninIds = [ di | (DDef _ di) <- fanins ]
        (m', internSt1) = foldl' generator acc [ (di, def) | (DDef def di) <- fanins ]
        (localSupports, internSt2) = internLeaves internSt1 (filter isLeafDef fanins)
        childSupports = IS.unions $ map (\di -> M.findWithDefault IS.empty di m') faninIds
        m'' = M.insert i (IS.union localSupports childSupports) m'

    findSupport :: AExpr -> [ASupport]
    findSupport (ASDef _ i) = [DDef def i]
        where def = M.findWithDefault (err i) i idToDef
    findSupport (APrim _ _ PrimExtract [base, ASInt _ _ (IntLit _ _ hi), ASInt _ _ (IntLit _ _ lo)])
      | hi >= lo && lo >= 0 =
          case exprToBaseLeaf idToDef portMap 8 base of
            Just baseLeaf -> [DBitSlice baseLeaf hi lo]
            Nothing       -> findAExprs findSupport [base]
    findSupport (APrim { ae_args = es }) = findAExprs findSupport es
    findSupport e@(AMethCall { ae_args = es }) =
      case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
        [vlogport] -> findAExprs findSupport es ++ [DMethod (ae_objid e) vlogport]
        ports -> internalError ("buildSupportMap: unexpected output ports: "
                                ++ ppReadable (ae_objid e, ameth_id e, ports))
    findSupport e@(AMethValue {}) =
      case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
        [vlogport] -> [DMethod (ae_objid e) vlogport]
        ports -> internalError ("buildSupportMap: unexpected output ports: "
                                ++ ppReadable (ae_objid e, ameth_id e, ports))
    findSupport (ATupleSel _ e@(AMethCall { ae_args = es }) idx) =
        findAExprs findSupport es ++ [DMethod (ae_objid e) vlogport]
        where
          ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
          vlogport = genericIndex ports (idx - 1)
    findSupport (ATupleSel _ e@(AMethValue {}) idx) =
        [DMethod (ae_objid e) vlogport]
        where
          ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
          vlogport = genericIndex ports (idx - 1)
    findSupport (ANoInlineFunCall { ae_args = es }) = findAExprs findSupport es
    findSupport (ATaskValue { ae_objid = i })       = [DTask i]
    findSupport (ASPort { ae_objid = i })           = [DLeaf i]
    findSupport (ASParam { ae_objid = i })          = [DLeaf i]
    findSupport (ASInout { ae_expi = aio })         = findAExprs findSupport (ainout_wire aio)
    findSupport (AMGate { ae_objid = i, ae_clkid = clk }) = [DClkGate i clk]
    findSupport _                                   = []

    (ruleFacts, (leafToIntFinal, intToLeafFinal, _)) =
        foldl' buildRuleFact (M.empty, (leafToInt0, intToLeaf0, nextLeafId0)) rs

    buildRuleFact (rfAcc, internSt) (rid, es0, _) =
        let sup = M.findWithDefault IS.empty rid supportMap
            lf = collectLeafFacts idToDef portMap es0
            allPin = lfAllPin lf && noCrossSliceOverlap (lfPin lf)
            (pinInt, internSt1) =
                M.foldlWithKey'
                  (\(im, st) k v ->
                     let (lid, st') = internLeaf st k
                     in  (IM.insert lid v im, st'))
                  (IM.empty, internSt) (lfPin lf)
            (neqInt, internSt2) =
                M.foldlWithKey'
                  (\(im, st) k s ->
                     let (lid, st') = internLeaf st k
                     in  (IM.insert lid s im, st'))
                  (IM.empty, internSt1) (lfNeqPin lf)
            (bndInt, internSt3) =
                M.foldlWithKey'
                  (\(im, st) k b ->
                     let (lid, st') = internLeaf st k
                     in  (IM.insert lid b im, st'))
                  (IM.empty, internSt2) (lfBounds lf)
            pinnedKeySet = IM.keysSet pinInt
            freeSup = IS.difference sup pinnedKeySet
            rf = RuleFact
                   { rfSupport     = sup
                   , rfPinned      = pinInt
                   , rfNeqPins     = neqInt
                   , rfBounds      = bndInt
                   , rfFreeSupport = freeSup
                   , rfPosDefs     = lfPosDefs lf
                   , rfNegDefs     = lfNegDefs lf
                   , rfExprEqs     = lfExprEqs lf
                   , rfExprNeqs    = lfExprNeqs lf
                   , rfOrs         = lfOrs lf
                   , rfTrivUnsat   = lfUnsat lf
                   , rfAllPinned   = allPin
                   }
        in  (M.insert rid rf rfAcc, internSt3)

-- -------------------------
getMeta :: DisjointTestState -> DisjointMeta
getMeta (DTS_Yices meta _) = meta
getMeta (DTS_STP meta _)   = meta


instance PPrint ASupport where
    pPrint d _ (DMethod i m) = parens $ text "DMethod" <+> pPrint d 0 (i,m)
    pPrint d _ (DLeaf   i)   = parens $ text "DLeaf" <+> pPrint d 0 i
    pPrint d _ (DDef _ i)    = parens $ text "DDef" <+> pPrint d 0 i
    pPrint d _ (DClkGate m c) = parens $ text "DClkGate" <+> pPrint d 0 (m,c)
    pPrint d _ (DTask i)    = parens $ text "DTask" <+> pPrint d 0 i
    pPrint d _ (DBitSlice b hi lo) =
        parens $ text "DBitSlice" <+> pPrint d 0 b <+> pPrint d 0 (hi, lo)
