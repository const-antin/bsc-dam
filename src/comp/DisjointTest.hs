module DisjointTest(
                    DisjointTestState,
                    initDisjointTestState,
                    addADefToDisjointTestState,
                    checkDisjointExpr,
                    checkDisjointExprWithCtx,
                    genDisjointSet,
                    RuleDisjointTest
                   ) where

import qualified Data.Set as S
import qualified Data.Map.Strict as M
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import Control.Monad(foldM)
import Data.List (foldl', genericIndex)

import Error(ErrorHandle, internalError)
import Pretty
import PPrint(PPrint(..), ppReadable)

import Flags
import ASyntax
import ASyntaxUtil(AExprs(..), aAnd)
import Prim(PrimOp(PrimBAnd, PrimBNot, PrimEQ, PrimExtract))
import IntLit(IntLit(..))
import Pragma

import VModInfo(VModInfo)
import AExpr2Util(getMethodOutputPorts)

import qualified AExpr2STP as STP
         (SState, initSState, addADefToSState,
          checkDisjointRulePair, checkDisjointExpr)
import qualified AExpr2Yices as Yices
         (YState, initYState, addADefToYState,
          checkDisjointRulePair, checkDisjointExpr)

-- -------------------------

type RuleDisjointTest = ARuleId -> ARuleId -> Bool

-- Precomputed per-rule structural facts for exact support factoring and
-- syntactic disjointness pre-filtering.
-- Support leaves are interned to dense Int IDs for fast IntSet operations.
data RuleFact = RuleFact
    { rfSupport     :: !IS.IntSet
    , rfPinned      :: !(IM.IntMap Integer)
    , rfFreeSupport :: !IS.IntSet
    , rfPosDefs     :: !(S.Set AId)
    , rfNegDefs     :: !(S.Set AId)
    , rfExprEqs     :: !(M.Map AExpr Integer)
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
      let (pin, _, _, _, unsat, allPin, _) =
              collectLeafFacts (dmIdToDef meta) (dmPortMap meta) [e1, e2]
      in  if unsat
          then Just True
          else if allPin && noCrossSliceOverlap pin
               then Just False
               else Nothing
  where
    isDirectNeg (APrim _ _ PrimBNot [x]) y = x == y
    isDirectNeg x (APrim _ _ PrimBNot [y]) = x == y
    isDirectNeg _ _                        = False

checkDisjointExpr :: DisjointTestState -> AExpr -> AExpr ->
                     IO (Maybe Bool, DisjointTestState)
checkDisjointExpr dts e1 e2 =
    case fastCheckDisjointExprs (getMeta dts) e1 e2 of
      Just b  -> return (Just b, dts)
      Nothing ->
        case dts of
          DTS_Yices meta yices_state -> do
              (res, yices_state') <- Yices.checkDisjointExpr yices_state e1 e2
              return (res, DTS_Yices meta yices_state')
          DTS_STP meta stp_state -> do
              (res, stp_state') <- STP.checkDisjointExpr stp_state e1 e2
              return (res, DTS_STP meta stp_state')

checkDisjointExprWithCtx ::
    DisjointTestState -> AExpr -> AExpr -> AExpr -> AExpr ->
    IO (Maybe Bool, DisjointTestState)
checkDisjointExprWithCtx dts ctx1 ctx2 e1 e2
  | isTrue e1 && isTrue e2 = checkDisjointExpr dts ctx1 ctx2
  | otherwise = do
      (res, dts') <- checkDisjointExpr dts e1 e2
      case res of
        Just True -> return (res, dts')
        _ -> do -- try again but with the context included
                let e1' = aAnd ctx1 e1
                    e2' = aAnd ctx2 e2
                checkDisjointExpr dts' e1' e2'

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
      checkOneRuleSat (unsatSet, unknownSet, st) i =
          let rf = lookupFact i
          in  if rfTrivUnsat rf
              then return (IS.insert i unsatSet, unknownSet, st)
              else if rfAllPinned rf || IS.null (rfSupport rf)
                   then return (unsatSet, unknownSet, st)
                   else do
                     let r = ruleVec IM.! i
                     (res, st') <- checkDisjointRulePair st (r, r)
                     case res of
                       Just True  -> return (IS.insert i unsatSet, unknownSet, st')
                       Just False -> return (unsatSet, unknownSet, st')
                       Nothing    -> return (unsatSet, IS.insert i unknownSet, st')

  (unsatRules, unknownRules, dt_state1) <-
      foldM checkOneRuleSat (IS.empty, IS.empty, dt_state) [0 .. numRules - 1]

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
      syntacticDisjointRules rf1 rf2 =
          not (S.disjoint (rfPosDefs rf1) (rfNegDefs rf2))
          || not (S.disjoint (rfNegDefs rf1) (rfPosDefs rf2))
          || hasConflictingMap (rfExprEqs rf1) (rfExprEqs rf2)

      checkCandPair (rset, st) (i, j) =
          let r1 = ruleVec IM.! i
              r2 = ruleVec IM.! j
          in  if S.member (r1, r2) rset
              then return (rset, st)
              else let rf1 = lookupFact i
                       rf2 = lookupFact j
                   in  if syntacticDisjointRules rf1 rf2
                       then return (S.insert (r1, r2) (S.insert (r2, r1) rset), st)
                       else do
                         (res, st') <- checkDisjointRulePair st (r1, r2)
                         let rset' = case res of
                                       Just True -> S.insert (r1, r2) (S.insert (r2, r1) rset)
                                       _         -> rset
                         return (rset', st')

      candPairs = [ (i, j) | (i, js) <- IM.toList candMap, j <- IS.toList js ]

  (rsetFinal, dt_state2) <- foldM checkCandPair (rset2, dt_state1) candPairs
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
emptyRuleFact = RuleFact IS.empty IM.empty IS.empty S.empty S.empty M.empty False True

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

-- Collect pinned 0-ary leaf/slice assignments, positive/negative def IDs, expression
-- equalities, syntactic UNSAT flag, and whether all conjuncts were pure 0-ary leaf/slice pins.
collectLeafFacts :: M.Map AId ADef -> M.Map AId VModInfo -> [AExpr] ->
                    (M.Map ASupport Integer, S.Set AId, S.Set AId, M.Map AExpr Integer, Bool, Bool, S.Set AId)
collectLeafFacts idToDef portMap es0 =
    foldl' go (M.empty, S.empty, S.empty, M.empty, False, True, S.empty) es0
  where
    insertPin k v m u =
        case M.lookup k m of
          Just v0 -> (m, u || v0 /= v)
          Nothing -> (M.insert k v m, u)

    go st@(_, _, _, _, True, _, _) _ = st
    go st e
      | isFalse e = let (pin, p, n, eqs, _, _, vis) = st in (pin, p, n, eqs, True, False, vis)
      | isTrue e  = st
    go (pin, p, n, eqs, u, ap, vis) (ASDef _ i) =
        let u' = u || S.member i n
            p' = S.insert i p
        in  if u' || S.member i vis
            then (pin, p', n, eqs, u', ap, vis)
            else case M.lookup i idToDef of
                   Just (ADef _ _ rhs _) -> go (pin, p', n, eqs, u', ap, S.insert i vis) rhs
                   Nothing               -> (pin, p', n, eqs, u', False, S.insert i vis)
    go st (APrim _ _ PrimBAnd es) = foldl' go st es
    go (pin, p, n, eqs, u, ap, vis) (APrim _ _ PrimBNot [inner])
      | isTrue inner  = (pin, p, n, eqs, True, False, vis)
      | isFalse inner = (pin, p, n, eqs, u, ap, vis)
      | APrim _ _ PrimBNot [inner2] <- inner = go (pin, p, n, eqs, u, ap, vis) inner2
      | otherwise =
          let (n', u1) = case inner of
                           ASDef _ i -> (S.insert i n, u || S.member i p)
                           _         -> (n, u)
          in  case inner of
                ASDef _ i | Just (ADef _ _ (APrim _ _ PrimBNot [inner2]) _) <- M.lookup i idToDef ->
                    go (pin, p, n', eqs, u1, ap, vis) inner2
                _ -> case exprToLeaf idToDef portMap 8 inner of
                       Just leaf ->
                           let (pin', u2) = insertPin leaf 0 pin u1
                           in  (pin', p, n', eqs, u2, ap, vis)
                       Nothing ->
                           let (eqs', u2) = insertPin inner 0 eqs u1
                           in  (pin, p, n', eqs', u2, False, vis)
    go (pin, p, n, eqs, u, ap, vis) (APrim _ _ PrimEQ [lhs, ASInt _ _ (IntLit _ _ v)]) =
        let (eqs', u1) = insertPin lhs v eqs u
        in  case exprToLeaf idToDef portMap 8 lhs of
              Just leaf ->
                  let (pin', u2) = insertPin leaf v pin u1
                  in  (pin', p, n, eqs', u2, ap, vis)
              Nothing -> (pin, p, n, eqs', u1, False, vis)
    go (pin, p, n, eqs, u, ap, vis) (APrim _ _ PrimEQ [ASInt _ _ (IntLit _ _ v), rhs]) =
        let (eqs', u1) = insertPin rhs v eqs u
        in  case exprToLeaf idToDef portMap 8 rhs of
              Just leaf ->
                  let (pin', u2) = insertPin leaf v pin u1
                  in  (pin', p, n, eqs', u2, ap, vis)
              Nothing -> (pin, p, n, eqs', u1, False, vis)
    go (pin, p, n, eqs, u, ap, vis) e =
        case exprToLeaf idToDef portMap 8 e of
          Just leaf ->
              let (pin', u1) = insertPin leaf 1 pin u
              in  (pin', p, n, eqs, u1, ap, vis)
          Nothing ->
              let (eqs', u1) = insertPin e 1 eqs u
              in  (pin, p, n, eqs', u1, False, vis)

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
            (pinRaw, posD, negD, eqs, unsat, allPinRaw, _) =
                collectLeafFacts idToDef portMap es0
            allPin = allPinRaw && noCrossSliceOverlap pinRaw
            (pinInt, internSt') =
                M.foldlWithKey'
                  (\(im, st) k v ->
                     let (lid, st') = internLeaf st k
                     in  (IM.insert lid v im, st'))
                  (IM.empty, internSt) pinRaw
            pinnedKeySet = IM.keysSet pinInt
            freeSup = IS.difference sup pinnedKeySet
            rf = RuleFact
                   { rfSupport     = sup
                   , rfPinned      = pinInt
                   , rfFreeSupport = freeSup
                   , rfPosDefs     = posD
                   , rfNegDefs     = negD
                   , rfExprEqs     = eqs
                   , rfTrivUnsat   = unsat
                   , rfAllPinned   = allPin
                   }
        in  (M.insert rid rf rfAcc, internSt')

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
