module SimBlocksToC ( simBlocksToC
                    , simCOptAndBlocksToC
                    , SBMap
                    , mkSchedName
                    ) where

import Data.Bits(shiftR, (.&.))
import Data.List(find, genericLength, sortBy, groupBy, foldl', intersperse)
import Data.List.Split(wordsBy)
import Data.Maybe(catMaybes, isJust, fromJust)
import Data.Function(on)
import Control.Monad.State.Strict(runState)
import System.Environment(lookupEnv)
import System.Time -- XXX: in old-time package
import Text.Read(readMaybe)
import qualified Data.ByteString.Builder as BB
import qualified Data.Map as M
import qualified Data.Set as S
import ParUtil(parMapIO, parMapNF)
import ABinUtil(InstModMap)
import SimCOpt(prepareSimCOpt, optSimCCBlock, optSimCCScheds)

import ErrorUtil(internalError)
import Flags
import Id(getIdString, getIdQual, getIdQualString, unQualId)
import SimCCBlock
import ASyntax
import ASyntaxUtil(exprForeignCalls,actionForeignCalls)
import ForeignFunctions
import FileNameUtil(mkCxxName, mkHName)
import FStringCompat(mkFString)
import CCSyntax
import Wires(ClockDomain)
import VModInfo(vName_to_id)
import PPrint(ppReadable) -- hiding (int, char)
import Util(mapFst, mapSnd)
import SimFileUtils(codeGenOptionDescr)
import TopUtils(TimeInfo(..))
import Version(versionname)
import BuildVersion(buildVersion)

-- import Debug.Trace

-- Order-preserving O(N log N) nub
ordNub :: Ord a => [a] -> [a]
ordNub = go S.empty
  where
    go _ [] = []
    go seen (x:xs)
      | S.member x seen = go seen xs
      | otherwise       = x : go (S.insert x seen) xs

-- Strip heavy AST fields from a SimCCBlock for metadata-only SBMap lookups
-- (allowing GC to reclaim each module's rules/methods/defs immediately after codegen).
stripBlockForMeta :: SimCCBlock -> SimCCBlock
stripBlockForMeta sb =
    sb { sb_publicDefs  = []
       , sb_privateDefs = []
       , sb_taskDefs    = []
       , sb_methodPorts = []
       , sb_rules       = []
       , sb_methods     = []
       }

-- Compute signal-to-clock-domain map for VCD generation (skipped when noVcd is True).
computeClkMap :: Bool -> SBMap -> [SimCCSched] -> [SimCCClockGroup] ->
                 M.Map SBId (M.Map (Bool, AId) ClockDomain)
computeClkMap True _ _ _ = M.empty
computeClkMap False sb_map scheds clk_groups =
    let sub_id_set = S.fromList [ i | sb <- M.elems sb_map, (i, _, _) <- sb_state sb ]
        top_mod_id = find (\k -> not (isPrimBlock k) && not (S.member k sub_id_set)) (M.keys sb_map)
        clk_dom_maps =
            [ (aclock_osc (grp_canonical g),
               M.fromListWith (\_ old -> old) [ (getIdQual i2, d) | (i2, d) <- grp_instances g ])
            | g <- clk_groups
            ]
        lookupDom (c, i) =
            let q1  = getIdQualString i
                q1' = mkFString $ if q1 == "top" then "" else drop 4 q1
            in do (_, domMap) <- find (\(osc, _) -> osc == c) clk_dom_maps
                  M.lookup q1' domMap
        state_child_map =
            M.map (\sb -> M.fromList [ (getIdString x, i') | (i', x, _) <- sb_state sb ]) sb_map
        parDefsWritten stmts =
            let n = length stmts
            in if n < 1024
               then concatMap defs_written stmts
               else let chunkSz = max 256 ((n + 15) `div` 16)
                        splitC [] = []
                        splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                    in concat (parMapNF (concatMap defs_written) (splitC stmts))
        maps = [ M.singleton sbid [(fromJust d, ordNub (mapSnd unQualId ids_in_instance))]
               | (SimCCSched clk _ fn _) <- scheds
               , let ids_written = parDefsWritten (sf_body fn)
               , let sorted_ids = sortBy (compare `on` (getIdQual . snd)) ids_written
               , ids_in_instance <- groupBy ((==) `on` (getIdQual . snd)) sorted_ids
               , let inst_name = getIdQualString $ snd (head ids_in_instance)
               , let sbid = lookupInstance state_child_map top_mod_id inst_name
               , let i = snd (head ids_in_instance)
               , let d = lookupDom (clk, i)
               , isJust d
               ]
        clk_list = [ (fromJust m, M.fromList (map (\i -> (i, d)) ids))
                   | (m, xs) <- M.toList $ M.unionsWith (++) maps
                   , isJust m
                   , (d, ids) <- xs
                   ]
    in M.fromListWith M.union clk_list

-- Create many .cxx and .h files from the entire list of SimCCBlocks
-- and SimCCScheds.  The blocks are grouped by module, the schedules
-- cut across all modules.
simBlocksToC :: Bool -> Flags -> TimeInfo -> SBId ->
                (Maybe String) -> (Maybe String) ->
                SBMap -> ForeignFuncMap ->
                [String] -> [SimCCBlock] -> [SimCCSched] ->
                [SimCCClockGroup] -> SimCCGateInfo ->
                (String -> BB.Builder -> IO String) -> IO [String]
simBlocksToC noVcd flags time top_block def_clk def_rst
             sb_map ff_map reused mod_blocks scheds
             clk_groups gate_info writeFileC = do
    let sb_meta_map = M.map stripBlockForMeta sb_map
        reused_set = S.fromList reused
        clk_map = computeClkMap noVcd sb_meta_map scheds clk_groups
        wdef_mod_map =
            M.fromList
            [ (sb_id sb, S.fromList wide_defs) |
                  sb <- mod_blocks,
                  let defs = sb_publicDefs sb ++ sb_privateDefs sb,
                  let ports = [ (t,vName_to_id vn) | (t,_,vn) <- sb_methodPorts sb ],
                  let wide_defs = map snd $ filter isWideDef (defs ++ ports) ]
        wdef_inst_map =
            M.fromList
            [ (inst, wide_defs) |
                  (inst, mod) <- mkInstanceMap sb_meta_map top_block,
                  let wide_defs = M.findWithDefault S.empty mod wdef_mod_map,
                  not (S.null wide_defs) ]
        (clk_prop_map, covered_clk_insts) =
            computeHierarchicalSetClk sb_meta_map top_block clk_groups

    let cvtModBlock = convertModuleBlock noVcd flags sb_meta_map ff_map clk_map wdef_mod_map clk_prop_map reused_set top_block writeFileC
        cvtSched = convertSchedules noVcd flags time top_block def_clk def_rst sb_meta_map ff_map
                                    wdef_inst_map covered_clk_insts scheds clk_groups gate_info writeFileC
        sbWeight sb = length (get_rule_fns sb) + length (get_method_fns sb) +
                      length (sb_publicDefs sb) + length (sb_privateDefs sb) +
                      length (sb_state sb)
        -- Schedule model_<top>.cxx and the largest modules FIRST to eliminate parallel tail stragglers,
        -- then restore the exact original deterministic return order.
        indexedBlocks = zip [(0 :: Int)..] mod_blocks
        sortedBlocks = sortBy (flip compare `on` (sbWeight . snd)) indexedBlocks
        tasks = ((-1 :: Int), cvtSched)
              : [ (idx, cvtModBlock sb) | (idx, sb) <- sortedBlocks ]
    results <- parMapIO (\(idx, act) -> do ns <- act; return (idx, ns)) tasks
    let ordered = sortBy (compare `on` fst) results
    case ordered of
      ((-1, schedule_names) : mod_results) ->
          return $ concatMap snd mod_results ++ schedule_names
      _ -> return []

-- Fused streaming pipeline: runs SimCOpt (moveDefsOntoStack + removeUnusedLocals)
-- and SimBlocksToC (C++ emission + file write) per module in a single parallel pass
-- so each module's SimCCBlock AST is immediately eligible for GC after writing its .h/.cxx.
simCOptAndBlocksToC :: Bool -> Flags -> TimeInfo -> SBId ->
                       (Maybe String) -> (Maybe String) ->
                       InstModMap -> ForeignFuncMap ->
                       [String] -> [SimCCBlock] -> [SimCCSched] ->
                       [SimCCClockGroup] -> SimCCGateInfo ->
                       (String -> BB.Builder -> IO String) -> IO [String]
simCOptAndBlocksToC noVcd flags time top_block def_clk def_rst
                    instmodmap ff_map reused mod_blocks scheds
                    clk_groups gate_info writeFileC = do
    let sb_meta_map = M.fromList $
            [ (sb_id sb, stripBlockForMeta sb) | sb <- mod_blocks ] ++
            [ (sb_id sb, sb) | sb <- primBlocks ]
        reused_set = S.fromList reused
        -- Wide defs (> 64 bits) are never moved onto the stack by SimCOpt, and any
        -- deleted unused wide defs are by definition never referenced.
        wdef_mod_map =
            M.fromList
            [ (sb_id sb, S.fromList wide_defs)
            | sb <- mod_blocks
            , let defs = sb_publicDefs sb ++ sb_privateDefs sb
            , let ports = [ (t, vName_to_id vn) | (t, _, vn) <- sb_methodPorts sb ]
            , let wide_defs = map snd $ filter isWideDef (defs ++ ports)
            , not (null wide_defs)
            ]
        wdef_inst_map =
            M.fromList
            [ (inst, wide_defs)
            | (inst, mod) <- mkInstanceMap sb_meta_map top_block
            , let wide_defs = M.findWithDefault S.empty mod wdef_mod_map
            , not (S.null wide_defs)
            ]
        (clk_prop_map, covered_clk_insts) =
            computeHierarchicalSetClk sb_meta_map top_block clk_groups
        optEnv = prepareSimCOpt noVcd flags instmodmap mod_blocks scheds
        clk_map = computeClkMap noVcd sb_meta_map scheds clk_groups

        sbWeight sb = length (get_rule_fns sb) + length (get_method_fns sb) +
                      length (sb_publicDefs sb) + length (sb_privateDefs sb) +
                      length (sb_state sb)
        indexedBlocks = zip [(0 :: Int)..] mod_blocks
        sortedBlocks = sortBy (flip compare `on` (sbWeight . snd)) indexedBlocks

        -- Optimize blocks in parallel first (dropping raw SimCCBlocks immediately),
        -- then overlap convertSchedules (model_<top>.cxx + 32 parts) with ALL
        -- convertModuleBlock tasks in a single largest-first parMapIO!
        optResults = parMapNF (\(idx, sb) -> let (sb_opt, sm) = optSimCCBlock optEnv sb in (idx, sb_opt, sm))
                              sortedBlocks
        all_smoves = concatMap (\(_, _, sm) -> sm) optResults
        scheds_opt = optSimCCScheds optEnv all_smoves scheds
        cvtSched = convertSchedules noVcd flags time top_block def_clk def_rst
                                    sb_meta_map ff_map wdef_inst_map covered_clk_insts
                                    scheds_opt clk_groups gate_info writeFileC
        cvtMod sb_opt = convertModuleBlock noVcd flags sb_meta_map ff_map clk_map
                                           wdef_mod_map clk_prop_map reused_set top_block writeFileC sb_opt
        tasks = ((-1 :: Int), cvtSched)
              : [ (idx, cvtMod sb_opt) | (idx, sb_opt, _) <- optResults ]
    results <- parMapIO (\(idx, act) -> do ns <- act; return (idx, ns)) tasks
    let ordered = sortBy (compare `on` fst) results
    case ordered of
      ((-1, schedule_names) : mod_results) ->
          return $ concatMap snd mod_results ++ schedule_names
      _ -> return []

lookupInstance :: M.Map SBId (M.Map String SBId) -> Maybe SBId -> String -> Maybe SBId
lookupInstance _ Nothing _ = Nothing
lookupInstance child_map (Just top_id) s =
  let path = wordsBy (=='.') s
  in case path of
       ("top":rest) -> helper rest top_id
       otherwise    -> Nothing
  where helper []     i = Just i
        helper (p:ps) i =
          case M.lookup i child_map of
            Just cmap -> case M.lookup p cmap of
                           Just i' -> helper ps i'
                           Nothing -> Nothing
            Nothing   -> Nothing

-- Given a top block Id, it makes a list of pairs of (inst,mod)
-- qualified with "top" for non-primitive modules (primitives never have wide defs).
mkInstanceMap :: SBMap -> SBId -> [(String, SBId)]
mkInstanceMap sb_map i =
  let addInstQual p "" = p
      addInstQual p s  = p ++ "." ++ s
      mkMap :: SBId -> [(String, SBId)]
      mkMap sbid
        | isPrimBlock sbid = []
        | otherwise =
            case (M.lookup sbid sb_map) of
                Nothing -> []
                Just sb ->
                    let mkSubs (mod_id, inst, _)
                          | isPrimBlock mod_id = []
                          | otherwise = mapFst (addInstQual (getIdString inst)) (mkMap mod_id)
                    in  [("", sbid)] ++ concatMap mkSubs (sb_state sb)
  in  mapFst (addInstQual "top") (mkMap i)

-- Compute sound hierarchical set_clk_<dom> propagation across the module tree.
-- For each non-primitive module M and clock domain d in sb_domains M, if EVERY
-- instance p of M has (p, d) in clk_groups and has the exact same direct child
-- (child_inst, child_dom) in the same canonical clock group as (p, d), then
-- MOD_M::set_clk_<d>(s) propagates directly to those children, and create_model()
-- omits all covered descendant calls. 100% sound for multi-clock / CDC designs.
computeHierarchicalSetClk :: SBMap -> SBId -> [SimCCClockGroup]
                          -> ( M.Map SBId (M.Map ClockDomain [(AId, ClockDomain)])
                             , S.Set (String, ClockDomain) )
computeHierarchicalSetClk sb_map top_id clk_groups =
  let -- Map non-primitive instance path ("" for top, "a.b" for top.a.b) -> SBId
      collectInsts prefix sbid
        | isPrimBlock sbid = []
        | otherwise =
            case M.lookup sbid sb_map of
              Nothing -> []
              Just sb ->
                let subs = [ (if null prefix then s else prefix ++ "." ++ s, csbid)
                           | (csbid, cid, _) <- sb_state sb
                           , not (isPrimBlock csbid)
                           , let s = getIdString cid ]
                in (prefix, sbid) : concatMap (uncurry collectInsts) subs
      allInstPairs = collectInsts "" top_id
      modInstsMap = M.fromListWith (++) [ (sbid, [path]) | (path, sbid) <- allInstPairs ]

      -- Split "a.b.c" -> ("a.b", "c"), "c" -> ("", "c")
      splitParentChild p =
        case break (== '.') (reverse p) of
          (revC, [])        -> ("", reverse revC)
          (revC, _ : revP)  -> (reverse revP, reverse revC)

      -- Index clk_groups: (instPath, dom) -> gid, and (parentPath, gid) -> Set (childName, childDom)
      addGroup (idMap, pcMap) (gid, SimCCClockGroup _ instDoms) =
        foldl' (\(im, pm) (aid, dom) ->
                  let p = getIdQualString aid
                      im' = M.insert (p, dom) gid im
                      pm' = if null p
                            then pm
                            else let (pp, cn) = splitParentChild p
                                 in M.insertWith S.union (pp, gid) (S.singleton (cn, dom)) pm
                  in (im', pm'))
               (idMap, pcMap)
               instDoms
      (instDomToGid, parentGidToChildren) =
        foldl' addGroup (M.empty, M.empty) (zip [(0 :: Int)..] clk_groups)

      -- For each non-primitive module M, compute ClockDomain -> [(childAId, childDom)]
      propForMod sb =
        let m = sb_id sb
            insts = M.findWithDefault [] m modInstsMap
            childNameToAId = M.fromList [ (getIdString cid, cid) | (_, cid, _) <- sb_state sb ]
            -- Assign each (childName, childDom) to at most one parent dom (avoid duplicate calls)
            step (claimed, acc) dom =
              case insts of
                [] -> (claimed, acc)
                _  ->
                  let mgids = map (\p -> M.lookup (p, dom) instDomToGid) insts
                  in if all isJust mgids
                     then let childSets = [ M.findWithDefault S.empty (p, fromJust mg) parentGidToChildren
                                          | (p, mg) <- zip insts mgids ]
                              common = case childSets of
                                         []     -> S.empty
                                         (s:ss) -> foldl' S.intersection s ss
                              fresh = S.difference common claimed
                              validPairs = [ (cid, cdom)
                                           | (cn, cdom) <- S.toList fresh
                                           , Just cid <- [M.lookup cn childNameToAId] ]
                          in if null validPairs
                             then (claimed, acc)
                             else (S.union claimed fresh, M.insert dom validPairs acc)
                     else (claimed, acc)
        in snd (foldl' step (S.empty, M.empty) (sb_domains sb))

      clkPropMap = M.fromList
        [ (sb_id sb, pm)
        | sb <- M.elems sb_map
        , not (isPrimBlock (sb_id sb))
        , let pm = propForMod sb
        , not (M.null pm) ]

      -- All (childPath, childDom) covered by a parent instance's propagated set_clk_<parentDom>
      coveredSet = S.fromList
        [ (childPath, cdom)
        | (parentPath, parentSBId) <- allInstPairs
        , Just domMap <- [M.lookup parentSBId clkPropMap]
        , (pdom, children) <- M.toList domMap
        , M.member (parentPath, pdom) instDomToGid
        , (cid, cdom) <- children
        , let cn = getIdString cid
        , let childPath = if null parentPath then cn else parentPath ++ "." ++ cn
        ]
  in (clkPropMap, coveredSet)

-- Test if a SimCCBlock or SimCCFn calls a foreign function
fnCallsForeignFn :: SimCCFn -> Bool
fnCallsForeignFn fn = (any makesForeignCall (sf_body fn))
  where makesForeignCall (SFSDef _ _ Nothing)      = False
        makesForeignCall (SFSDef _ _ (Just expr))  =
          not (null (exprForeignCalls expr))
        makesForeignCall (SFSAssign _ _ expr)    =
          not (null (exprForeignCalls expr))
        makesForeignCall (SFSAction act)         =
          not (null (actionForeignCalls act))
        makesForeignCall (SFSAssignAction _ _ act _) =
          not (null (actionForeignCalls act))
        makesForeignCall (SFSRuleExec _)         = False
        makesForeignCall (SFSCond expr ts fs)    =
          (not (null (exprForeignCalls expr))) ||
          (any makesForeignCall (ts ++ fs))
        makesForeignCall (SFSMethodCall _ _ args)  =
          not (null (concatMap exprForeignCalls args))
        makesForeignCall (SFSFunctionCall _ _ args) =
          not (null (concatMap exprForeignCalls args))
        makesForeignCall (SFSResets stmts)       =
          (any makesForeignCall stmts)
        makesForeignCall (SFSReturn Nothing)     = False
        makesForeignCall (SFSReturn (Just expr)) =
          not (null (exprForeignCalls expr))
        makesForeignCall (SFSOutputReset _ expr) =
          not (null (exprForeignCalls expr))
        makesForeignCall (SFSParBatch stmts)     =
          any makesForeignCall stmts

blockCallsForeignFn :: SimCCBlock -> Bool
blockCallsForeignFn block =
    (any fnCallsForeignFn (get_rule_fns block))   ||
    (any fnCallsForeignFn (get_method_fns block)) ||
    (any fnCallsForeignFn (sb_resets block))

modName :: SimCCBlock -> String
modName sb = fst (sb_naming_fn sb [])

schedCallsForeignFn :: SimCCSched -> Bool
schedCallsForeignFn sched = fnCallsForeignFn (sched_fn sched)

-- Greedy LPT bin-packing of weighted items into K balanced buckets.
packBuckets :: Int -> [(Int, a)] -> [[a]]
packBuckets k items
  | k <= 1 || null items = [map snd items]
  | otherwise =
      let sorted = sortBy (flip compare `on` fst) items
          initBuckets = replicate (min k (length items)) (0 :: Int, [])
          insertOne (w, x) bs =
            let pickMin (bestI, bestW) (i, (bw, _)) =
                  if bw < bestW then (i, bw) else (bestI, bestW)
                indexed = zip [(0 :: Int)..] bs
                (minIdx, _) = case indexed of
                                ((i0, (w0, _)) : rest) -> foldl' pickMin (i0, w0) rest
                                [] -> (0, 0)
                upd i (bw, xs)
                  | i == minIdx = (bw + w, x : xs)
                  | otherwise   = (bw, xs)
            in zipWith upd [0..] bs
          packed = foldl' (flip insertOne) initBuckets sorted
      in [ reverse xs | (_, xs) <- packed, not (null xs) ]

-- Convert the block for a module into .cxx and .h files
-- (automatically splitting large modules into balanced <mod>_part_<i>.cxx
-- translation units for parallel C++ compilation and parallel codegen).
convertModuleBlock :: Bool -> Flags -> SBMap -> ForeignFuncMap ->
                       M.Map SBId (M.Map (Bool,AId) ClockDomain) ->
                       M.Map SBId (S.Set AId) ->
                       M.Map SBId (M.Map ClockDomain [(AId, ClockDomain)]) ->
                       S.Set String -> SBId ->
                       (String -> BB.Builder -> IO String)-> SimCCBlock ->
                       IO [String]
convertModuleBlock noVcd flags sb_map ff_map clk_map wdef_mod_map clk_prop_map reused_set top_blk writeFileC sb = do
    let name = sb_name sb
    if (S.member name reused_set)
      then return [] -- don't generate any files for reused blocks
      else do
        mSplitEnv <- lookupEnv "BSC_SPLIT_MOD_PARTS"
        let dom_map = M.findWithDefault M.empty (sb_id sb) clk_map
            wide_defs = M.findWithDefault S.empty (sb_id sb) wdef_mod_map
            clk_prop_dom_map = M.findWithDefault M.empty (sb_id sb) clk_prop_map
            wdef_inst_map = if S.null wide_defs then M.empty else M.singleton "" wide_defs
            is_top = (sb_id sb) == top_blk
            include_ids = ordNub (map (\(id,_,_)->id) (sb_state sb))
            class_decl = simCCBlockToClassDeclaration noVcd sb_map sb
            (coreConv, splitItems) =
                simCCBlockToClassDefinitionSplit noVcd sb_map wdef_mod_map clk_prop_dom_map dom_map sb
            totalWeight = sum (map fst splitItems)
            numParts =
              case mSplitEnv >>= readMaybe of
                Just n | n <= 1 -> 1
                Just n | totalWeight >= 200 -> min n (length splitItems)
                Nothing | totalWeight >= 8000 -> min 16 (max 4 (totalWeight `div` 8000))
                _ -> 1
        if numParts <= 1
          then do
            let uses_foreign_fn = blockCallsForeignFn sb
                (method_defs, state) =
                    runState (simCCBlockToClassDefinition noVcd sb_map wdef_mod_map clk_prop_dom_map dom_map sb)
                             (initialState ff_map wdef_inst_map (unSpecTo flags))
                lit_defs = mkLiteralDecls (literals state)
                str_defs = mkStringDecls (M.toList (str_map state))
                class_defs = lit_defs ++ str_defs ++ method_defs
            mkCxxAndH flags sb_map name uses_foreign_fn is_top
                      ( include_ids
                      , [class_decl]
                      , class_defs
                      )
                      writeFileC
          else do
            let (core_defs, coreState) =
                    runState coreConv (initialState ff_map wdef_inst_map (unSpecTo flags))
                core_lits = mkLiteralDecls (literals coreState)
                core_strs = mkStringDecls (M.toList (str_map coreState))
                core_all  = core_lits ++ core_strs ++ core_defs
                buckets   = packBuckets numParts splitItems
                h_file_name = mkHName Nothing "" name
                emitPart (partIdx, items) = do
                  let fnItems   = [ fn | Left fn <- items ]
                      fragItems = [ fg | Right fg <- items ]
                      pForeign  = any fnCallsForeignFn fnItems
                      (fnDefs, pState) =
                        runState (simCCBlockConvertPartFns sb_map wdef_mod_map sb fnItems)
                                 (initialState ff_map wdef_inst_map (unSpecTo flags))
                      pLits = mkLiteralDecls (literals pState)
                      pStrs = mkStringDecls (M.toList (str_map pState))
                      pIncs = [ cpp_include "bluesim_primitives.h"
                              , cpp_include h_file_name ]
                              ++ (if pForeign then [cpp_include "imported_BDPI_functions.h"] else [])
                              ++ [ blankLines 1 ]
                      pFrags = pIncs ++ pLits ++ pStrs ++ fnDefs ++ intersperse (blankLines 1) fragItems
                      pName  = mkCxxName Nothing "" (name ++ "_part_" ++ show partIdx)
                  writeFileC pName (renderCCFragment $ program pFrags)
            let allWriteTasks =
                    Left (mkCxxAndH flags sb_map name False is_top
                                    ( include_ids
                                    , [class_decl]
                                    , core_all
                                    )
                                    writeFileC)
                    : [ Right (emitPart p) | p <- zip [(0 :: Int)..] buckets ]
            writeResults <- parMapIO (\t -> case t of
                                              Left act  -> act
                                              Right act -> fmap (:[]) act)
                                     allWriteTasks
            return (concat writeResults)

-- Convert the schedule and reset functions into .cxx and .h files
convertSchedules :: Bool -> Flags -> TimeInfo -> SBId ->
                    (Maybe String) -> (Maybe String) ->
                    SBMap -> ForeignFuncMap -> M.Map String (S.Set AId) ->
                    S.Set (String, ClockDomain) ->
                    [SimCCSched] -> [SimCCClockGroup] -> SimCCGateInfo ->
                    (String -> BB.Builder -> IO String) -> IO [String]
convertSchedules noVcd flags creation_time top_id def_clk def_rst sb_map ff_map
                 wdef_map covered_clk_insts scheds clk_groups gate_info writeFileC = do
    mSplitEnv <- lookupEnv "BSC_SPLIT_MODEL_PARTS"
    let (explicitParts, splitThreshold) =
          case mSplitEnv >>= readMaybe of
            Just n  -> (Just n, if n > 1 then 200 else maxBound)
            Nothing -> (Nothing, 4000)
        chooseParts fn =
          let nStmts = length (sf_body fn)
          in case explicitParts of
               Just n | n <= 1 -> 1
               Just n | nStmts >= splitThreshold -> n
               Nothing | nStmts >= splitThreshold -> min 32 (max 8 (nStmts `div` 4000))
               _ -> 1
    let ids      = []
        top_blk  = lookupSB sb_map top_id
        top_inst = (modName top_blk) ++ "_instance"

        model_includes = [ cpp_include "bs_model.h"
                         , cpp_include $ (modName top_blk) ++ ".h" ]

        -- declaration of the model class, named for the top module
        model_name = pfxModel ++ (modName top_blk)
        inst = mkVar ((modName top_blk) ++ "_instance")
        inst_decl = [ comment "Top-level module instance" $
                      private $
                      [ decl $ ptr . (moduleType top_blk []) $ inst ] ]
        sim_hdl_decl = [ comment "Handle to the simulation kernel" $
                         private $
                         [ decl $ userType "tSimStateHdl" $ mkVar "sim_hdl" ] ]
        ctor_decl = [ comment "Constructor" $
                      public $
                      [ decl $ ctor (mkVar model_name) [] ] ]
        kernel_fns_decl =
            [ comment "Functions required by the kernel" $
              public $
              [ decl $ function void (mkVar "create_model")
                           [ (userType "tSimStateHdl") (mkVar "simHdl")
                           , bool (mkVar "master") ]
              , decl $ function void (mkVar "destroy_model") []
              , decl $ function void (mkVar "reset_model")
                           [ bool (mkVar "asserted") ]
              , decl $ function void (mkVar "get_version")
                           [ (ptr . ptr . constant . char) (mkVar "name")
                           , (ptr . ptr . constant . char) (mkVar "build") ]
              , decl $ function (userType "time_t") (mkVar "get_creation_time") []
              , decl $ function (ptr . void) (mkVar "get_instance") []
              , decl $ function void (mkVar "dump_state") []
              , decl $ function void (mkVar "dump_VCD_defs") []
              , decl $ function void (mkVar "dump_VCD")
                           [ (userType "tVCDDumpType") (mkVar "dt") ]
              ]
            ]
        class_decl =
            [ comment ("Class declaration for a model of " ++
                       modName top_blk) $
              c_class model_name (Just "Model") $
                      concat [ inst_decl
                             , sim_hdl_decl
                             , ctor_decl
                             , kernel_fns_decl
                             ]
            ]

        -- abstract the model constructor
        new_fn_proto =
            function (ptr . void) (mkVar ("new_" ++ model_name)) []
        new_fn_decl =
            [ comment "Function for creating a new model" $
              externC [decl $ new_fn_proto]
            ]

        new_fn_def =
            [ comment "Function for creating a new model" $
              define new_fn_proto
                (block
                 [ decl $ (ptr . userType model_name) $
                            (mkVar "model") `assign`
                                (new (classType model_name) (Just []))
                 , ret $ Just (cCast (ptrType voidType) (var "model")) ]
                 )
            ]

        -- model constructor
        mkScopedVar s = mkVar (model_name ++ "::" ++ s)
        ctor_def = [ comment "Constructor" $
                     define (ctor (mkScopedVar model_name) [])
                            (block $ [ inst `assign` mkNULL ])
                   ]

        -- definitions of the schedule functions (splitting huge schedules across
        -- model_<top>_part_<i>.cxx translation units for parallel C++ compilation)
        allSchedFns = concat [ sched_fn s : maybe [] (:[]) (sched_after_fn s) | s <- scheds ]
        splitDecisions = [ (fn, chooseParts fn) | fn <- allSchedFns ]
        anySplit = any ((> 1) . snd) splitDecisions
        (splitStructs, splitWrappers, splitPartsRaw) =
            foldl' (\(ss, ws, ps) (fn, k) ->
                      if k > 1
                      then let (st, wr, parts) = simCCScheduleSplit top_blk k fn
                           in (ss ++ [st], ws ++ [wr], ps ++ parts)
                      else (ss, ws, ps))
                   ([], [], [])
                   splitDecisions
        unsplitScheds = [ s | s <- scheds
                        , chooseParts (sched_fn s) <= 1
                        , maybe True (\f -> chooseParts f <= 1) (sched_after_fn s) ]
        -- If a SimCCSched has one fn split and the other unsplit, convert the unsplit fn normally
        unsplitExtraFns = [ fn | s <- scheds
                          , not (chooseParts (sched_fn s) <= 1 &&
                                 maybe True (\f -> chooseParts f <= 1) (sched_after_fn s))
                          , fn <- sched_fn s : maybe [] (:[]) (sched_after_fn s)
                          , chooseParts fn <= 1 ]
        unsplitDummyScheds = [ SimCCSched (sched_clock (head scheds)) True fn Nothing
                             | fn <- unsplitExtraFns ]
        (sch_fn_lists, state) =
            runState (mapM (simCCScheduleToFunctionDefinition top_blk) (unsplitScheds ++ unsplitDummyScheds))
                     (initialState ff_map wdef_map (unSpecTo flags))
        sched_fns = [comment "Schedule functions" (blankLines 1)] ++
                    concat sch_fn_lists ++
                    splitWrappers

        -- wide literals used in the methods
        meth_lits = mkLiteralDecls (literals state)

        str_lits = mkStringDecls (M.toList (str_map state))

        -- include files needed for kernel callbacks, etc.
        uses_foreign = any schedCallsForeignFn scheds
        kernel_includes =
                  [ cpp_system_include "cstdlib"
                  , cpp_system_include "time.h"
                  , cpp_include "bluesim_kernel_api.h"
                  , cpp_include "bs_vcd.h"
                  , cpp_include "bs_reset.h"
                  , blankLines 1 ]

        -- calls for declaring clocks
        declare_clk_name grp =
          let name = mkClkName (aclock_osc (grp_canonical grp))
          in  stmt $ (var "bk_get_or_define_clock") `cCall` [ var "sim_hdl", mkStr name ]

        -- calls for setting up clock waveforms
        set_waveform clk_name init_val has_init first_edge hi lo =
          let val_enum = if (init_val /= (0 :: Integer))
                         then var "CLK_HIGH"
                         else var "CLK_LOW"
          in stmt $ (var "bk_alter_clock") `cCall`
                      [ var "sim_hdl"
                      , (var "bk_get_clock_by_name") `cCall` [ var "sim_hdl", mkStr clk_name ]
                      , val_enum
                      , mkBool has_init
                      , mkUInt64 first_edge
                      , mkUInt64 lo
                      , mkUInt64 hi
                      ]

        -- calls for setting up initial reset
        setup_reset = stmt $ (var "bk_use_default_reset") `cCall` [ var "sim_hdl" ]

        -- calls for setting clock names (omitting descendants already covered by hierarchical set_clk)
        set_clk_name grp =
          let name = mkClkName (aclock_osc (grp_canonical grp))
              uncovered = [ p | p@(aid, dom) <- grp_instances grp
                              , not (S.member (getIdQualString aid, dom) covered_clk_insts) ]
          in map (helper name) uncovered
          where helper nm (aid,dom) =
                  let fn   = mkSetClkFnName dom
                      -- given an Id which has an empty base and possibly an
                      -- instance for the qualifier, make the instance name
                      s = concatMap (++".") (fst (adjustInstQuals aid))
                      meth = if (null s) then fn else s ++ fn
                  in stmt $ (var top_inst) `cArrow` meth `cCall` [ mkStr nm ]

        -- calls for registering clock schedules
        -- Note: the argument list must match the
        -- declaration in sim/bluesim_kernel_api.h and
        -- implementation in sim/kernel.cxx
        register_clk sched =
          let clk        = sched_clock sched
              clk_name   = mkClkName clk
              is_posedge = sched_posedge sched
              dir_enum   = if is_posedge
                           then var "POSEDGE"
                           else var "NEGEDGE"
              after_edge_sched =
                  case (sched_after_fn sched) of
                    Nothing -> mkNULL
                    (Just f) -> var (mkSchedName (clk, is_posedge, True))
          in stmt $ (var "bk_set_clock_event_fn") `cCall`
                      [ var "sim_hdl"
                      , (var "bk_get_clock_by_name") `cCall` [ var "sim_hdl", mkStr clk_name ]
                      , (var (mkSchedName (clk, is_posedge, False)))
                      , after_edge_sched
                      , (classType "tEdgeDirection") `cCast` dir_enum
                      ]

        -- calls for setting clock gate pointers
        set_gate_ptr (inst, ginfo) =
            map (uncurry (mkGateAssign top_inst inst)) ginfo

        gate_lits =
            let any_true = any (any ((== (Left True)) . snd) . snd) gate_info
                any_false = any (any ((== (Left False)) . snd) . snd) gate_info
            in
                if (any_true || any_false)
                then [ comment "Constant gate declarations" (blankLines 0)]
                     ++ (if any_true then [mkGateConst True] else [])
                     ++ (if any_false then [mkGateConst False] else [])
                else []

        -- functions for creating, destroying and resetting the model
        create_model_decl  = function void (mkScopedVar "create_model")
                                 [ (userType "tSimStateHdl") (mkVar "simHdl")
                                 , bool (mkVar "master") ]
        destroy_model_decl = function void (mkScopedVar "destroy_model") []
        reset_model_decl   = function void (mkScopedVar "reset_model")
                                 [ bool $ mkVar "asserted" ]
        get_instance_decl  = function (ptr . void) (mkScopedVar "get_instance") []

        newInst sb   = let inst = mkVar ((modName sb) ++ "_instance")
                           new_expr = new (classType (pfxMod ++ (modName sb)))
                                          (Just [var "sim_hdl", mkStr "top", mkNULL])
                       in inst `assign` new_expr
        deleteInst sb = let nm = (modName sb) ++ "_instance"
                        in [ stmt $ delete (var nm)
                           , (mkVar nm) `assign` mkNULL
                           ]
        resetInst sb = let nm = (modName sb) ++ "_instance"
                           arg = cTernary (var "asserted") (mkBit 0) (mkBit 1)
                       in [ stmt $ ((var nm) `cArrow` meth) `cCall` [arg]
                          | rst <- sb_inputResets sb
                          , let meth = mkResetFnName rst
                          ]

        setup_clk_and_rst = (case def_clk of
                               (Just name) -> [ set_waveform name
                                                             0
                                                             False
                                                             0
                                                             5
                                                             5
                                              ]
                               Nothing     -> []) ++
                            (case def_rst of
                               (Just _) -> [ setup_reset ]
                               Nothing  -> [])
        create_model_def =
          define create_model_decl
                 (block $ -- record the sim state handle
                          [ (mkVar "sim_hdl") `assign` (var "simHdl") ] ++
                          -- clear reset counters
                          [ stmt $ (var "init_reset_request_counters") `cCall`
                                     [ var "sim_hdl" ] ] ++
                          -- allocate top module instance
                          [ newInst top_blk ] ++
                          -- declare clock names (which creates handles)
                          (map declare_clk_name clk_groups) ++
                          -- if master, setup default clock and reset
                          [ if_cond (var "master")
                                    (block setup_clk_and_rst)
                                    Nothing ] ++
                          -- register schedule callbacks
                          (map register_clk scheds) ++
                          -- tell mods what their clocks are
                          (concatMap set_clk_name clk_groups) ++
                          -- tell mods what their clock gates are
                          concatMap set_gate_ptr gate_info
                 )

        destroy_model_def =
          define destroy_model_decl
                 (block $ -- delete top module instance
                          (deleteInst top_blk)
                 )

        reset_model_def =
          define reset_model_decl
                 (block $ -- call reset functions for top module instance
                          (resetInst top_blk)
                 )

        get_instance_def =
          let inst_name = (modName top_blk) ++ "_instance"
          in define get_instance_decl
                    (block $ -- return pointer to model instance
                             [ret (Just (var inst_name))]
                    )

        model_methods = [comment "Model creation/destruction functions" (blankLines 1)] ++
                        [ create_model_def
                        , destroy_model_def
                        , reset_model_def
                        , get_instance_def
                        ]


        -- functions for getting the version information and creation time
        get_version = function void
                               (mkScopedVar "get_version")
                               [ ptr . ptr . constant . char $ (mkVar "name")
                               , ptr . ptr . constant . char $ (mkVar "build")
                               ]
        mk_version_str s = let vs = if showVersion flags then s else ""
                           in  if vs == "" then mkNULL else mkStr vs
        model_version_name  = mk_version_str versionname
        model_version_build = mk_version_str buildVersion
        gv_def =
          define get_version
                 (block [ stmt (cDeref (var "name"))  `assign` model_version_name
                        , stmt (cDeref (var "build")) `assign` model_version_build
                        ])

        get_creation_time = function (userType "time_t")
                                     (mkScopedVar "get_creation_time")
                                     []
        (TimeInfo _ clock_time@(TOD t _)) = if (timeStamps flags)
                                            then creation_time
                                            else TimeInfo 0 (TOD 0 0)
        time_str = calendarTimeToString (toUTCTime clock_time)
        gct_def = define get_creation_time
                         (comment time_str (ret (Just (mkUInt64 t))))
        version_methods = [ comment "Fill in version numbers" gv_def
                          , comment "Get the model creation time" gct_def
                          ]

        -- functions for dumping state values and rule firings
        state_dump    = function void (mkScopedVar "dump_state") []
        mkDumpCall sb fn_name args =
          let inst = var ((modName sb) ++ "_instance")
          in stmt $ ((inst `cArrow` fn_name) `cCall` args)
        state_dump_def = define state_dump
                                (block [mkDumpCall top_blk "dump_state" [mkUInt32 0]])
        dump_methods  = [ comment "State dumping function" state_dump_def ]

        -- function for dumping VCDs
        top_backing    = if noVcd then [] else [mkBacking top_blk]
        dump_type      = (userType "tVCDDumpType") (mkVar "dt")
        vcd_depth      = (var "vcd_depth") `cCall` [ var "sim_hdl" ]
        vcd_hdr_proto  = function void (mkScopedVar "dump_VCD_defs") []
        vcd_hdr_def    = if noVcd
                         then define vcd_hdr_proto (block [])
                         else define vcd_hdr_proto
                                     (block [ mkDumpCall top_blk "dump_VCD_defs"
                                                         [ vcd_depth ]])
        backing_fn sb  = (var ((sb_name sb) ++ "_backing")) `cCall` [ var "sim_hdl" ]
        vcd_proto      = function void (mkScopedVar "dump_VCD") [ dump_type ]
        vcd_def        = if noVcd
                         then define vcd_proto (block [])
                         else define vcd_proto
                                     (block [ mkDumpCall top_blk "dump_VCD"
                                                         [ var "dt"
                                                         , vcd_depth
                                                         , backing_fn top_blk
                                                         ]
                                            ])
        vcd_methods = [ comment "VCD dumping functions" (blankLines 0) ] ++
                      top_backing ++ [ vcd_hdr_def, vcd_def ]

        fname = "model_" ++ (modName top_blk)
        sched_h_name = mkHName Nothing "" (fname ++ "_sched")
        sched_includes = if anySplit then [cpp_include sched_h_name] else []
        stmtHasParBatch (SFSParBatch _)    = True
        stmtHasParBatch (SFSCond _ ts fs)  = any stmtHasParBatch ts || any stmtHasParBatch fs
        stmtHasParBatch (SFSResets ss)     = any stmtHasParBatch ss
        stmtHasParBatch _                  = False
        anyHasParBatch = any (any stmtHasParBatch . sf_body) allSchedFns
        parPoolFrags =
          if not anyHasParBatch
          then []
          else [ stmt (var (unlines
                   [ ""
                   , "#if __cplusplus >= 201103L"
                   , "#include <atomic>"
                   , "#include <cstdlib>"
                   , "#include <thread>"
                   , "#include <vector>"
                   , "static inline int __bsc_sim_pool_threads() {"
                   , "  static int nt = -1;"
                   , "  if (nt < 0) {"
                   , "    const char *env = std::getenv(\"BSC_SIM_THREADS\");"
                   , "    int v = (env && *env) ? std::atoi(env) : 1;"
                   , "    if (v < 1) v = 1;"
                   , "    if (v > 64) v = 64;"
                   , "    nt = v;"
                   , "  }"
                   , "  return nt;"
                   , "}"
                   , "struct __BscSimPool {"
                   , "  int nworkers;"
                   , "  std::vector<std::thread> workers;"
                   , "  std::atomic<unsigned long long> gen;"
                   , "  std::atomic<int> next_idx;"
                   , "  std::atomic<int> done_cnt;"
                   , "  std::atomic<bool> stop;"
                   , "  void (*cur_fn)(void *, int);"
                   , "  void *cur_ctx;"
                   , "  int count;"
                   , "  int chunk;"
                   , "  explicit __BscSimPool(int nt)"
                   , "    : nworkers(nt > 1 ? nt - 1 : 0), gen(0), next_idx(0), done_cnt(0),"
                   , "      stop(false), cur_fn(0), cur_ctx(0), count(0), chunk(1) {"
                   , "    workers.reserve(nworkers);"
                   , "    for (int w = 0; w < nworkers; ++w) {"
                   , "      workers.emplace_back([this]() { worker_loop(); });"
                   , "    }"
                   , "  }"
                   , "  ~__BscSimPool() {"
                   , "    stop.store(true, std::memory_order_release);"
                   , "    gen.fetch_add(1, std::memory_order_release);"
                   , "    for (size_t i = 0; i < workers.size(); ++i) {"
                   , "      if (workers[i].joinable()) workers[i].join();"
                   , "    }"
                   , "  }"
                   , "  void run_work() {"
                   , "    const int n = count;"
                   , "    const int ch = chunk;"
                   , "    void (*f)(void *, int) = cur_fn;"
                   , "    void *c = cur_ctx;"
                   , "    for (;;) {"
                   , "      int s = next_idx.fetch_add(ch, std::memory_order_relaxed);"
                   , "      if (s >= n) break;"
                   , "      int e = s + ch;"
                   , "      if (e > n) e = n;"
                   , "      for (int i = s; i < e; ++i) f(c, i);"
                   , "    }"
                   , "  }"
                   , "  void worker_loop() {"
                   , "    unsigned long long my_gen = 0;"
                   , "    for (;;) {"
                   , "      int spins = 0;"
                   , "      while (gen.load(std::memory_order_acquire) == my_gen) {"
                   , "        if (++spins > 2048) { std::this_thread::yield(); spins = 0; }"
                   , "      }"
                   , "      my_gen = gen.load(std::memory_order_acquire);"
                   , "      if (stop.load(std::memory_order_acquire)) return;"
                   , "      run_work();"
                   , "      done_cnt.fetch_add(1, std::memory_order_release);"
                   , "    }"
                   , "  }"
                   , "  template <typename Fn>"
                   , "  void dispatch(int n, Fn &fn) {"
                   , "    if (nworkers <= 0 || n <= 1) {"
                   , "      for (int i = 0; i < n; ++i) fn(i);"
                   , "      return;"
                   , "    }"
                   , "    cur_fn = [](void *c, int i) { (*static_cast<Fn *>(c))(i); };"
                   , "    cur_ctx = static_cast<void *>(&fn);"
                   , "    count = n;"
                   , "    int ch = n / ((nworkers + 1) * 4);"
                   , "    chunk = ch > 1 ? ch : 1;"
                   , "    next_idx.store(0, std::memory_order_relaxed);"
                   , "    done_cnt.store(0, std::memory_order_relaxed);"
                   , "    gen.fetch_add(1, std::memory_order_release);"
                   , "    run_work();"
                   , "    while (done_cnt.load(std::memory_order_acquire) < nworkers) {}"
                   , "  }"
                   , "};"
                   , "template <typename Fn>"
                   , "static inline void __bsc_sim_pool_run(int n, Fn &&fn) {"
                   , "  static __BscSimPool pool(__bsc_sim_pool_threads());"
                   , "  pool.dispatch(n, fn);"
                   , "}"
                   , "#else"
                   , "static inline int __bsc_sim_pool_threads() { return 1; }"
                   , "template <typename Fn>"
                   , "static inline void __bsc_sim_pool_run(int n, Fn fn) { for (int i = 0; i < n; ++i) fn(i); }"
                   , "#endif"
                   ])) ]

    base_names <- mkCxxAndH flags sb_map fname uses_foreign False
                  ( ids
                  , (model_includes ++ parPoolFrags ++ class_decl ++ new_fn_decl)
                  , (kernel_includes ++
                     sched_includes ++
                     meth_lits ++
                     str_lits ++
                     gate_lits ++
                     ctor_def ++
                     new_fn_def ++
                     sched_fns ++
                     model_methods ++
                     version_methods ++
                     dump_methods ++
                     vcd_methods
                    )
                  )
                  writeFileC
    if not anySplit
      then return base_names
      else do
        let sched_h_frags =
              [ cpp_include "bluesim_primitives.h"
              , cpp_include (mkHName Nothing "" fname)
              , blankLines 1
              ] ++ splitStructs
            sched_h_contents = renderCCFragment $ program
              [ protect_header (fname ++ "_sched") sched_h_frags ]
        sched_h_rel <- writeFileC sched_h_name sched_h_contents
        let emitPart (partIdx, (_, chunkStmts, partConv)) = do
              let (partDef, pState) =
                    runState partConv (initialState ff_map wdef_map (unSpecTo flags))
                  pLits = mkLiteralDecls (literals pState)
                  pStrs = mkStringDecls (M.toList (str_map pState))
                  pForeign = fnCallsForeignFn (SimCCFn "" [] Nothing chunkStmts)
                  pIncludes = [ cpp_include "bluesim_primitives.h"
                              , cpp_include (mkHName Nothing "" fname)
                              , cpp_include sched_h_name ]
                              ++ (if pForeign then [cpp_include "imported_BDPI_functions.h"] else [])
                              ++ [ blankLines 1 ]
                  pName = mkCxxName Nothing "" (fname ++ "_part_" ++ show partIdx)
                  pBuilder = renderCCFragment $ program (pIncludes ++ pLits ++ pStrs ++ [partDef])
              writeFileC pName pBuilder
        part_names <- parMapIO emitPart (zip [(0 :: Int)..] splitPartsRaw)
        return $ base_names ++ [sched_h_rel] ++ part_names

-- Some literals cannot be written inline in the generated C, so they are
-- declared as separate variables at the beginning of the file.
mkLiteralDecls :: [(ASize,Integer)] -> [CCFragment]
mkLiteralDecls [] = [blankLines 0]
mkLiteralDecls lits = [comment "Literal declarations" (blankLines 0)]
                      ++ (concatMap mkLitDecl lits)
                      ++ [blankLines 1]
  where mkLitDecl (sz,val) =
           let name = mkLiteralName sz val
               arr_name = name ++ "_arr";
               arr_words = [ mkUInt32 ((val `shiftR` fromInteger n) .&. 0xFFFFFFFF)
                           | n <- [0,32..(sz-1)] ]
               initializer = mkInitBraces arr_words
               arr_decl = constant . array . unsigned . int $
                            (mkVar arr_name) `assign` initializer
               lit_var = constant $
                            (mkVar name) `ofType` (bitsType 65 CTunsigned)
               lit = construct lit_var [mkUInt32 sz, var arr_name]
           in [static $ arr_decl, static $ lit]


-- String literals may have embedded null characters, so we must
-- construct std::strings for them based on their known size.
mkStringDecls :: [(String,Integer)] -> [CCFragment]
mkStringDecls [] = [blankLines 0]
mkStringDecls lits = [comment "String declarations" (blankLines 0)]
                      ++ (map mkStrDecl lits)
                      ++ [blankLines 1]
  where mkStrDecl (s,n) =
           let name = mkStringLiteralName n
               str_var = constant $
                           (mkVar name) `ofType` (classType "std::string")
           in static $ construct str_var [ mkStr s, mkUInt32 (genericLength s) ]

-- Make a function implementing "construct-on-first-use", but
-- specialized for th VCD backing structures
mkBacking :: SimCCBlock -> CCFragment
mkBacking sb =
  let mod_type = moduleType sb []
      fn_name  = (sb_name sb) ++ "_backing"
      fn_proto = function (reference . mod_type) (mkVar fn_name)
                     [ (userType "tSimStateHdl") (mkVar "simHdl") ]
      new_expr = new (classType (pfxMod ++ (modName sb)))
                     (Just [var "simHdl", mkStr "top", mkNULL])
      backing_fn = (var "vcd_set_backing_instance")
      fn_body  = [ static . ptr . mod_type $
                         (mkVar "instance") `assign` mkNULL
                 , if_cond ((var "instance") `cEq` mkNULL)
                           (block [ stmt $ backing_fn `cCall` [ var "simHdl", mkBool True ]
                                  , (mkVar "instance") `assign` new_expr
                                  , stmt $ backing_fn `cCall` [ var "simHdl", mkBool False ]
                                  ]
                           )
                           Nothing
                 , ret (Just (cDeref (var "instance")))
                 ]
  in define fn_proto (block fn_body)

-- Create one .cxx and one .h file, given a list of
-- referenced blocks, class declarations and method definitions.
mkCxxAndH :: Flags -> SBMap -> String -> Bool -> Bool ->
             ([SBId],[CCFragment],[CCFragment]) ->
             (String -> BB.Builder -> IO String) -> IO [String]
mkCxxAndH flags sb_map name include_foreign is_top (ids,decls,meths) writeFileC = do
  let c_file_name = mkCxxName Nothing "" name
      h_file_name = mkHName Nothing "" name
      c_includes  = [ cpp_include "bluesim_primitives.h"
                    , cpp_include h_file_name ]
      foreign_includes = if include_foreign
                         then [cpp_include "imported_BDPI_functions.h"]
                         else []
      state_files = (catMaybes (ordNub (map (idToHFile sb_map) ids)))
      h_includes  = [ cpp_include "bluesim_types.h"
                    , cpp_include "bs_module.h"
                    , cpp_include "bluesim_primitives.h"
                    , cpp_include "bs_vcd.h"
                    ] ++
                    (map cpp_include state_files)
      c_fragments = c_includes ++ foreign_includes ++ [blankLines 1] ++ meths
      h_fragments = h_includes ++ [blankLines 1] ++ decls
      c_file_contents = renderCCFragment $ program c_fragments
      code_gen_option_comment = literal_comment [codeGenOptionDescr flags is_top]
      h_file_contents = renderCCFragment $ program [ code_gen_option_comment
                                                   , protect_header name h_fragments
                                                   ]
  h_name_rel <- writeFileC h_file_name h_file_contents
  c_name_rel <- writeFileC c_file_name c_file_contents
  return [ h_name_rel, c_name_rel ]
  where idToHFile sb_map id =
          if isPrimBlock id
          then Nothing
          else Just (sb_name (lookupSB sb_map id) ++ ".h")

-- Extract the name from an expression naming a clock port
mkClkName :: AExpr -> String
mkClkName expr = case expr of
                   ASPort _ i -> getIdString i
                   _ -> internalError ("mkClkName: " ++ ppReadable expr)

-- Make a name for a schedule function given the clock expression,
-- edge direction and whether this is for the edge or after it
mkSchedName :: (AExpr,Bool,Bool) -> String
mkSchedName (expr, is_posedge, after_edge) =
  let dir = (if after_edge then "_after" else "") ++
            (if is_posedge then "_posedge_" else "_negedge_")
      clk_name  = escapeClkName (mkClkName expr)
  in "schedule" ++ dir ++ clk_name

-- remove chars which can't be in a C Id, like '.'
escapeClkName :: String -> String
escapeClkName "" = ""
escapeClkName ('.':cs) = ('_' : escapeClkName cs)
escapeClkName (c:cs)   = (c   : escapeClkName cs)

-- ----------------
