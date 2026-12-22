{-# LANGUAGE CPP, BangPatterns #-}
module SimExpand ( simExpand, simExpandSched, simCheckPackage ) where

import Data.Maybe (isNothing, isJust, catMaybes, mapMaybe, maybeToList)
import Data.List (partition, nub, sort, sortBy, sortOn, delete, foldl')
import Data.Ord (Down(..))
import qualified Data.Array as A
import Control.Monad (when, guard, msum, foldM {-, mapM_ -})
import Control.Monad.Except (runExceptT)
import Control.Exception (evaluate)
import Data.Time.Clock (getCurrentTime, diffUTCTime)
import Debug.Trace
import ParUtil (enableParCapabilities, parMapIO, parMapNF)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.IntSet as IS

import IOUtil(progArgs)
import Error (internalError, EMsg, ErrMsg(..), ErrorHandle, bsError,
              convExceptTToIO)
import Position (noPosition, getPosition)
import PPrint
import Flags
import FStringCompat(FString, mkFString)
import Backend

import PreStrings (sSigned, sUnsigned, fsEmpty)
import PreIds (idDefaultClock, idDefaultReset)
import Id (mkId,
           setSignedId, getIdString, unQualId, isRdyId,
           getIdBaseString, getIdQual, setIdQual, getIdQualString, setIdQualString, emptyId,
           mkIdTempReturn)
import VModInfo
import Wires(WireProps(..), ClockDomain)
import Pragma(PProp(..), isAlwaysEn, isEnWhenRdy, RulePragma(..))
import ASyntax
import ASyntaxUtil(aSubst, findAExprs, exprFold)
import AScheduleInfo
import AUses(MethodId(..))
import Params(isConstAExpr)
import SimPackage
import SimPrimitiveModules(getPrimDomainInfo, checkBluesimPrimitives)
import SimCCBlock(SimCCBlock(..), primBlocks)
import SchedInfo (methodConflictInfo, sSB)
import ABin (ABin(..), ABinModInfo(..), ABinForeignFuncInfo(..))
import ForeignFunctions(ForeignFunction(..))
import ABinUtil(HierMap, getABIHierarchy, assertNoSchedErr, readAndCheckABinPath)
import SimDomainInfo

import SCC (tsort)

import Util (headOrErr, map_insertManyWith, allPairs, stableOrdNub, mapFst, mapSnd)
import GraphUtil(extractOneCycle_map, reverseMap)

-- ===============
-- Traces

trace_mergesched, trace_bs_mcd :: Bool
trace_mergesched = "-trace-mergesched" `elem` progArgs
trace_bs_mcd = "-trace-bs-mcd" `elem` progArgs


-- ===============

-- topname: the top module of the design
-- fabis: the name of each .ba file paired with its contents
--        (file + abi = fabi)
--        the filename is kept for reporting errors to the user
simExpand :: ErrorHandle -> Flags -> String -> [(String, ABin)] -> IO SimSystem
simExpand errh flags topname fabis = do
    -- get the names of the primitives
    -- (to put in the list of mods we don't need .ba for)
    let prim_names = map sb_name primBlocks
        prim_set   = S.fromList prim_names

    t_start <- getCurrentTime
    enableParCapabilities
    fabis' <- preloadABIHierarchy errh (verbose flags) (ifcPath flags) prim_set topname fabis
    t_pre <- getCurrentTime
    when useModularDebug $
        traceM ("[MODULAR-TIME] preloadABIHierarchy (" ++ show (length fabis') ++ " .ba): " ++ show (diffUTCTime t_pre t_start))

    (topmodId, hiermap, instmap, ffuncmap, filemap, _, emodinfos_used_by_name)
        <- convExceptTToIO errh $
           getABIHierarchy errh (verbose flags) (ifcPath flags) (Just Bluesim)
                           prim_names topname fabis'
    t_hier <- getCurrentTime
    when useModularDebug $
        traceM ("[MODULAR-TIME] getABIHierarchy: " ++ show (diffUTCTime t_hier t_pre))

    modinfos_used_by_name <- convExceptTToIO errh $
                             assertNoSchedErr emodinfos_used_by_name

    -- reject top-level modules with always_enabled ifc, if generating
    -- a Bluesim executable
    let topModInfo =
           case (lookup (getIdString topmodId) modinfos_used_by_name) of
               Just (mi,_) -> mi
               Nothing     -> internalError ("simExpand: topmodId not found")
    when ((not (genSysC flags)) && (hasEnabledMethod topModInfo)) $
        bsError errh [(noPosition, EBSimEnablePragma)]

    -- reject top-level modules with arguments or params in Bluesim or SystemC
    let (top_args, top_params) = getArgsAndParams topModInfo
    if (genSysC flags)
     then when ((not (null top_args)) || (not (null top_params))) $
               bsError errh [(noPosition, EBSimTopLevelArgOrParam True (top_args ++ top_params))]
     else when ((not (null top_args)) || (not (null top_params))) $
               bsError errh [(noPosition, EBSimTopLevelArgOrParam False (top_args ++ top_params))]

    t0 <- getCurrentTime
    let expandStrict x = do
            p <- simExpandABin errh flags x
            _ <- evaluate (M.size (sp_local_defs p) + M.size (sp_method_order_map p) +
                           M.size (sp_state_instances p) + length (sp_gate_map p))
            return p
        -- LPT largest-first scheduling eliminates tail stragglers across cores
        modWeight (mi, _) =
            let apkg = abmi_apkg mi
            in  length (apkg_local_defs apkg) + length (apkg_rules apkg) * 4
        sorted_modinfos =
            sortBy (\a b -> compare (Down (modWeight a)) (Down (modWeight b)))
                   (map snd modinfos_used_by_name)
    simpkgs <- parMapIO expandStrict sorted_modinfos
    let pkg_map = M.fromList (map (\p -> (sp_name p,p)) simpkgs)
    t1 <- getCurrentTime
    when useModularDebug $
        traceM ("[MODULAR-TIME] simExpandABin: " ++ show (diffUTCTime t1 t0))

    -- record default clock and reset for top module
    let def_clk = msum $ [ lookup idDefaultClock xs
                         | (PPclock_osc xs) <- (abmi_pps topModInfo)
                         ] ++
                         [Just "CLK"]
        top_clk = do x <- def_clk
                     guard (not (null x))
                     return x
        def_rst = msum $ [ lookup idDefaultReset xs
                         | (PPreset_port xs) <- (abmi_pps topModInfo)
                         ] ++
                         [Just "RSTN"]
        top_rst = do x <- def_rst
                     guard (not (null x))
                     return x

    (simscheds, mod_segs, mod_ticks) <- simExpandSchedOpt useModularSchedule
                                            modinfos_used_by_name hiermap instmap topname

    return $ SimSystem { ssys_packages    = pkg_map
                       , ssys_schedules   = simscheds
                       , ssys_top         = topmodId
                       , ssys_instmap     = instmap
                       , ssys_ffuncmap    = ffuncmap
                       , ssys_filemap     = filemap
                       , ssys_default_clk = top_clk
                       , ssys_default_rst = top_rst
                       , ssys_mod_segments = mod_segs
                       , ssys_mod_ticks    = mod_ticks
                       }

-- Parallel BFS pre-loader for .ba files before getABIHierarchy.
-- Loads each wave of newly discovered submodule .ba files concurrently across
-- worker threads so BinData.decode runs in parallel across cores.
preloadABIHierarchy :: ErrorHandle -> Bool -> [String] -> S.Set String ->
                       String -> [(String, ABin)] -> IO [(String, ABin)]
preloadABIHierarchy errh be_verbose ifc_path prim_set topname init_fabis = do
    let abinModName (ABinMod abi _)         = getIdString (apkg_name (abmi_apkg abi))
        abinModName (ABinForeignFunc ffi _) = getIdString (ff_name (abffi_foreign_func ffi))
        abinModName (ABinModSchedErr _ _)   = ""
        init_names = S.fromList [ abinModName abi | (_, abi) <- init_fabis ]
        extractChildren (ABinMod abi _) =
            [ getVNameString (vName (avi_vmi avi))
            | avi <- apkg_state_instances (abmi_apkg abi) ]
        extractChildren _ = []
        forceABin ab@(ABinMod abi _) =
            let apkg = abmi_apkg abi
                asi = abmi_aschedinfo abi
                (RuleRelationDB _ rrm) = asi_rule_relation_db asi
            in (length (apkg_local_defs apkg) +
                length (apkg_rules apkg) +
                length (apkg_interface apkg) +
                length (apkg_state_instances apkg) +
                length (asi_sched_graph asi) +
                M.size rrm) `seq` ab
        forceABin ab = ab
        loadOne mod_name = do
            res <- runExceptT (readAndCheckABinPath errh be_verbose ifc_path (Just Bluesim) mod_name)
            case res of
              Right (Just (fn, ab)) -> do
                let !ab' = forceABin ab
                _ <- evaluate ab'
                return (Just (fn, ab'))
              _ -> return Nothing
        bfs _ acc [] = return (reverse acc)
        bfs seen acc frontier = do
            let toLoad = stableOrdNub [ m | m <- frontier
                                          , m `S.notMember` seen
                                          , m `S.notMember` prim_set ]
            if null toLoad
              then return (reverse acc)
              else do
                loaded <- fmap catMaybes (parMapIO loadOne toLoad)
                let seen' = foldl' (flip S.insert) seen toLoad
                    nextFrontier = concatMap (extractChildren . snd) loaded
                    acc' = reverse loaded ++ acc
                bfs seen' acc' nextFrontier
        startFrontier =
            if topname `S.member` init_names
            then concatMap (extractChildren . snd) init_fabis
            else [topname]
    loaded <- bfs init_names [] startFrontier
    return (init_fabis ++ loaded)

-- ===============

simExpandABin :: ErrorHandle -> Flags -> (ABinModInfo,String) -> IO SimPackage
simExpandABin errh flags (abi,ver) = do
    let
        -- we will update the apkg, so name this as the initial value
        apkg0 = abmi_apkg abi

    when (trace_bs_mcd) $ do
        traceM ("domains = " ++ ppReadable (apkg_clock_domains apkg0))
        traceM ("resets = " ++ ppReadable (apkg_reset_list apkg0))
        let inst_tuples =
                [ (avi_vname avi, getInstArgs avi)
                    | avi <- apkg_state_instances apkg0 ]
        traceM ("insts = " ++ ppReadable inst_tuples)
        let rule_tuples =
                [ (arule_id r, arule_wprops r) | r <- apkg_rules apkg0 ]
        traceM ("rules = " ++ ppReadable rule_tuples)

    -- ----------
    -- Check the package for features not supported by Bluesim
    -- and do any necessary changes (such as inlining module arg exprs)

    -- We already did this prior to generating .ba, but we do it again
    -- here to be sure.

    -- Checks include:

    -- - Inout is not allowed in the ifc or as arguments

    -- - unsupported primitives (MCD, for example)

    -- - module arg exprs
    --
    -- Bluesim can only handle module instantiation arguments which
    -- are static.  VArgInfo distinguishes between Param and Port,
    -- but Bluesim has to treat everything as a Param.
    -- Check here that the values to Port are also constant expressions.
    --
    -- However, isConstAExpr expects all defs to be inlined.
    -- During elaboration, iParams only inlines for Param exprs.
    -- Bluesim needs this inlining to be done for Port too.

    apkg1 <- simCheckPackage errh True apkg0

    -- ----------
    -- Make sure that all ActionValue method return values use a
    -- temporary def.  This is required for the sorting which
    -- ensures that method calls occur in schedule order within an
    -- ActionValue method (see SimMakeCBlocks.hs::tsortActionsAndDefs).
    -- We also lift any method return of a foreign function result,
    -- because that is required for handling of imported function calls.
    let apkg = makeMethodTemps apkg1

    let
        -- ----------
        -- package fields

        -- these we will update, so name indicates they are the initial values
        defs0  = apkg_local_defs apkg

        -- ----------
        -- Remove $signed and $unsigned calls
        -- Sign information is preserved in IdP_signed prop on the ADef's Id
        removeSignCasts def@(ADef id ty (AFunCall _ _ name _ [arg]) props) =
            if (name == sSigned) || (name == sUnsigned)
            then ADef (setSignedId id) ty arg props
            else def
        removeSignCasts def = def

        defs1 = map removeSignCasts defs0

    -- ----------
    -- convert noinline function calls to method calls
    -- and create instantiations for the modules they are calls on

    -- XXX technically, we don't need to convert to method calls,
    -- XXX if we handle ANoInlineFun in aExprToCExpr ?

    let (defs, noinline_instances) = getNoInlineInfo defs1

    -- ----------
    -- identify the gates used in the module (not just connected between mods)
    -- and assign unique numbers (to be the names for those gates in codegen)

    -- XXX Is it worth only keeping around the gates which are used as exprs
    -- XXX (or do we eventually want to dump VCDs for all gates, for example?)
    -- XXX Because maybe it's better to just walk the args and the submods
    -- XXX to get the full list, than to walk all AExprs of the module?
    -- XXX Note that some gates used directly in the ARule won't be included.
    let
        gates = findGates (apkg_inputs apkg) (apkg_interface apkg) defs

    -- ----------
    -- create the SimPackage

    let insts = apkg_state_instances apkg

    let simpkg = SimPackage {
                     sp_name = apkg_name apkg,
                     sp_is_wrapped = apkg_is_wrapped apkg,
                     sp_version = ver,
                     sp_pps = abmi_pps abi,
                     sp_size_params = apkg_size_params apkg,
                     sp_inputs = apkg_inputs apkg,
                     sp_clock_domains = apkg_clock_domains apkg,
                     sp_external_wires = apkg_external_wires apkg,
                     sp_reset_list = apkg_reset_list apkg,
                     sp_state_instances = mkAVInstMap insts,
                     sp_noinline_instances = noinline_instances,
                     sp_method_order_map = mkMethodOrderMap insts,
                     sp_local_defs = mkDefMap defs,
                     sp_rules = apkg_rules apkg,
                     sp_interface = apkg_interface apkg,
                     sp_schedule = let asi = abmi_aschedinfo abi
                                   in asi { asi_sched_graph      = []
                                          , asi_rule_relation_db = RuleRelationDB S.empty M.empty
                                          },
                     sp_pathinfo = abmi_pathinfo abi,
                     sp_gate_map = gates,
                     sp_schedule_pragmas = apkg_schedule_pragmas apkg
                 }

    return simpkg


-- ===============

simExpandSched :: [(String, (ABinModInfo,String))] -> HierMap -> InstModMap ->
                  String -> IO [SimSchedule]
simExpandSched abis0 hiermap instmap topmod = do
    (scheds, _, _) <- simExpandSchedOpt False abis0 hiermap instmap topmod
    return scheds

simExpandSchedOpt :: Bool -> [(String, (ABinModInfo,String))] -> HierMap -> InstModMap ->
                     String -> IO ([SimSchedule], M.Map String [SimModSegment], M.Map String [SimModTick])
simExpandSchedOpt use_modular abis0 hiermap instmap topmod = do

    let abis = [ (n,mi) | (n,(mi,_)) <- abis0 ]

    -- ----------
    -- merge the schedules

    (combscheds_by_domain, mod_segs, mod_ticks)
        <- mergeSchedules use_modular abis hiermap instmap topmod

    -- ----------
    -- create the SimSchedule

    let
        mkPosSched (aclk, csi) =
            let (sched_graph, sched_order) = flattenCombSchedGraph csi

                (sched_nodes, exec_nodes) = partition isSchedNode sched_order
                urgency_order = map getSchedNodeId sched_nodes
                earliness_order = map getSchedNodeId exec_nodes
                find_conflicts i =
                    M.findWithDefault [] i (csi_conflicts csi)
                conflict_pairs =
                    map (\i -> (i,find_conflicts i)) urgency_order
                asched = ASchedule [ASchedEsposito conflict_pairs]
                                   (reverse earliness_order)
                di = headOrErr "simExpandSched"
                               (M.elems (csi_domain_info_map csi))
                early_rules = di_clock_crossing_rules di
                early_set = S.fromList early_rules
                before_early_rules =
                    if S.null early_set
                    then []
                    else concat [ filter (\x -> (getSchedNodeId x) /= r) ns
                                | (n,ns) <- sched_graph
                                , let r = getSchedNodeId n
                                , r `S.member` early_set
                                ]
            in if (null before_early_rules)
               then SimSchedule { ss_clock = aclk
                                , ss_posedge = True
                                , ss_schedule = asched
                                , ss_disjoint_rules_db = csi_drdb csi
                                , ss_sched_graph = sched_graph
                                , ss_sched_order = sched_order
                                , ss_domain_info_map = csi_domain_info_map csi
                                , ss_early_rules = early_rules
                                }
               else internalError $ "unexpected nodes before clock-crossing rule: " ++
                                    (show before_early_rules)

        pos_scheds = map mkPosSched combscheds_by_domain

    let showSchedOrder ss =
            traceM ("sched order: " ++ ppReadable (ss_sched_order ss))
    when trace_mergesched $
        mapM_ showSchedOrder pos_scheds

    -- ----------
    -- return all the schedules

    let simscheds = pos_scheds

    return (simscheds, mod_segs, mod_ticks)

-- ---------------

flattenCombSchedGraph :: CombSchedInfo ->
                         ([(SchedNode, [SchedNode])], [SchedNode])
flattenCombSchedGraph csi =
  let
      sched_map = csi_sched_map csi
      rrmap = csi_rule_rel_map csi

      sched_graph = M.toList sched_map

      -- M.keys sched_map is already in ascending Ord SchedNode order
      sorted_nodes = M.keys sched_map
      num_nodes = length sorted_nodes
      nodesToInt :: M.Map FastSchedNode Int
      nodesToInt = M.fromList $ zip (map FSN sorted_nodes) [0..]
      getInt n = M.findWithDefault (internalError "flattenCombSchedGraph.getInt")
                                   (FSN n)
                                   nodesToInt
      intToNodes :: A.Array Int SchedNode
      intToNodes = A.listArray (0, num_nodes - 1) sorted_nodes
      getNode i  = intToNodes A.! i
      sched_graph_int =
          let indexed = zip [(0 :: Int)..] sched_graph
          in if num_nodes < 2048
             then [ (i, map getInt vs) | (i, (_, vs)) <- indexed ]
             else let chunkSz = max 256 ((num_nodes + 15) `div` 16)
                      splitC [] = []
                      splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                      cvtChunk = map (\(i, (_, vs)) -> (i, map getInt vs))
                  in concat (parMapNF cvtChunk (splitC indexed))

      -- whether the ordering of two nodes is only because of
      -- foreign func uses (and therefore the edge can be dropped)
      isFFuncEdge (Exec r1, Exec r2) =
          case (M.lookup (r1,r2) rrmap) of
            Just (RuleRelationInfo
                      Nothing Nothing Nothing Nothing Nothing
                      (Just CFFuncArbitraryChoice)) -> True
            _ -> False
      isFFuncEdge _ = False

      findFFuncEdges scc =
          let -- XXX we could go through the trouble of finding
              -- XXX just the edges on the cycles, and even of finding
              -- XXX some minimal set of edges to break the cycles,
              -- XXX but it didn't seem worth the effort.
              pairs = allPairs $ map getNode scc
          in  filter isFFuncEdge pairs
  in
      case (tsort sched_graph_int) of
        Right order -> (sched_graph, map getNode order)
        Left sccs ->
          let
              edges_to_remove = concatMap findFFuncEdges sccs
              new_sched_map =
                  let updateFn n priors = case (delete n priors) of
                                             [] -> Nothing
                                             rest -> Just rest
                      -- (n1, n2) means delete n1 from n2's priors
                      foldFn (n1, n2) = M.update (updateFn n1) n2
                  in  foldr foldFn sched_map edges_to_remove
              new_sched_graph = M.toList new_sched_map
              new_sched_graph_int = M.toList $ M.mapKeys getInt $ M.map (map getInt) $ new_sched_map
          in
              -- try once more, with the bias edges removed
              case (tsort new_sched_graph_int) of
                Right order -> (new_sched_graph, map getNode order)
                Left [] -> internalError "empty scc"
                Left (scc:_) ->
                    let one_cycle = extractOneCycle_map new_sched_map (map getNode scc)
                    in  internalError ("cycle in combsched: " ++
                                       ppReadable one_cycle)


-- ===============
-- Merging schedules

-- This the intermediate data which is carried around while combining
-- AScheduleInfos.  After merging is done, this info is processed to
-- create the final SimSchedule.
data CombSchedInfo = CombSchedInfo
    {
      -- this is used to reconstruct the ASchedule
      csi_conflicts :: ConflictMap,
      csi_drdb :: DisjointRulesDB,
      -- from this we can get the sched_graph and
      -- (by flattening) the sched_order
      csi_sched_map :: SchedMap,
      csi_rule_rel_map :: RuleRelationMap,
      -- clock domain info (rules, clocked submods, resets)
      csi_domain_info_map :: DomainInfoMap
    }
  deriving (Eq, Show)

-- Just the conflict info from the RuleRelationDB
-- (the disjoint info cannot be accumulated across method calls)
type RuleRelationMap = M.Map (AId, AId) RuleRelationInfo

-- The schedule graphs will be converted from list to map for better access
type SchedMap = M.Map SchedNode [SchedNode]

-- The Esposito scheduler is a list of rules/methods paired with the
-- more urgent rules/methods that block it.  This pairing we will store
-- as a map, for better update and access.
type ConflictMap = M.Map AId [AId]

-- ------

-- A map from module name to the result of merging all the schedules
-- from submodules into this parent module.  This is the map we will
-- be building up from the leaves of the design, from an empty map.
type CSIMap = M.Map String CombSchedInfo


-- ----------

reverseSchedMap :: SchedMap -> SchedMap
reverseSchedMap smap = M.mapKeys unFSN $ M.map (map unFSN) $ reverseMap smap'
  where smap' = M.mapKeys FSN $ M.map (map FSN) smap

reverseConflictMap :: ConflictMap -> ConflictMap
reverseConflictMap cmap = reverseMap cmap

-- ----------

makeDomainMaps :: [AClockDomain] -> [ARule] -> [AVInst] -> [AIFace] ->
                  (DomainIdMap, DomainInfoMap)
makeDomainMaps cds rs insts iface =
    let
        -- convert a domain to its DomainId
        domainToDomainId cd = (emptyId, cd)

        -- empty info, for building up from
        emptyDomainInfo = DomainInfo {
                              di_clocks = [],
                              di_domains = [],
                              di_rules = [],
                              di_clock_crossing_rules = [],
                              di_prims = [],
                              di_prim_resets = [],
                              di_output_clocks = [],
                              di_clock_substs = []
                          }

      -- ----------
      -- domain Id map

        -- make a map from clocks visible in this module to their DomainId
        domain_id_map =
            makeDomainIdMap
                [ (aclk, domainToDomainId cd)
                      | (cd, aclks) <- cds,
                        aclk <- aclks ]

      -- ----------
      -- start the domain info map with just the domain info

        dinfoFromClks dom_id aclks = emptyDomainInfo { di_clocks = aclks,
                                                       di_domains = [dom_id] }

        dmap_with_clks =
            M.fromList [ (dom_id, dinfoFromClks dom_id aclks)
                       | (cd, aclks) <- cds
                       , let dom_id = domainToDomainId cd
                       ]

      -- ----------
      -- accumulate rule info

        singleRule r False = emptyDomainInfo { di_rules = [r] }
        singleRule r True  = emptyDomainInfo { di_rules = [r]
                                             , di_clock_crossing_rules = [r] }

        -- assumes no duplicates

        accumRule :: ARule -> DomainInfoMap -> DomainInfoMap
        accumRule r map_so_far =
            let rid = arule_id r
                cd = getWPropDomain rid (arule_wprops r)
                clock_crossing = RPclockCrossingRule `elem` (arule_pragmas r)
                new_dom = domainToDomainId cd
                new_rl = singleRule rid clock_crossing
            in
                M.insertWith joinDomainInfo new_dom new_rl map_so_far

        -- add the rules to the map
        dmap_with_clks_rules = foldr accumRule dmap_with_clks rs

      -- ----------
      -- accumulate primitive info

        singlePrim p@(pid, (arg_id, _)) True =
            emptyDomainInfo { di_prims = [p]
                            , di_prim_resets = [(pid, arg_id)]
                            }
        singlePrim p False =
            emptyDomainInfo { di_prims = [p] }

        -- primtives
        prim_names = map sb_name primBlocks

        accumPrim :: AVInst -> DomainInfoMap -> DomainInfoMap
        accumPrim p map_so_far
          | (getVNameString (vName (avi_vmi p)) `notElem` prim_names) = map_so_far
        accumPrim p map_so_far =
            let pid = avi_vname p
                -- all the clock arguments to the module
                clk_infos = [ (aclk, arg_id)
                                | (ClockArg arg_id, clk_expr) <- getInstArgs p,
                                  let aclk = getClkFromAExpr clk_expr,
                                  -- don't count the ones with no clock
                                  not (isNoClock aclk)
                                  ]
                -- (input) clocks associated with input resets
                rst_clks =
                    nub $ [ c | (r, (mp, (Just c)))
                                    <- input_resets (vRst (avi_vmi p)),
                                -- ignore resets which don't have a port
                                isJust mp ]
                -- convert it to the DomainInfo form
                infoToEntry :: (AClock, AId) -> (DomainId, DomainInfo)
                infoToEntry (aclk, arg_id) =
                  let has_reset = arg_id `elem` rst_clks
                  in (findDomainId domain_id_map aclk,
                      singlePrim (pid, (arg_id, aclk)) has_reset)
                new_entries = map infoToEntry clk_infos
                new_map = M.fromListWith joinDomainInfo new_entries
            in
                M.unionWith joinDomainInfo new_map map_so_far

        dmap_with_clks_rules_prims =
            foldr accumPrim dmap_with_clks_rules insts

      -- ----------
      -- add the output clocks

        singleOutClk c = emptyDomainInfo { di_output_clocks = [c] }

        outclks = [ (findDomainId domain_id_map aclk,
                     singleOutClk (clk_id, aclk))
                        | (AIClock clk_id aclk _) <- iface,
                          -- noClock has no domain
                          not (isNoClock aclk) ]

        dmap_with_clks_rules_prims_outclks =
            let outclk_map = M.fromListWith joinDomainInfo outclks
            in M.unionWith joinDomainInfo outclk_map dmap_with_clks_rules_prims

      -- ----------
      -- return the result

    in
        (domain_id_map, dmap_with_clks_rules_prims_outclks)


-- This assumes no duplicates (uses ++ instead of `union`)
joinDomainInfo :: DomainInfo -> DomainInfo -> DomainInfo
joinDomainInfo di1 di2 =
    DomainInfo {
        di_clocks = (di_clocks di1) ++ (di_clocks di2),
        di_domains = (di_domains di1) ++ (di_domains di2),
        di_rules = (di_rules di1) ++ (di_rules di2),
        di_clock_crossing_rules = (di_clock_crossing_rules di1) ++ (di_clock_crossing_rules di2),
        di_prims = (di_prims di1) ++ (di_prims di2),
        di_prim_resets = (di_prim_resets di1) ++ (di_prim_resets di2),
        di_output_clocks = (di_output_clocks di1) ++ (di_output_clocks di2),
        di_clock_substs = (di_clock_substs di1) ++ (di_clock_substs di2)
    }

-- ----------

substInputClockInDomainInfo :: AClock -> AClock -> DomainInfo -> DomainInfo
substInputClockInDomainInfo child_clk parent_clk child_dom_info =
    let
        clocks      = di_clocks               child_dom_info
        domains     = di_domains              child_dom_info
        rules       = di_rules                child_dom_info
        cross_rules = di_clock_crossing_rules child_dom_info
        prims       = di_prims                child_dom_info
        prim_resets = di_prim_resets          child_dom_info
        output_clks = di_output_clocks        child_dom_info
        clk_substs  = di_clock_substs         child_dom_info

        -- ----------
        -- clocks are unchanged

        clocks'  = clocks
        domains' = domains

        -- ----------
        -- the set of rules remains the same

        rules'       = rules
        cross_rules' = cross_rules

        -- ----------
        -- Replace the child clock with the parent clock in primitives
        -- (this will include any gate from the parent)

        substPrim (inst, (arg_id, clk)) | clk == child_clk
            = (inst, (arg_id, parent_clk))
        substPrim p = p

        prims' = map substPrim prims

        -- reset ids are unchanged
        prim_resets' = prim_resets

        -- ----------
        -- Output clocks which come from input clocks should be substituted

        substOutputClk (clk_id, aclk) | aclk == child_clk
                         = (clk_id, parent_clk)
        substOutputClk c = c

        output_clks' = map substOutputClk output_clks

        -- ----------
        -- Substitute in the clock substitutions and add this substitution

        substClockSubst (orig_clk, new_clk) | new_clk == child_clk
                          = (orig_clk, parent_clk)
        substClockSubst s = s

        clk_substs' = [(child_clk, parent_clk)] ++
                      (map substClockSubst clk_substs)

        -- ----------
    in
        DomainInfo {
            di_clocks               = clocks',
            di_domains              = domains',
            di_rules                = rules',
            di_clock_crossing_rules = cross_rules',
            di_prims                = prims',
            di_prim_resets          = prim_resets',
            di_output_clocks        = output_clks',
            di_clock_substs         = clk_substs'
        }

-- ----------

substOutputClockInDomainInfo :: AClock -> AClock -> DomainInfo -> DomainInfo
substOutputClockInDomainInfo parent_clk child_clk parent_dom_info =
    let
        clocks      = di_clocks               parent_dom_info
        domains     = di_domains              parent_dom_info
        rules       = di_rules                parent_dom_info
        cross_rules = di_clock_crossing_rules parent_dom_info
        prims       = di_prims                parent_dom_info
        prim_resets = di_prim_resets          parent_dom_info
        output_clks = di_output_clocks        parent_dom_info
        clk_substs  = di_clock_substs         parent_dom_info

        -- ----------
        -- clocks are unchanged
        -- (the child clock will be added when we join the domain infos)

        clocks'  = clocks
        domains' = domains

        -- ----------
        -- the set of rules remains the same

        rules'       = rules
        cross_rules' = cross_rules

        -- ----------
        -- Replace the parent clock with the child clock in primitives

        substPrim (inst, (arg_id, clk)) | clk == parent_clk
            = (inst, (arg_id, child_clk))
        substPrim p = p

        prims' = map substPrim prims

        -- reset ids are unchanged
        prim_resets' = prim_resets

        -- ----------
        -- Output clocks

        substOutputClk (clk_id, aclk) | aclk == parent_clk
                         = (clk_id, child_clk)
        substOutputClk c = c

        output_clks' = map substOutputClk output_clks

        -- ----------
        -- Substitute in the clock substitutions and add this substitution

        substClockSubst (orig_clk, new_clk) | new_clk == parent_clk
                          = (orig_clk, child_clk)
        substClockSubst s = s

        clk_substs' = [(parent_clk, child_clk)] ++
                      (map substClockSubst clk_substs)

        -- ----------
    in
        DomainInfo {
            di_clocks               = clocks',
            di_domains              = domains',
            di_rules                = rules',
            di_clock_crossing_rules = cross_rules',
            di_prims                = prims',
            di_prim_resets          = prim_resets',
            di_output_clocks        = output_clks',
            di_clock_substs         = clk_substs'
        }

-- ----------

mergeSchedules :: Bool -> [(String, ABinModInfo)] -> HierMap -> InstModMap ->
                  String -> IO ([(AClock, CombSchedInfo)], M.Map String [SimModSegment], M.Map String [SimModTick])
mergeSchedules use_modular abis hiermap instmap topmod = do
    -- ----------
    -- trace

    let showSched abi =
            traceM ("sched (" ++
                    ppReadable (apkg_name (abmi_apkg abi)) ++ "): " ++
                    ppReadable (asi_sched_graph (abmi_aschedinfo abi)))
    when trace_mergesched $
        mapM_ showSched (map snd abis)

    -- ----------

    t0 <- getCurrentTime
    let abi_map = M.fromList abis
        prim_set = S.fromList (map sb_name primBlocks)
        has_any_ffunc = any (hasFFuncArbitraryChoice . snd) abis
        pu_map = mkParentUseModMap abis
    _ <- evaluate (M.size pu_map)
    t1 <- getCurrentTime
    when useModularDebug $
        traceM ("[MODULAR-TIME] mkParentUseModMap: " ++ show (diffUTCTime t1 t0))
    (smap, mod_segs, mod_ticks) <-
        combineSchedInfosPar use_modular topmod abi_map prim_set has_any_ffunc
                             hiermap pu_map
    t2 <- getCurrentTime
    when useModularDebug $
        traceM ("[MODULAR-TIME] combineSchedInfosPar: " ++ show (diffUTCTime t2 t1))
    let combschedinfo = case (M.lookup topmod smap) of
                            Just (x, _) -> x
                            Nothing -> internalError "combschedinfo"

    -- ----------
    -- trace of the result

    when trace_mergesched $ do
        traceM ("comb sched_map = " ++
                ppReadable (csi_sched_map combschedinfo))
        traceM ("comb conflicts = " ++
                ppReadable (csi_conflicts combschedinfo))

    -- ----------
    -- return the result

    -- XXX combineSchedInfos could have been splitting the CSIs by domain
    -- XXX as it was building up from the leaves.  Here, we have built one
    -- XXX graph and kept rule domain info alongside, so that we can split
    -- XXX the graph at the end.

    -- since the domain info hasn't been built with methods, we'll need to
    -- pass them in, to add them.  (we didn't build with them, because for
    -- each submodule, we throw the method info away, so it's wasted work)
    let res = let topabi = getABIMap topmod abi_map
                  topifc = apkg_interface (abmi_apkg topabi)
              in  splitCSIByClock topifc combschedinfo

    when trace_bs_mcd $ do
        let getSchedIds es =
                nub $ concat $
                [ [getSchedNodeId n1] ++ map getSchedNodeId n2s
                    | (n1, n2s) <- es ]
            domain_tuples =
                [ (cd, rs) | (cd, csi) <- res,
                              let rs = getSchedIds
                                           (M.toList (csi_sched_map csi)) ]
        traceM ("merged domains = " ++ ppReadable domain_tuples)

    return (res, mod_segs, mod_ticks)

-- ----

splitCSIByClock :: [AIFace] -> CombSchedInfo -> [(AClock, CombSchedInfo)]
splitCSIByClock topifc csi =
    let
        confls = csi_conflicts csi -- ConflictMap
        drdb = csi_drdb csi -- DisjointRulesDB
        smap = csi_sched_map csi -- SchedMap
        dmap = csi_domain_info_map csi -- DomainInfoMap
        rrmap = csi_rule_rel_map csi -- RuleRelationMap

        -- make a map from domain to the top-level methods in that domain
        ifc_dmap =
            let accumMeth (AIClock {}) map_so_far = map_so_far
                accumMeth (AIReset {}) map_so_far = map_so_far
                accumMeth m map_so_far =
                    let mid = aif_name m
                        cd = getWPropDomain mid (aif_props m)
                    in  M.insertWith (++) cd [mid] map_so_far
            in  foldr accumMeth M.empty topifc

        getDomainMeths cd = case (M.lookup (snd cd) ifc_dmap) of
                                Nothing -> []
                                Just ms -> ms

        -- from all the clocks in a domain, choose the best
        countChars :: Char -> String -> Int
        countChars _ []     = 0
        countChars t (c:cs) = (if (c == t) then 1 else 0) + (countChars t cs)
        numLevels :: Char -> AExpr -> Int
        numLevels d e@(ASPort _ i)     = 1 + ((countChars d) . getIdString) i
        numLevels d e@(AMGate _ i1 i2) = 1 + ((countChars d) . getIdString) i1 + ((countChars d) . getIdString) i2
        numLevels _ _                  = 0
        cmp_clk :: AClock -> AClock -> Ordering
        cmp_clk (AClock o1 g1) (AClock o2 g2)
          | (numLevels '.' g1) < (numLevels '.' g2) = LT
          | (numLevels '.' g1) > (numLevels '.' g2) = GT
          | (numLevels '.' o1) < (numLevels '.' o2) = LT
          | (numLevels '.' o1) > (numLevels '.' o2) = GT
          | otherwise = (numLevels '$' o1) `compare` (numLevels '$' o2)
        findBestClock :: [AClock] -> AClock
        findBestClock aclks =
           let sorted_clks = sortBy cmp_clk aclks
           in  headOrErr "splitCSIByClock: no clocks found" sorted_clks

        domains :: [(DomainId, DomainInfo)]
        --domains = filter clocks_something $ M.toList dmap
        domains = M.toList dmap

        -- for each domain, extract the CSI for that domain
        extractCSI (cd, dinfo) =
            let aclk = findBestClock (di_clocks dinfo)
                cd_rules = di_rules dinfo
                cd_methods = getDomainMeths cd
                cd_rules_and_meths = cd_rules ++ cd_methods
                csi = CombSchedInfo {
                         csi_conflicts = extractConflicts cd_rules_and_meths,
                         csi_drdb = extractDRDB cd_rules_and_meths,
                         csi_sched_map = extractSchedMap cd_rules_and_meths,
                         csi_domain_info_map = M.singleton cd dinfo,
                         csi_rule_rel_map = extractRuleRelMap cd_rules_and_meths
                      }
            in (aclk, csi)

        -- XXX leave them as the full info for now
        extractConflicts _ = confls
        extractDRDB _ = drdb
        extractRuleRelMap _ = rrmap

        extractSchedMap :: [ARuleId] -> SchedMap
        extractSchedMap cd_rs =
            let cd_rs_set = S.fromList cd_rs
                -- func to see if a SchedNode is in the domain
                inDomain :: SchedNode -> Bool
                inDomain sn = (getSchedNodeId sn) `S.member` cd_rs_set

                -- flatten to a list (already in strictly ascending Ord SchedNode order)
                es = M.toList smap
                -- if there are any outgoing edges not in the cd_rs, error
                checkKeys (r,vs) =
                    let err_rs = filter (not . inDomain) vs
                    in  if (null err_rs)
                        then (r,vs)
                        else internalError ("schedMap not disjoint: " ++
                                            ppReadable (r, err_rs))
                checked_es =
                    let n = M.size smap
                    in if n < 4096
                       then [ checkKeys kv | kv <- es, inDomain (fst kv) ]
                       else let chunkSz = max 512 ((n + 15) `div` 16)
                                splitC [] = []
                                splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                                procChunk = map checkKeys . filter (inDomain . fst)
                            in concat (parMapNF procChunk (splitC es))
            in
                M.fromDistinctAscList checked_es
    in
        map extractCSI domains


-- ----------

{-
-- Example sched_graph from mkGCD
-- Note that the Sched nodes will eventually become RDY value methods,
-- but at this point those separate "methods" don't exist.
sched (mkGCD): [(Sched start, []),
 (Exec start, [Sched start, Exec result]),
 (Sched result, []),
 (Exec result, [Sched result]),
 (Sched RL_sub, [Sched start]),
 (Exec RL_sub, [Sched RL_sub]),
 (Sched RL_flip, [Sched start]),
 (Exec RL_flip, [Sched RL_flip])]
-}

-- Recursive function which merges the AScheduleInfos from
-- all the ABinModInfos in the design, according to the hierarchy,
-- to produce a CSIMap for all the module types in the design
-- Precomputed per-module-type child schedule cache so repeated instantiations
-- (e.g. 91x tiles, 161x links) do not rebuild reverse maps or re-filter methods.
data ChildSchedCache = ChildSchedCache {
    csc_rdy_map :: RdyMap,
    csc_meth_set :: S.Set AId,
    csc_sched_rule_edges :: [(SchedNode, [SchedNode])],
    csc_rev_sched_map :: SchedMap,
    csc_conflict_rule_edges :: [(AId, [AId])],
    csc_rev_conflict_map :: ConflictMap,
    csc_drdb_rule_edges :: [(AId, [AId])]
}

mkChildSchedCache :: ABinModInfo -> CombSchedInfo -> ChildSchedCache
mkChildSchedCache child_abi child_csi =
    let rdy_map = mkRdyMap child_abi
        child_apkg = abmi_apkg child_abi
        child_meth_set = S.fromList $ map aif_name (apkg_interface child_apkg)
        isMethId i = i `S.member` child_meth_set
        isMethSN sn = (getSchedNodeId sn) `S.member` child_meth_set

        child_smap = csi_sched_map child_csi
        -- Contract method nodes when building non-method rule edges so that
        -- transitive rule -> method -> rule constraints (e.g. Sched r -> unused_meth -> Exec r,
        -- or seg_A -> unused_meth -> seg_B after modular summarization) are preserved even
        -- when the parent module never calls that method.
        methNonMethPriors = M.fromList
            [ (m, stableOrdNub $ concatMap expandNonMeth (M.findWithDefault [] m child_smap))
            | m <- M.keys child_smap
            , isMethSN m
            ]
        expandNonMeth p
          | isMethSN p = M.findWithDefault [] p methNonMethPriors
          | otherwise  = [p]
        sched_rule_edges =
            [ (n, stableOrdNub $ concatMap expandNonMeth ns)
            | (n, ns) <- M.toList child_smap
            , not (isMethSN n)
            ]
        rev_sched_map = reverseSchedMap child_smap

        child_cs = csi_conflicts child_csi
        conflict_rule_edges =
            [ (n, filter (not . isMethId) ns)
            | (n, ns) <- M.toList child_cs
            , not (isMethId n)
            ]
        rev_conflict_map = reverseConflictMap child_cs

        child_drdb = csi_drdb child_csi
        drdb_rule_edges =
            [ (n, filter (not . isMethId) (S.toList ns))
            | (n, ns) <- M.toList child_drdb
            , not (isMethId n)
            ]
    in ChildSchedCache {
           csc_rdy_map = rdy_map,
           csc_meth_set = child_meth_set,
           csc_sched_rule_edges = sched_rule_edges,
           csc_rev_sched_map = rev_sched_map,
           csc_conflict_rule_edges = conflict_rule_edges,
           csc_rev_conflict_map = rev_conflict_map,
           csc_drdb_rule_edges = drdb_rule_edges
       }

isFFuncRRI :: RuleRelationInfo -> Bool
isFFuncRRI (RuleRelationInfo Nothing Nothing Nothing Nothing Nothing (Just CFFuncArbitraryChoice)) = True
isFFuncRRI _ = False

hasFFuncArbitraryChoice :: ABinModInfo -> Bool
hasFFuncArbitraryChoice abi =
    let (RuleRelationDB _ rrmap) = asi_rule_relation_db (abmi_aschedinfo abi)
    in any isFFuncRRI (M.elems rrmap)

type CSICacheMap = M.Map String (CombSchedInfo, ChildSchedCache)
type ModSegMap   = M.Map String [SimModSegment]
type ModTickMap  = M.Map String [SimModTick]

-- Per-clock-domain modular schedule summarization:
-- Partitions internal (non-method, non-clock-crossing) nodes of a module M
-- into convex equivalence classes keyed by (DomainId, afterBoundarySet, beforeBoundarySet).
-- Also collapses each clock domain's primitive ticks + reset ticks into a single
-- modular tick token per clock domain (MOD_M::step_tick_pos/neg/rst_<domIdx>()).
summarizeModuleCSI :: String -> ABinModInfo -> CombSchedInfo ->
                      Maybe (CombSchedInfo, [SimModSegment], [SimModTick])
summarizeModuleCSI modName abi csi =
    let apkg = abmi_apkg abi
        ifcs = apkg_interface apkg
        meth_set = S.fromList $ map aif_name ifcs
        vmeth_set = S.fromList [ aif_name i | i@(AIDef {}) <- ifcs ]
        dmap = csi_domain_info_map csi
        isUngatedClk c = aclock_gate c == aTrue
        all_ungated = all (\di -> all isUngatedClk (di_clocks di) &&
                                  all (\(_, nc) -> isUngatedClk nc) (di_clock_substs di))
                          (M.elems dmap)
        rule_to_dom = M.fromList [ (r, domId)
                                 | (domId, di) <- M.toList dmap
                                 , r <- di_rules di
                                 ]
        cc_rules = S.fromList $ concatMap di_clock_crossing_rules (M.elems dmap)
        smap0 = csi_sched_map csi
        raw_rrmap = csi_rule_rel_map csi
        local_drdb = csi_drdb csi
        dbg msg val = if useModularDebug then trace ("[MODULAR] " ++ modName ++ ": " ++ msg) val else val

        -- Strip purely arbitrary foreign-function ($display) tie-breaker edges between
        -- internal rules BEFORE computing (after, before) reachability so they cannot
        -- artificially glue unrelated segments into chains or false parent cycles.
        isFFuncPair (Exec r1) (Exec r2) =
            case M.lookup (r1, r2) raw_rrmap of
              Just rri | isFFuncRRI rri -> True
              _ -> case M.lookup (r2, r1) raw_rrmap of
                     Just rri | isFFuncRRI rri -> True
                     _ -> False
        isFFuncPair _ _ = False

        maxBoundary = 2048 :: Int
        maxPromoteIters = 6 :: Int

        trySummarize :: Int -> S.Set AId -> Maybe (CombSchedInfo, [SimModSegment], [SimModTick])
        trySummarize !iter promotedRules =
            let isInternalNode u =
                    let r = getSchedNodeId u
                    in not (r `S.member` meth_set) &&
                       not (r `S.member` cc_rules) &&
                       not (r `S.member` promotedRules) &&
                       M.member r rule_to_dom
                smap = if M.null raw_rrmap
                       then smap0
                       else M.mapWithKey
                              (\u ps ->
                                 if isInternalNode u
                                 then filter (\p -> not (isInternalNode p && isFFuncPair p u)) ps
                                 else ps)
                              smap0
                internal_count = length [ u | u <- M.keys smap, isInternalNode u ]
                boundary_count = M.size smap - internal_count
            in if internal_count < 2
               then dbg ("SKIP int<2 (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ", prom=" ++ show (S.size promotedRules) ++ ")") Nothing
               else if boundary_count > maxBoundary
               then dbg ("SKIP bnd>" ++ show maxBoundary ++ " (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ")") Nothing
               else
                 let sorted_nodes = sort $ M.keys smap
                     nodesToInt = M.fromList $ zip (map FSN sorted_nodes) ([0..] :: [Int])
                     getInt n = M.findWithDefault (internalError "summarizeModuleCSI.getInt") (FSN n) nodesToInt
                     intToNodes = M.fromList $ zip ([0..] :: [Int]) sorted_nodes
                     getNode i = M.findWithDefault (internalError "summarizeModuleCSI.getNode") i intToNodes
                     sched_graph_int = M.toList $ M.mapKeys getInt $ M.map (map getInt) smap
                 in case tsort sched_graph_int of
                      Left _ -> dbg ("SKIP tsort-cycle (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ")") Nothing
                      Right order_ints ->
                        let topo_order = map getNode order_ints
                            boundary_nodes = [ u | u <- topo_order, not (isInternalNode u) ]
                            bToIdx = M.fromList $ zip boundary_nodes ([0..] :: [Int])
                            rev_smap = reverseSchedMap smap

                            -- Forward pass: boundary nodes that must execute BEFORE u
                            afterMap = foldl' stepAfter M.empty topo_order
                              where
                                stepAfter m u =
                                    let ps = M.findWithDefault [] u smap
                                        addP acc p = case M.lookup p bToIdx of
                                                       Just bi -> IS.insert bi acc
                                                       Nothing -> IS.union (M.findWithDefault IS.empty p m) acc
                                        !s = foldl' addP IS.empty ps
                                    in M.insert u s m

                            -- Backward pass: boundary nodes that must execute AFTER u
                            beforeMap = foldl' stepBefore M.empty (reverse topo_order)
                              where
                                stepBefore m u =
                                    let ss = M.findWithDefault [] u rev_smap
                                        addS acc s = case M.lookup s bToIdx of
                                                       Just bi -> IS.insert bi acc
                                                       Nothing -> IS.union (M.findWithDefault IS.empty s m) acc
                                        !s = foldl' addS IS.empty ss
                                    in M.insert u s m

                            -- Group internal nodes by convex signature (domId, after, before),
                            -- preserving topological order within each segment.
                            addToSig (sigOrder, sigMap) u =
                                let domId = M.findWithDefault (internalError "summarizeModuleCSI.dom")
                                                              (getSchedNodeId u) rule_to_dom
                                    sig = (domId, M.findWithDefault IS.empty u afterMap,
                                                  M.findWithDefault IS.empty u beforeMap)
                                in case M.lookup sig sigMap of
                                     Nothing -> (sig : sigOrder, M.insert sig [u] sigMap)
                                     Just us -> (sigOrder, M.insert sig (u : us) sigMap)

                            (revSigOrder, sigMapRev) =
                                foldl' addToSig ([], M.empty) [ u | u <- topo_order, isInternalNode u ]
                            sigOrder = reverse revSigOrder
                            indexedSegs =
                                [ (idx, domId, reverse (M.findWithDefault [] sig sigMapRev))
                                | (idx, sig@(domId, _, _)) <- zip ([0..] :: [Int]) sigOrder
                                ]
                            segSigsByIdx = M.fromList
                                [ (idx, (aft, bef))
                                | (idx, (_, aft, bef)) <- zip ([0..] :: [Int]) sigOrder
                                ]
                        in if length indexedSegs >= internal_count
                           then dbg ("SKIP no-compression (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ", segs=" ++ show (length indexedSegs) ++ ")") Nothing
                           else
                             let nodeToSeg = M.fromList
                                     [ (u, Exec (mkModSegId idx))
                                     | (idx, _, us) <- indexedSegs
                                     , u <- us
                                     ]
                                 mapPrior p = M.findWithDefault p p nodeToSeg

                                 -- Summary schedule graph: boundary nodes + Exec (__BSC_MOD_SEG_k)
                                 boundary_edges =
                                     [ (b, stableOrdNub [ mapPrior p | p <- M.findWithDefault [] b smap ])
                                     | b <- boundary_nodes
                                     ]
                                 seg_edges =
                                     [ let sNode = Exec (mkModSegId idx)
                                           ps = stableOrdNub
                                                  [ p'
                                                  | u <- us
                                                  , p <- M.findWithDefault [] u smap
                                                  , let p' = mapPrior p
                                                  , p' /= sNode
                                                  ]
                                       in (sNode, ps)
                                     | (idx, _, us) <- indexedSegs
                                     ]
                                 sum_smap = M.fromList (boundary_edges ++ seg_edges)

                                 -- Order segments according to sum_smap so ME inhibitors reflect
                                 -- the exact runtime execution order of segments!
                                 segNodesByIdx = M.fromList [ (idx, us) | (idx, _, us) <- indexedSegs ]
                                 sum_sorted = sort $ M.keys sum_smap
                                 sumN2I = M.fromList $ zip (map FSN sum_sorted) ([0..] :: [Int])
                                 sumI2N = M.fromList $ zip ([0..] :: [Int]) sum_sorted
                                 sum_graph_int = M.toList $ M.mapKeys (\n -> M.findWithDefault 0 (FSN n) sumN2I)
                                                          $ M.map (map (\n -> M.findWithDefault 0 (FSN n) sumN2I)) sum_smap
                                 sum_topo = case tsort sum_graph_int of
                                              Right is -> map (\i -> M.findWithDefault (internalError "sum_topo") i sumI2N) is
                                              Left _   -> sum_sorted
                                 expandSumNode u@(Exec aid) =
                                     case parseModSegId aid of
                                       Just idx -> M.findWithDefault [] idx segNodesByIdx
                                       Nothing  -> [u]
                                 expandSumNode u = [u]
                                 seg_exec_order = concatMap expandSumNode sum_topo

                                 -- Local ME inhibitors across M's actual segment execution order,
                                 -- plus exact node positions so BOTH directions of every mutually-exclusive
                                 -- pair (Exec r1 < Sched r2 AND Sched r2 < Exec r1) are preserved in
                                 -- sum_smap_final (preventing parent modules from reordering Exec r1
                                 -- before Sched r2 when Sched r2 has no !WILL_FIRE_r1 inhibitor!).
                                 (_, revInhibs) = foldl' stepME (S.empty, []) seg_exec_order
                                   where
                                     stepME (seen, res) (Exec r) =
                                         if r `S.member` vmeth_set
                                         then (seen, res)
                                         else (S.insert r seen, res)
                                     stepME (seen, res) (Sched r) =
                                         case M.lookup r local_drdb of
                                           Nothing -> (seen, res)
                                           Just dset ->
                                             let inh = S.intersection dset seen
                                             in if S.null inh
                                                then (seen, res)
                                                else (seen, (r, S.toList inh) : res)
                                 all_me_inhibs = M.fromList (reverse revInhibs)

                                 (execPos, schedPos) =
                                     foldl' (\(ep, sp) (i, u) ->
                                               case u of
                                                 Exec r  -> (M.insert r i ep, sp)
                                                 Sched r -> (ep, M.insert r i sp))
                                            (M.empty, M.empty)
                                            (zip ([0..] :: [Int]) seg_exec_order)

                                 -- Key by full SchedNode (Sched r and Exec r may live in different segments!)
                                 nodeToSegIdx = M.fromList
                                     [ (u, idx)
                                     | (idx, _, us) <- indexedSegs
                                     , u <- us
                                     ]
                                 isSafeMEEdge src_idx dst_idx =
                                     case (M.lookup src_idx segSigsByIdx, M.lookup dst_idx segSigsByIdx) of
                                       (Just (aftS, befS), Just (aftD, befD)) ->
                                           IS.isSubsetOf aftS aftD && IS.isSubsetOf befD befS
                                       _ -> False
                                 (crossSegMEPairs, badMEPromoteList) =
                                     foldl' checkDRDB ([], []) (M.toList local_drdb)
                                   where
                                     checkDRDB acc (r2, dset) =
                                         case M.lookup r2 schedPos of
                                           Nothing -> acc
                                           Just pos2 ->
                                             S.foldl' (checkPair r2 pos2) acc dset
                                     checkPair r2 pos2 acc@(pairs, bads) r1
                                       | r1 `S.member` vmeth_set = acc
                                       | otherwise =
                                           case M.lookup r1 execPos of
                                             Nothing -> acc
                                             Just pos1 ->
                                               case (M.lookup (Exec r1) nodeToSegIdx, M.lookup (Sched r2) nodeToSegIdx) of
                                                 (Just a_idx, Just b_idx)
                                                   | a_idx == b_idx -> acc
                                                   | pos1 < pos2 ->
                                                       if isSafeMEEdge a_idx b_idx
                                                       then ((a_idx, b_idx) : pairs, bads)
                                                       else (pairs, r1 : r2 : bads)
                                                   | otherwise ->
                                                       if isSafeMEEdge b_idx a_idx
                                                       then ((b_idx, a_idx) : pairs, bads)
                                                       else (pairs, r1 : r2 : bads)
                                                 (Nothing, Just b_idx) ->
                                                   case (M.lookup (Exec r1) bToIdx, M.lookup b_idx segSigsByIdx) of
                                                     (Just bi, Just (aftB, befB)) ->
                                                       let ok = if pos1 < pos2
                                                                then bi `IS.member` aftB
                                                                else bi `IS.member` befB
                                                       in if ok then acc else (pairs, r2 : bads)
                                                     _ -> (pairs, r2 : bads)
                                                 (Just a_idx, Nothing) ->
                                                   if pos1 < pos2
                                                   then (pairs, r1 : bads)
                                                   else case (M.lookup (Sched r2) bToIdx, M.lookup a_idx segSigsByIdx) of
                                                          (Just bi, Just (aftA, _)) | bi `IS.member` aftA -> acc
                                                          _ -> (pairs, r1 : bads)
                                                 (Nothing, Nothing) -> acc

                                 toPromote = S.fromList
                                     [ r
                                     | r <- badMEPromoteList
                                     , not (r `S.member` meth_set)
                                     , not (r `S.member` cc_rules)
                                     ]
                                 newPromoted = S.union promotedRules toPromote
                             in if not (S.null toPromote)
                                then if iter < maxPromoteIters && S.size newPromoted > S.size promotedRules
                                     then trySummarize (iter + 1) newPromoted
                                     else dbg ("SKIP unsafe-ME (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ", segs=" ++ show (length indexedSegs) ++ ", badME=" ++ show (S.size toPromote) ++ "/" ++ show (length crossSegMEPairs) ++ ", prom=" ++ show (S.size promotedRules) ++ ")") Nothing
                                else
                                  let me_priors_by_seg =
                                          foldl' (\m (src_idx, dst_idx) ->
                                                    M.insertWith (++) (Exec (mkModSegId dst_idx)) [Exec (mkModSegId src_idx)] m)
                                                 M.empty crossSegMEPairs
                                      sum_smap_final = M.unionWith (\a b -> stableOrdNub (a ++ b)) me_priors_by_seg sum_smap

                                      segs =
                                          [ let seg_rids = S.fromList [ r | Sched r <- us ]
                                                seg_inhibs = M.filterWithKey (\k _ -> k `S.member` seg_rids) all_me_inhibs
                                            in SimModSegment {
                                                   sms_mod_name    = modName,
                                                   sms_seg_idx     = idx,
                                                   sms_seg_id      = mkModSegId idx,
                                                   sms_domain_id   = domId,
                                                   sms_nodes       = us,
                                                   sms_me_inhibits = seg_inhibs,
                                                   sms_meth_set    = meth_set
                                               }
                                          | (idx, domId, us) <- indexedSegs
                                          ]

                                      isBoundaryRuleId r =
                                          (r `S.member` meth_set) ||
                                          (r `S.member` cc_rules) ||
                                          (r `S.member` promotedRules)

                                      -- Only boundary-to-boundary conflicts remain visible to parent
                                      sum_conflicts =
                                          M.fromList
                                            [ (r, filter isBoundaryRuleId bs)
                                            | (r, bs) <- M.toList (csi_conflicts csi)
                                            , isBoundaryRuleId r
                                            ]

                                      -- Only boundary-to-boundary disjointness remains visible to parent
                                      sum_drdb =
                                          M.fromList
                                            [ (r, S.filter isBoundaryRuleId ds)
                                            | (r, ds) <- M.toList local_drdb
                                            , isBoundaryRuleId r
                                            ]

                                      -- Only boundary-to-boundary rule relations remain (internal FFunc edges were
                                      -- already stripped from smap before segmentation).
                                      sum_rrmap =
                                          M.filterWithKey (\(r1, r2) _ -> isBoundaryRuleId r1 && isBoundaryRuleId r2)
                                                          raw_rrmap

                                      -- Update each clock domain's di_rules, di_prims, and di_prim_resets
                                      segsByDom = foldl' (\m (idx, domId, _) ->
                                                            M.insertWith (++) domId [mkModSegId idx] m)
                                                         M.empty (reverse indexedSegs)
                                      indexedDoms = zip ([0..] :: [Int]) (M.toList dmap)
                                      (sum_dmap_list, mod_ticks_rev) =
                                          foldl' (\(dacc, tacc) (domIdx, (domId, di)) ->
                                                    let domSegs = M.findWithDefault [] domId segsByDom
                                                        keptBoundary = filter (\r -> r `S.member` cc_rules || r `S.member` promotedRules)
                                                                              (di_rules di)
                                                        prims0  = di_prims di
                                                        rsts0   = di_prim_resets di
                                                        -- Collapse domain ticks into a single modular tick token
                                                        -- when there is at least one clock in the domain and
                                                        -- at least one primitive tick or reset tick.
                                                        (prims', rsts', tacc') =
                                                            case (di_clocks di, null prims0 && null rsts0) of
                                                              (clk0:_, False) ->
                                                                let tid = mkModTickId domIdx
                                                                    tok_prim = [(emptyId, (tid, clk0))]
                                                                    tok_rst  = if null rsts0 then [] else [(emptyId, tid)]
                                                                    mt = SimModTick { smt_mod_name    = modName
                                                                                    , smt_dom_idx     = domIdx
                                                                                    , smt_prims       = prims0
                                                                                    , smt_prim_resets = rsts0
                                                                                    }
                                                                in (tok_prim, tok_rst, mt : tacc)
                                                              _ -> (prims0, rsts0, tacc)
                                                        di' = di { di_rules       = domSegs ++ keptBoundary
                                                                 , di_prims       = prims'
                                                                 , di_prim_resets = rsts'
                                                                 }
                                                    in ((domId, di') : dacc, tacc'))
                                                 ([], []) indexedDoms
                                      sum_dmap = M.fromList sum_dmap_list
                                      mod_ticks = reverse mod_ticks_rev

                                      sum_csi = CombSchedInfo {
                                                    csi_conflicts = sum_conflicts,
                                                    csi_drdb = sum_drdb,
                                                    csi_sched_map = sum_smap_final,
                                                    csi_rule_rel_map = sum_rrmap,
                                                    csi_domain_info_map = sum_dmap
                                                }
                                  in dbg ("OK (int=" ++ show internal_count ++ ", bnd=" ++ show boundary_count ++ ", segs=" ++ show (length indexedSegs) ++ ", prom=" ++ show (S.size promotedRules) ++ ")") $
                                     Just (sum_csi, segs, mod_ticks)
    in if not all_ungated
       then dbg "SKIP gated-clocks" Nothing
       else trySummarize 0 S.empty

-- Level-by-level bottom-up parallel schedule combination across the module hierarchy DAG.
-- Modules at the same DAG height have disjoint subtrees (all their children have strictly
-- lower height and are already in smap), so they can be combined and summarized in parallel.
combineOneModule :: Bool -> String ->
                    M.Map String ABinModInfo -> S.Set String -> Bool ->
                    HierMap -> ParentUseModMap -> CSICacheMap ->
                    String ->
                    (String, (CombSchedInfo, ChildSchedCache), Maybe [SimModSegment], Maybe [SimModTick])
combineOneModule use_modular topmod abi_map prim_set has_any_ffunc hiermap pu_map smap curmod =
    let use_map = findParentUseMap pu_map curmod
        curmod_abi = getABIMap curmod abi_map
        (dom_id_map, curmod_csi) = makeCSIForModule has_any_ffunc curmod_abi
        curmod_own_nodes = S.fromList (M.keys (csi_sched_map curmod_csi))
        avi_map =
            let curmod_avis = apkg_state_instances (abmi_apkg curmod_abi)
            in  M.fromList $
                    map (\i -> (getIdString (avi_vname i), i)) curmod_avis
        getAVInst s =
            case (M.lookup s avi_map) of
                Just avi -> avi
                Nothing -> internalError ("SimExpand.getAVInst: " ++
                                          "cannot find " ++ s)
        finalizeCSI csi0 =
            if use_modular && curmod /= topmod
            then case summarizeModuleCSI curmod curmod_abi csi0 of
                   Just (sum_csi, segs, ticks) ->
                     let !cache = mkChildSchedCache curmod_abi sum_csi
                         mt = if null ticks then Nothing else Just ticks
                     in (curmod, (sum_csi, cache), Just segs, mt)
                   Nothing ->
                     let !cache = mkChildSchedCache curmod_abi csi0
                     in (curmod, (csi0, cache), Nothing, Nothing)
            else
              let !cache = mkChildSchedCache curmod_abi csi0
              in (curmod, (csi0, cache), Nothing, Nothing)
        combined_csi =
            case (M.lookup curmod hiermap) of
              Nothing -> internalError ("combineSchedInfos: " ++ curmod)
              Just ([], _) -> curmod_csi
              Just (insts, _) ->
                let foldfunc !p_csi (inst, mod) =
                      if (mod `S.member` prim_set)
                      then combinePrimClocks dom_id_map p_csi inst (getAVInst inst) mod
                      else
                        let s_abi = getABIMap mod abi_map
                            (s_csi, s_cache) = case (M.lookup mod smap) of
                                        Just x -> x
                                        Nothing -> internalError ("s_csi: " ++ mod)
                        in combineCombSchedInfo use_map curmod_own_nodes dom_id_map
                                                curmod_abi p_csi
                                                inst (getAVInst inst)
                                                s_abi s_csi s_cache
                in foldl' foldfunc curmod_csi (reverse insts)
    in finalizeCSI combined_csi

combineSchedInfosPar :: Bool -> String ->
                        M.Map String ABinModInfo -> S.Set String -> Bool ->
                        HierMap -> ParentUseModMap ->
                        IO (CSICacheMap, ModSegMap, ModTickMap)
combineSchedInfosPar use_modular topmod abi_map prim_set has_any_ffunc hiermap pu_map = do
    -- Compute DAG height for every reachable non-primitive module
    let computeHeights m hm =
            if M.member m hm
            then hm
            else case M.lookup m hiermap of
                   Nothing -> internalError ("combineSchedInfosPar: " ++ m)
                   Just (insts, _) ->
                     let children = [ c | (_, c) <- insts, not (c `S.member` prim_set) ]
                         hm1 = foldl' (\acc c -> computeHeights c acc) hm children
                         h = if null children
                             then (0 :: Int)
                             else 1 + maximum [ M.findWithDefault 0 c hm1 | c <- children ]
                     in M.insert m h hm1
        heightMap = computeHeights topmod M.empty
        levelsMap = M.fromListWith (++) [ (h, [m]) | (m, h) <- M.toList heightMap ]
        modWeight m = case M.lookup m abi_map of
                        Just abi -> let ap = abmi_apkg abi
                                    in length (apkg_rules ap) * 4 + length (apkg_local_defs ap)
                        Nothing  -> 0
        levels = [ (h, sortOn (negate . modWeight) (sort ms)) | (h, ms) <- M.toAscList levelsMap ]
        runLevel (!smap, !segmap, !tickmap) (_, mods) = do
            let evalMod curmod = do
                    let !res@(_, (csi_f, cache_f), msegs, mticks) =
                            combineOneModule use_modular topmod abi_map prim_set
                                             has_any_ffunc hiermap pu_map smap curmod
                    _ <- evaluate (M.size (csi_sched_map csi_f) +
                                   M.size (csi_conflicts csi_f) +
                                   M.size (csi_drdb csi_f) +
                                   M.size (csc_rev_sched_map cache_f) +
                                   maybe 0 length msegs +
                                   maybe 0 length mticks)
                    return res
            results <- parMapIO evalMod mods
            let ins (!sm, !sgm, !tm) (m, val, msegs, mticks) =
                    let !sm'  = M.insert m val sm
                        !sgm' = case msegs of
                                  Just s  -> M.insert m s sgm
                                  Nothing -> sgm
                        !tm'  = case mticks of
                                  Just t  -> M.insert m t tm
                                  Nothing -> tm
                    in (sm', sgm', tm')
            return $! foldl' ins (smap, segmap, tickmap) results
    foldM runLevel (M.empty, M.empty, M.empty) levels


-- Given a module ABI, construct the initial CSI for the module,
-- from its schedule and package.
makeCSIForModule :: Bool -> ABinModInfo -> (DomainIdMap, CombSchedInfo)
makeCSIForModule has_any_ffunc curmod_abi =
    let
        curmod_aschedinfo = abmi_aschedinfo curmod_abi

        curmod_graph = asi_sched_graph curmod_aschedinfo
        curmod_sched_map = M.fromList curmod_graph

        curmod_conflicts =
            case (asi_schedule curmod_aschedinfo) of
                (ASchedule [ASchedEsposito cs] _) -> M.fromList cs
                x -> internalError ("curmod_conflicts: " ++ ppReadable x)

        curmod_drdb = exclRulesDBToDisjRulesDB $
                          asi_exclusive_rules_db curmod_aschedinfo

        curmod_apkg    = abmi_apkg            curmod_abi
        curmod_iface   = apkg_interface       curmod_apkg
        curmod_meth_set = S.fromList $ map aif_name curmod_iface

        curmod_rule_rel_map =
            if not has_any_ffunc
            then M.empty
            else let (RuleRelationDB _ raw_rrmap) = asi_rule_relation_db curmod_aschedinfo
                     keepEntry (i1, i2) rri =
                         isFFuncRRI rri || (i1 `S.member` curmod_meth_set && i2 `S.member` curmod_meth_set)
                 in M.filterWithKey keepEntry raw_rrmap

        curmod_domains = apkg_clock_domains   curmod_apkg
        curmod_rules   = apkg_rules           curmod_apkg
        curmod_insts   = apkg_state_instances curmod_apkg
        (curmod_dom_id_map, curmod_dmap) =
            makeDomainMaps curmod_domains curmod_rules
                curmod_insts curmod_iface

        csi = CombSchedInfo {
                  csi_conflicts = curmod_conflicts,
                  csi_drdb = curmod_drdb,
                  csi_sched_map = curmod_sched_map,
                  csi_rule_rel_map = curmod_rule_rel_map,
                  csi_domain_info_map = curmod_dmap
              }
    in
        (curmod_dom_id_map, csi)


-- ----------

-- Function to merge one submodule's CombSchedInfo into its parent's info.
-- This will be folded across all the submodule instances in a parent mod.
combineCombSchedInfo :: ParentUseMap -> S.Set SchedNode -> DomainIdMap ->
                        ABinModInfo -> CombSchedInfo ->
                        String -> AVInst ->
                        ABinModInfo -> CombSchedInfo -> ChildSchedCache ->
                        CombSchedInfo
combineCombSchedInfo use_map curmod_own_nodes domain_id_map parent_abi parent_csi
                     inst avinst child_abi child_csi child_cache =
    -- for each node of parent that references a method of the submod,
    -- add an edge from the parent node to all places pointed to from
    -- the Sched node for calls to RDY methods and Exec node for calls
    -- the actual non-RDY methods.
    let
        rdy_map = csc_rdy_map child_cache
        child_meth_set = csc_meth_set child_cache

        -- O(1) lookup of only the parent rules/methods that actually use `inst`!
        parent_uses = findInstUses use_map rdy_map curmod_own_nodes inst

        -- combine each part of the CSI
        comb_sched_map = combineSchedMap inst parent_uses
                             child_cache
                             (csi_sched_map parent_csi)
                             (csi_sched_map child_csi)
        comb_conflicts = combineSchedConflicts inst parent_uses
                             child_cache
                             (csi_conflicts parent_csi)
        comb_drdb = combineSchedDRDB inst parent_uses
                        child_cache
                        (csi_drdb parent_csi)
                        (csi_drdb child_csi)
        comb_rule_rel_db = combineSchedRuleRelDB inst parent_uses
                               child_meth_set
                               (csi_rule_rel_map parent_csi)
                               (csi_rule_rel_map child_csi)
        comb_domain_info_map =
            combineDomainInfoMap inst avinst
                                 domain_id_map
                                 (csi_domain_info_map parent_csi)
                                 (csi_domain_info_map child_csi)
    in
        CombSchedInfo {
            csi_conflicts = comb_conflicts,
            csi_drdb = comb_drdb,
            csi_sched_map = comb_sched_map,
            csi_rule_rel_map = comb_rule_rel_db,
            csi_domain_info_map = comb_domain_info_map
        }


-- Function to merge one submodule's CombSchedInfo into its parent's info.
-- This will be folded across all the submodule instances in a parent mod.
combinePrimClocks :: DomainIdMap -> CombSchedInfo -> String -> AVInst ->
                     String -> CombSchedInfo
combinePrimClocks domain_id_map parent_csi inst avinst mod =
    let
        -- combine the domain info for the primitive
        comb_domain_info_map =
          case (getPrimDomainInfo avinst mod) of
            (Just (new_avinst, prim_domains, prim_output_clks)) ->
              combineDomainInfoMap inst new_avinst
                                   domain_id_map
                                   (csi_domain_info_map parent_csi)
                                   (snd (makeDomainMaps prim_domains
                                                        [] -- no rules
                                                        [] -- no subinstances
                                                        prim_output_clks))

            Nothing ->  -- nothing to add, so pass parent through
              csi_domain_info_map parent_csi
    in parent_csi { csi_domain_info_map = comb_domain_info_map }

-- ----------

-- Functions to merge the individual fields of the CombSchedInfo for
-- a submodule into its parent module's CombSchedInfo.


combineDomainInfoMap :: String -> AVInst ->
                        DomainIdMap -> DomainInfoMap -> DomainInfoMap ->
                        DomainInfoMap
combineDomainInfoMap inst avinst
                     parent_id_map parent_info_map child_info_map =
    let
        -- - remove the nodes for methods
        --   (calling rules in parent module will have the appropriate domain)
        -- - qualify rule names in the child module
        -- - substitute the child's domain names for their names from the
        --   parent module (for clocks coming from the parent)
        -- - XXX substitute parent's domain names for names from the child
        --   XXX module (for clocks coming from the child)

        child_edges = M.toList child_info_map
        -- there are no methods in the domain info (we only added rules)
        child_rule_edges = child_edges

        -- qualify the domain info
        qual_child_edges =
            let qualifyEdge (d, di) = (qualifyChildDomainId inst d,
                                       qualifyChildDomainInfo inst di)
            in  map qualifyEdge child_rule_edges

        -- Make a map from the input clocks of the child module
        -- to the domain it is connected to in the parent module
        -- (and the gate of the particular clock in that domain).
        -- The value is Nothing if the input is noClock, and the
        -- child domain should therefore be removed.
        input_clock_substs :: [(AClock, Maybe (DomainId, AClock))]
        input_clock_substs =
            let vmi = avi_vmi avinst
                mkInputAClock osc mgate =
                    let osc_expr = ASPort aTBool (vName_to_id osc)
                        gate_expr =
                            case (mgate) of
                                Nothing -> aTrue
                                Just gate -> ASPort aTBool (vName_to_id gate)
                    in  AClock osc_expr gate_expr
                -- substitute the input argument with substs so far
                substArgClk dom_id aclk =
                    let dinfo = findDomainInfo parent_info_map dom_id
                    in  applyClockSubst (di_clock_substs dinfo) aclk
            in
            [ (qual_child_aclk, maybe_domain)
                | (ClockArg child_clk_id, clk_expr) <- getInstArgs avinst,
                  -- this filters out clocks which aren't connected
                  (osc, mgate) <- maybeToList $
                                      lookupInputClockWires child_clk_id vmi,
                  let qual_child_aclk = qualifyChildAClock inst $
                                            mkInputAClock osc mgate,
                  let aclk = getClkFromAExpr clk_expr,
                  let maybe_domain =
                          if (isNoClock aclk)
                          then Nothing
                          else let dom_id = findDomainId parent_id_map aclk
                                   aclk' = substArgClk dom_id aclk
                               in  Just (dom_id, aclk')
            ]

        -- pairs domains in the parent module with child output clocks
        output_clock_substs :: [(DomainId, (AId, AClock))]
        output_clock_substs =
            let
                child_id = avi_vname avinst
                out_clocks = getOutputClockWires avinst
                mkAClock clk_id osc_wire Nothing =
                    AClock (ASPort (ATBit 1) osc_wire)
                           (aSBool True)
                mkAClock clk_id osc_wire (Just gate_wire) =
                    AClock (ASPort (ATBit 1) osc_wire)
                           (AMGate (ATBit 1) child_id clk_id)
                pairWithParentDomain (clk_id, clk_info, maybe_gate_info) =
                    let aclk = mkAClock clk_id clk_info maybe_gate_info
                    in  case (findMaybeDomainId parent_id_map aclk) of
                            Nothing -> Nothing
                            Just dom_id -> Just (dom_id, (clk_id, aclk))
            in
                mapMaybe pairWithParentDomain out_clocks

        -- pair a child output clock name with the parent domain and
        -- the aclk as seen by the parent
        --   if an output clock couldn't be found in the parent domain,
        --   then it will not be in this list (but that's OK, because it
        --   either means that the output is unused or that it is defined
        --   from an input clock which is noClock)
        parent_outclk_map :: [(AId, (DomainId, AClock))]
        parent_outclk_map =
            [ (clk_id, (dom_id, aclk))
                | (dom_id, (clk_id, aclk)) <- output_clock_substs ]

        -- ----------

        -- Now we do two things:
        -- For each child domain,
        --   * if the domain has an input clock, then change the domain Id
        --     to the parent Id, and subst the parent clock/gate in the info
        --   * else if the domain has an output clock, then change the
        --     domain Id to the parent Id (if it's both an input and output,
        --     then the first case will handle it)
        --   * otherwise, do nothing
        -- For each parent domain,
        --   * if the domain includes an output clock, then substitute any
        --     references to the clock/gate in the info with the clock used
        --     in the child to define the output clock
        --     (do this for each output clock in the domain)
        --     (if the expression is noClock ... subst appropriately?)
        --     * output clocks which are input clocks need to be properly
        --       handled in the parent domain:  the substitution in the
        --       parent should use the value connected to the input and
        --       if the input is noClock, then ... such uses should be
        --       removed?  or the domain won't exist anyway in the parent?
        --   * otherwise, do nothing

        -- Then the new child edges are added to the updated parent map
        -- (any child edges which have been renamed to have parent domain
        -- names will have their info merged with the existing parent info).

        -- ----------

        -- find if a child AClock is an input clock
        -- and return the parent domain (Nothing if the argument was noClock)
        findInputClockInfo :: AClock ->
                              Maybe (AClock, Maybe (DomainId, AClock))
        findInputClockInfo aclk =
            lookup aclk input_clock_substs >>=
            \v -> Just (aclk, v)

        -- find if a child AClock is an output clock
        -- and return the parent domain
        findOutputClockInfo :: AId -> Maybe (DomainId, AClock)
        findOutputClockInfo clk_id = lookup clk_id parent_outclk_map

        -- function to see if any clocks in the given child domain are
        -- input clocks and, if so, what parent domain they belong to
        findInputParentDomain :: DomainInfo ->
                                 [(AClock, Maybe (DomainId, AClock))]
        findInputParentDomain child_dom_info =
            let child_clks = di_clocks child_dom_info
            in mapMaybe findInputClockInfo child_clks

        -- function to see if any clocks in the given child domain are
        -- output clocks and, if so, what parent domain they belong to
        findOutputParentDomain :: DomainInfo -> Maybe DomainId
        findOutputParentDomain child_dom_info =
            let child_outclks = map fst $ di_output_clocks child_dom_info
                parent_domains :: [DomainId]
                parent_domains =
                    nub $ map fst $ mapMaybe findOutputClockInfo child_outclks
            in  case (parent_domains) of
                  -- no output clock in this domain
                  [] -> Nothing
                  -- one output domain
                  [d] -> Just d
                  -- multiple output domains should not be possible?
                  ds -> internalError
                            ("combineDomainInfoMap: " ++
                             "output clocks in same domain in the child " ++
                             "but different domains in the parent")

        -- substitute for clocks coming from the parent
        -- (domains which are connected to noClock are removed)
        subst_qual_child_edges =
            let
                -- for child domains which contains clocks coming from the
                -- parent, replace the child domain id with the parent's
                -- domain id (so that this DomainInfo is added to the
                -- existing entry for that domain)
                substDomain :: (DomainId, DomainInfo) ->
                               Maybe (DomainId, DomainInfo)
                substDomain edge@(child_dom_id, child_dom_info) =
                    case (findInputParentDomain child_dom_info) of
                        [] ->
                            case (findOutputParentDomain child_dom_info) of
                                Nothing ->
                                    -- no change
                                    Just edge
                                Just parent_dom_id ->
                                    -- same info, but add to the parent domain
                                    Just (parent_dom_id, child_dom_info)
                        ds | any (\(_,md) -> isNothing md) ds ->
                            -- remove this clock
                            Nothing
                        ds ->
                            -- substitute each (child,parent) clock pair
                            -- to create the new domain info
                            let parent_dom_id =
                                  case ds of
                                     ((_, Just (i,_)):_) -> i
                                     _ -> internalError "combineDomainInfoMap substDomain"
                                ps = [ (c,p) | (c, Just(_,p)) <- ds ]
                                sub dom_info (child_clk,parent_clk) =
                                    substInputClockInDomainInfo child_clk
                                                                parent_clk
                                                                dom_info
                                new_dom_info = foldl sub child_dom_info ps
                            in Just (parent_dom_id, new_dom_info)
            in
                catMaybes $ map substDomain qual_child_edges

        -- pair a child output clock name with the aclk as seen by the child
        -- (uses the substituted child edges, to account for input clocks
        -- which are used by output clocks; if the input clock was noClock,
        -- then the clk_id won't be found in this map, so assume noClock
        -- if not found)
        child_outclk_map :: [(AId, AClock)]
        child_outclk_map =
            concatMap (di_output_clocks . snd) subst_qual_child_edges

        -- update the parent map, with any output clocks
        subst_parent_info_map =
            let
                -- returns Nothing if the info is not to be changed
                -- and otherwise returns Just the updated info
                substDomain :: (DomainId, DomainInfo) ->
                               Maybe (DomainId, DomainInfo)
                substDomain edge@(parent_dom_id, parent_dom_info) =
                    case (lookup parent_dom_id output_clock_substs) of
                        Nothing -> Nothing
                        Just (clk_id, aclk_in_parent) ->
                          case (lookup clk_id child_outclk_map) of
                            Just aclk_in_child ->
                              Just $
                               (parent_dom_id,
                                substOutputClockInDomainInfo
                                  aclk_in_parent aclk_in_child parent_dom_info)
                            Nothing ->
                              -- the domain is empty, so substitute noClock
                              Just $
                               (parent_dom_id,
                                substOutputClockInDomainInfo
                                  aclk_in_parent noClock parent_dom_info)

                -- get the changed edges
                changed_edges =
                    catMaybes $ map substDomain (M.toList parent_info_map)
            in
                -- update the parent map
                -- (taking advantage of the fact that "add" overwrites)
                (M.fromList changed_edges) `M.union` parent_info_map

        -- ----------

        -- remove output clocks from the child edges before joining
        -- to the parent, since they are not outputs of the parent
        subst_qual_child_edges_no_outclks =
            let rmOutClks dinfo = dinfo { di_output_clocks = [] }
            in  mapSnd rmOutClks subst_qual_child_edges

        subst_child_info_map = M.fromListWith joinDomainInfo subst_qual_child_edges_no_outclks
        combinedInfo = M.unionWith joinDomainInfo subst_child_info_map subst_parent_info_map
    in  combinedInfo


combineSchedDRDB :: String -> [(SchedNode,[SchedNode])] -> ChildSchedCache ->
                    DisjointRulesDB -> DisjointRulesDB ->
                    DisjointRulesDB
combineSchedDRDB inst parent_use_map child_cache parent_map child_map =
    let
        child_meth_set = csc_meth_set child_cache
        isMethId i = i `S.member` child_meth_set
        !instFS = mkFString inst
        qualId = qualifyChildIdFS instFS inst
        -- qualify the cached non-method edges
        qual_child_edges = mapSnd S.fromList $
                               qualifyChildDRDBGraphFS instFS inst (csc_drdb_rule_edges child_cache)
        start_comb_map = (M.fromList qual_child_edges) `M.union` parent_map

        -- combine sched and exec nodes of parent rules and
        -- remove uses of sched node (RDY signals) and flatten to just AId
        flat_use_map =
            let insEdge m (snode, ns) =
                    let exs = S.fromList $ map getSchedNodeId (filter (not . isSchedNode) ns)
                    in if S.null exs
                       then m
                       else M.insertWith S.union (getSchedNodeId snode) exs m
            in  foldl' insEdge M.empty parent_use_map

        -- reverse use map: child methId -> set of parent ruleIds
        rev_flat_use_map =
            M.foldlWithKey'
                (\rm pId meths ->
                    S.foldl' (\rm' m -> M.insertWith S.union m (S.singleton pId) rm') rm meths)
                M.empty flat_use_map

        findDisjointChildRules :: AId -> [AId]
        findDisjointChildRules methId =
            case (M.lookup methId child_map) of
                Nothing -> []
                Just nset -> filter (not . isMethId) (S.toList nset)

        findDisjointParentRules :: AId -> [AId]
        findDisjointParentRules methId =
            case (M.lookup methId child_map) of
                Nothing -> []
                Just nset ->
                    let meths = filter isMethId (S.toList nset)
                        lookupMeth m = M.findWithDefault S.empty m rev_flat_use_map
                    in  S.toList $ foldl' S.union S.empty (map lookupMeth meths)

        handleParentNode :: DisjointRulesDB -> (AId, S.Set AId) -> DisjointRulesDB
        handleParentNode dmap0 (parentId, uses) =
            let handleUse :: DisjointRulesDB -> AId -> DisjointRulesDB
                handleUse dmap useId =
                    let child_disjoints = map qualId (findDisjointChildRules useId)
                        parent_disjoints = findDisjointParentRules useId
                        disjoints = child_disjoints ++ parent_disjoints
                    in if null disjoints
                       then dmap
                       else let !dset = S.fromList disjoints
                                !pSing = S.singleton parentId
                                dmap1 = M.insertWith S.union parentId dset dmap
                            in  foldl' (\m d -> M.insertWith S.union d pSing m) dmap1 disjoints
            in  S.foldl' handleUse dmap0 uses
    in
        if M.null flat_use_map
        then start_comb_map
        else foldl' handleParentNode start_comb_map (M.toList flat_use_map)


combineSchedRuleRelDB :: String -> [(SchedNode,[SchedNode])] -> S.Set AId ->
                         RuleRelationMap -> RuleRelationMap ->
                         RuleRelationMap
combineSchedRuleRelDB inst parent_use_map child_meth_set parent_map child_map
    | M.null child_map = parent_map
    | otherwise =
    let
        isMethId i = i `S.member` child_meth_set

        -- combine sched and exec nodes of parent rules and
        -- remove uses of sched node (RDY signals) and flatten to just AId
        flat_use_map =
            let insEdge m (snode, ns) =
                    let exs = S.fromList $ map getSchedNodeId (filter (not . isSchedNode) ns)
                    in if S.null exs
                       then m
                       else M.insertWith S.union (getSchedNodeId snode) exs m
            in  foldl' insEdge M.empty parent_use_map

        -- reverse to make it a map from child Id to parent uses
        rev_flat_use_map =
            M.foldlWithKey'
                (\rm pId meths ->
                    S.foldl' (\rm' m -> M.insertWith S.union m (S.singleton pId) rm') rm meths)
                M.empty flat_use_map

        expandMeth i =
            if (isMethId i)
            then S.toList (M.findWithDefault S.empty i rev_flat_use_map)
            else [qualifyChildId inst i]

        makePairs i1s i2s = [ (i1, i2) | i1 <- i1s, i2 <- i2s ]

        new_map_pairs =
            let
                expandFn ((i1, i2), rri) =
                    let qual_rri = qualifyChildRuleRelationInfo inst rri
                        ks = makePairs (expandMeth i1) (expandMeth i2)
                    in  [ (k, qual_rri) | k <- ks ]
            in
                concatMap expandFn (M.toList child_map)

    in
        map_insertManyWith unionRuleRelationInfo new_map_pairs parent_map


combineSchedConflicts :: String -> [(SchedNode,[SchedNode])] -> ChildSchedCache ->
                         ConflictMap -> ConflictMap
combineSchedConflicts inst parent_uses child_cache parent_cs =
    let
        !instFS = mkFString inst
        qualId = qualifyChildIdFS instFS inst
        -- qualify the cached non-method conflicts
        qual_child_edges = qualifyChildConflictGraphFS instFS inst (csc_conflict_rule_edges child_cache)
        -- add them to the parent
        start_comb_cs = M.union (M.fromList qual_child_edges) parent_cs

        rev_child_cmap = csc_rev_conflict_map child_cache

        findBlockees :: AId -> [AId]
        findBlockees methId =
            case (M.lookup methId rev_child_cmap) of
                Nothing -> []
                Just ns -> ns

        handleParentNode :: ConflictMap -> (SchedNode, [SchedNode]) -> ConflictMap
        handleParentNode cmap (Sched _, _) = cmap
        handleParentNode cmap (Exec parentId, uses) =
            let
                handleUse :: ConflictMap -> SchedNode -> ConflictMap
                handleUse cmap' (Sched _) = cmap'
                handleUse cmap' (Exec useId) =
                    let ins = findBlockees useId
                    in if null ins
                       then cmap'
                       else foldl' (\m q_in -> M.insertWith (++) q_in [parentId] m)
                                   cmap' (map qualId ins)
            in  foldl' handleUse cmap uses
    in
        foldl' handleParentNode start_comb_cs parent_uses


combineSchedMap :: String -> [(SchedNode,[SchedNode])] -> ChildSchedCache ->
                   SchedMap -> SchedMap -> SchedMap
combineSchedMap inst parent_uses child_cache parent_smap child_smap =
    let
        !instFS = mkFString inst
        qualSN = qualifyChildSchedNodeFS instFS inst
        child_meth_set = csc_meth_set child_cache
        isMethSN sn = (getSchedNodeId sn) `S.member` child_meth_set
        -- qualify the cached non-method edges
        qual_child_edges = qualifyChildSchedGraphFS instFS inst (csc_sched_rule_edges child_cache)
        start_comb_smap = M.union (M.fromList qual_child_edges) parent_smap

        rev_child_smap = csc_rev_sched_map child_cache

        findOutEdges use_node =
            case (M.lookup use_node child_smap) of
                Nothing -> internalError ("findOutEdges")
                Just [] -> []
                Just ns -> filter (not . isMethSN) ns

        findInEdges use_node =
            case (M.lookup use_node rev_child_smap) of
                Nothing -> internalError ("findInEdges: " ++ ppReadable (use_node, M.toList rev_child_smap))
                Just [] -> []
                Just ns -> filter (not . isMethSN) ns

        handleParentNode :: SchedMap -> (SchedNode, [SchedNode]) -> SchedMap
        handleParentNode sched_map (pnode, uses) =
            let
                handleUse :: SchedMap -> SchedNode -> SchedMap
                handleUse sched_map' use_node =
                    let outs = findOutEdges use_node
                        ins = findInEdges use_node
                        sched_map1 =
                            if null outs
                            then sched_map'
                            else M.insertWith (++) pnode (map qualSN outs) sched_map'
                    in  if null ins
                        then sched_map1
                        else foldl' (\m q_in -> M.insertWith (++) q_in [pnode] m)
                                    sched_map1 (map qualSN ins)
            in  foldl' handleUse sched_map uses
    in
        foldl' handleParentNode start_comb_smap parent_uses


findInstUses :: ParentUseMap -> RdyMap -> S.Set SchedNode -> String -> [(SchedNode, [SchedNode])]
findInstUses use_map rdy_map curmod_own_nodes inst =
    let convertUseToNode mId = if (isRdyId mId)
                               then [Sched (findRdyMeth rdy_map mId)]
                               else [Sched mId, Exec mId]
        entries = M.findWithDefault [] inst use_map
        mkNodes (rId, (pred_uses, body_uses)) =
            let sn = Sched rId
                en = Exec rId
                s_item = if null pred_uses || not (sn `S.member` curmod_own_nodes)
                         then []
                         else [(sn, concatMap convertUseToNode pred_uses)]
                e_item = if null body_uses || not (en `S.member` curmod_own_nodes)
                         then []
                         else [(en, concatMap convertUseToNode body_uses)]
            in s_item ++ e_item
    in concatMap mkNodes entries


-- ===============
-- Rather than hardcode the remove of fs_rdy to get the the Id for which
-- a ready method is associated, we can create an authoritative map by
-- looking at the def references of the individual methods.

type RdyMap = M.Map AId AId

mkRdyMap :: ABinModInfo -> RdyMap
mkRdyMap abi =
    let apkg = abmi_apkg abi
        ifcs = apkg_interface apkg
        -- clocks and resets don't have Rdy methods
        mkPair (AIClock {}) = []
        mkPair (AIReset {}) = []
        mkPair ifc =
            let name = aif_name ifc
                pred_e = aIfacePred ifc
            in  if (isRdyId name)
                then [] -- Rdy methods don't have Rdy methods
                else case (pred_e) of
                         (ASDef _ pred_i) -> [(pred_i, name)]
                         (ASInt {})       -> []
                         _ -> internalError
                                ("mkRdyMap: pred is not a def or const: " ++
                                 ppReadable (name, pred_e))
    in  M.fromList $ concatMap mkPair ifcs

-- This takes a Rdy Id and returns the Id of the method for which it
-- is the Rdy.
findRdyMeth :: RdyMap -> AId -> AId
findRdyMeth rdy_map rdyId =
    case M.lookup rdyId rdy_map of
        Just mId -> mId
        Nothing -> internalError ("SimExpand.findRdyMeth: cannot find " ++
                                  ppReadable rdyId ++
                                  ppReadable (M.toList rdy_map))


-- ===============
-- Functions for qualifying Ids in data from a submodule with its instance
-- so that it will not clash when added into the parent module's data.

-- Qualify an Id by using the qualifier field of the Id,
-- leaving the base identifier unchanged.
-- This allows us to extract the base Id and manipulate it, independent
-- of the qualifier (like adding "CAN_FIRE_" to a rule Id).

-- Hierarchy is indicated with "." between the instance names,
-- so if there is already a qualifier, add the instance in front with dot.
-- XXX what happens if there's a dot in an escaped name? "\foo.bar"

qualifyChildId :: String -> AId -> AId
qualifyChildId inst i = qualifyChildIdFS (mkFString inst) inst i

qualifyChildIdFS :: FString -> String -> AId -> AId
qualifyChildIdFS instFS inst i =
    let q_fs = getIdQual i
    in  if q_fs == fsEmpty
        then setIdQual i instFS
        else setIdQualString i (inst ++ "." ++ getIdQualString i)
{-# INLINE qualifyChildIdFS #-}

-- Functions to qualify Ids in CombSchedInfo data

qualifyChildSchedNodeFS :: FString -> String -> SchedNode -> SchedNode
qualifyChildSchedNodeFS instFS inst (Sched i) = Sched (qualifyChildIdFS instFS inst i)
qualifyChildSchedNodeFS instFS inst (Exec i)  = Exec  (qualifyChildIdFS instFS inst i)
{-# INLINE qualifyChildSchedNodeFS #-}

qualifyChildSchedGraphFS :: FString -> String -> [(SchedNode,[SchedNode])] ->
                            [(SchedNode,[SchedNode])]
qualifyChildSchedGraphFS instFS inst edges =
    let q = qualifyChildSchedNodeFS instFS inst
        qualifyEdge (n, ns) = (q n, map q ns)
    in  map qualifyEdge edges

qualifyChildConflictGraphFS :: FString -> String -> [(AId,[AId])] -> [(AId,[AId])]
qualifyChildConflictGraphFS instFS inst edges =
    let q = qualifyChildIdFS instFS inst
        qualifyEdge (i, is) = (q i, map q is)
    in  map qualifyEdge edges

qualifyChildDRDBGraphFS :: FString -> String -> [(AId,[AId])] -> [(AId,[AId])]
qualifyChildDRDBGraphFS = qualifyChildConflictGraphFS

qualifyChildDRDBGraph :: String -> [(AId,[AId])] -> [(AId,[AId])]
qualifyChildDRDBGraph inst edges =
    let qualifyEdge (r, rs) = (qualifyChildId inst r,
                               map (qualifyChildId inst) rs)
    in  map qualifyEdge edges

qualifyChildDomainId :: String -> DomainId -> DomainId
qualifyChildDomainId inst (i,d) = (qualifyChildId inst i, d)

qualifyChildDomainInfo :: String -> DomainInfo -> DomainInfo
qualifyChildDomainInfo inst dinfo =
    let qualifyClocks = map (qualifyChildAClock inst)
        qualifyDomains = map (qualifyChildDomainId inst)
        qualifyRules =
            let qualifyRule rule_id = qualifyChildId inst rule_id
            in  map qualifyRule
        qualifyPrims =
            let qualifyPrim (prim_id, (clk_arg, aclk)) =
                    (qualifyChildId inst prim_id,
                     (clk_arg, qualifyChildAClock inst aclk))
            in  map qualifyPrim
        qualifyResets = mapFst (qualifyChildId inst)
        qualifyOutputClks = mapSnd (qualifyChildAClock inst)
        qualifyClkSubsts =
            let qualSubst (a,b) = (qualifyChildAClock inst a,
                                   qualifyChildAClock inst b)
            in  map qualSubst
    in  DomainInfo {
            di_clocks               = qualifyClocks (di_clocks dinfo),
            di_domains              = qualifyDomains (di_domains dinfo),
            di_rules                = qualifyRules (di_rules dinfo),
            di_clock_crossing_rules = qualifyRules (di_clock_crossing_rules dinfo),
            di_prims                = qualifyPrims (di_prims dinfo),
            di_prim_resets          = qualifyResets (di_prim_resets dinfo),
            di_output_clocks        = qualifyOutputClks (di_output_clocks dinfo),
            di_clock_substs         = qualifyClkSubsts (di_clock_substs dinfo)
        }

-- XXX alternatively, we can declare QualifiedAClock,
-- XXX to be a qualifier plus the underlying AClock ?
qualifyChildAClock :: String -> AClock -> AClock
-- This is called on substitution pairs where the value might be "noClock"
-- instead of a port, so don't call "qualifyChildOsc" in that situation.
qualifyChildAClock inst aclk | isNoClock aclk = aclk
qualifyChildAClock inst (AClock osc gate) =
    AClock (qualifyChildOsc inst osc) (qualifyChildGate inst gate)

qualifyChildOsc :: String -> AExpr -> AExpr
qualifyChildOsc inst (ASPort t pid) =
    (ASPort t (qualifyChildId inst pid))
qualifyChildOsc inst e =
    internalError ("qualifyChildOsc: unexpected expr " ++
                   ppReadable e)

qualifyChildGate :: String -> AExpr -> AExpr
qualifyChildGate inst (AMGate t oid cid) =
    (AMGate t (qualifyChildId inst oid) cid)
qualifyChildGate inst (ASPort t g) = (ASPort t (qualifyChildId inst g))
qualifyChildGate inst e | isTrue e = e
qualifyChildGate inst e =
    internalError ("qualifyChildGate: unexpected expr " ++
                   ppReadable e)


qualifyChildRuleRelationInfo :: String -> RuleRelationInfo -> RuleRelationInfo
qualifyChildRuleRelationInfo inst rri =
    RuleRelationInfo {
        mCF     = fmap (qualifyChildConflicts inst) (mCF rri),
        mSC     = fmap (qualifyChildConflicts inst) (mSC rri),
        mRes    = fmap (qualifyChildConflicts inst) (mRes rri),
        mCycle  = fmap (qualifyChildConflicts inst) (mCycle rri),
        mPragma = fmap (qualifyChildConflicts inst) (mPragma rri),
        mArb    = fmap (qualifyChildConflicts inst) (mArb rri)
    }

qualifyChildConflicts :: String -> Conflicts -> Conflicts
qualifyChildConflicts inst (CUse mpairs) =
    let mapFn (m1, m2) = (qualifyChildMethodId inst m1,
                          qualifyChildMethodId inst m2)
    in  CUse (map mapFn mpairs)
qualifyChildConflicts inst (CCycle rIds) =
    CCycle (map (qualifyChildId inst) rIds)
qualifyChildConflicts inst c@(CResource mId) =
    CResource (qualifyChildMethodId inst mId)
qualifyChildConflicts inst c@(CMethodsBeforeRules) = c
qualifyChildConflicts inst c@(CUserEarliness _) = c
qualifyChildConflicts inst c@(CUserAttribute _) = c
qualifyChildConflicts inst c@(CUserPreempt _) = c
qualifyChildConflicts inst c@(CArbitraryChoice) = c
qualifyChildConflicts inst c@(CFFuncArbitraryChoice) = c

qualifyChildMethodId :: String -> MethodId -> MethodId
qualifyChildMethodId inst (MethodId objId methId) =
    MethodId (qualifyChildId inst objId) methId


-- ===============
-- Functions for creating the maps in SimPackage

mkDefMap :: [ADef] -> DefMap
mkDefMap ds = M.fromList $ map (\d -> (adef_objid d,d)) ds

mkAVInstMap :: [AVInst] -> AVInstMap
mkAVInstMap avis = M.fromList $ map (\inst -> (avi_vname inst, inst)) avis

mkMethodOrderMap :: [AVInst] -> MethodOrderMap
mkMethodOrderMap avis =
    let mkMethodOrderSet avi =
            S.fromList $ sSB (methodConflictInfo (vSched (avi_vmi avi)))
    in  M.fromList $ map (\avi -> (avi_vname avi, mkMethodOrderSet avi)) avis


-- ===============
-- Data and functions for creating method use maps

-- the code for creating the map is similar to AUses.aRuleUseMap,
-- but this creates the data structure that's better here,
-- and we choose to re-compute the info to both be sure that it's
-- up-to-date and to not have to write the info the .ba file

-- ---------------

-- map from a submod instance name to the list of (ruleId, (pred uses, body uses))
-- in the parent module that use that submodule instance
type ParentUseModMap = M.Map String ParentUseMap
type ParentUseMap = M.Map String [(AId, Uses)]
-- The uses by a rule/method are (sched uses, exec uses)
type Uses = ([AId], [AId])

findParentUseMap :: ParentUseModMap -> String -> ParentUseMap
findParentUseMap pumod_map mod =
    case M.lookup mod pumod_map of
        Just pumap -> pumap
        Nothing -> internalError ("SimExpand.findParentUseMap: cannot find " ++
                                  mod)

-- ---------------

mkParentUseModMap :: [(String, ABinModInfo)] -> ParentUseModMap
mkParentUseModMap abis =
    let edges = parMapNF (\(mod, abi) -> (mod, mkParentUseMap abi)) abis
    in  M.fromList edges

mkParentUseMap :: ABinModInfo -> ParentUseMap
mkParentUseMap parent_abi =
    let apkg = abmi_apkg parent_abi
        local_defs = apkg_local_defs apkg
        ifcs = apkg_interface apkg
        rs = apkg_rules apkg

        -- definitions of the value methods in the interface
        ifc_defs = [d | (AIDef { aif_value = d }) <- ifcs] ++
                   [d | (AIActionValue { aif_value = d }) <- ifcs]
        defs = ifc_defs ++ local_defs
        defUseMap = M.fromList [(d, eDomain defUseMap e) | ADef d _ e _ <- defs]

        use_infos = (concatMap cvtIfc ifcs) ++ (map cvtARule rs)

        -- This is a map from ruleId to uses on all submodules
        raw_use_pairs = [ (rId, raw_uses)
                            | uinfo <- use_infos,
                              let rId = user_name uinfo,
                              let raw_uses = rUses defUseMap uinfo ]

        -- convert a list of raw uses into a map indexed by inst -> (rId -> Uses)
        cvtRawUses map_so_far (rId, (pred_raw_uses, body_raw_uses)) =
            let
                comb (as1, bs1) (as2, bs2) = (as2 ++ as1, bs2 ++ bs1)
                insInst instStr u m =
                    M.insertWith (M.unionWith comb) instStr (M.singleton rId u) m
                cvtOnePredRawUse m (inst, meth) =
                    insInst (getIdString inst) ([meth], []) m
                cvtOneBodyRawUse m (inst, meth) =
                    insInst (getIdString inst) ([], [meth]) m
                map_with_pred_uses =
                    foldl' cvtOnePredRawUse map_so_far pred_raw_uses
            in
                foldl' cvtOneBodyRawUse map_with_pred_uses body_raw_uses

        rUseMap = M.map M.toList $ foldl' cvtRawUses M.empty raw_use_pairs
    in
        rUseMap


-- ---------------

-- Returns the (pred uses, body uses) for a given rule/method useinfo.
-- A use is a method Id on a particular instance (instId, methId).
rUses :: M.Map AId (S.Set (AId,AId)) -> UseInfo -> ([(AId,AId)], [(AId,AId)])
rUses m (UseInfo _ pred_reads body_reads body_writes) =
    let
        body_action_uses = S.unions $ map (aUses m) body_writes
        body_read_uses = S.unions $ map (eDomain m) body_reads
        pred_read_uses = S.unions $ map (eDomain m) pred_reads
    in
        (S.toList pred_read_uses, S.toList (S.union body_action_uses body_read_uses))

-- Returns the method uses in an action.
-- A use is a method Id on a particular instance (instId, methId)
aUses :: M.Map AId (S.Set (AId,AId)) -> AAction -> S.Set (AId,AId)
aUses m (ACall i mi es) =
    S.insert (i, unQualId mi) (S.unions (map (eDomain m) es))
aUses m (AFCall _ _ _ es isAssump) =
    if isAssump then S.empty else S.unions $ map (eDomain m) es
aUses m (ATaskAction _ _ _ _ es _ _ isAssump) =
    if isAssump then S.empty else S.unions $ map (eDomain m) es

-- Returns the method uses in an expression.
-- A use is a method Id on a particular instance (instId, methId)
eDomain :: M.Map AId (S.Set (AId,AId)) -> AExpr -> S.Set (AId,AId)
eDomain m (APrim _ _ _ es) = S.unions $ map (eDomain m) es
eDomain m (AMethCall _ i mi es) =
    S.insert (i, unQualId mi) (S.unions (map (eDomain m) es))
-- don't count the return value uses of actionvalue, only the action part
eDomain _ (AMethValue _ _ _) = S.empty
eDomain m (ATupleSel _ e _) = eDomain m e
eDomain m (ATuple _ es) = S.unions $ map (eDomain m) es
eDomain m (ANoInlineFunCall _ _ _ es) = S.unions $ map (eDomain m) es
eDomain m (AFunCall _ _ _ _ es) = S.unions $ map (eDomain m) es
eDomain _ (ASPort _ _) = S.empty
eDomain _ (ASParam _ _) = S.empty
eDomain m (ASDef _ d) = M.findWithDefault err d m
    where err = internalError $
                "SimExpand.eDomain: no definition for " ++ ppReadable d ++
                    ppReadable (M.toList m)
eDomain _ (ASInt _ _ _) = S.empty
eDomain _ (ASReal _ _ _) = S.empty
eDomain _ (ASStr _ _ _) = S.empty
eDomain _ (ASAny _ _) = S.empty
-- the uses are counted on the action side
eDomain _ (ATaskValue { }) = S.empty
eDomain _ e@(ASClock { }) =
    internalError ("SimExpand.eDomain unexpected clock" ++ ppReadable e)
eDomain _ e@(ASReset { }) =
    internalError ("SimExpand.eDomain unexpected reset" ++ ppReadable e)
eDomain _ e@(ASInout { }) =
    internalError ("SimExpand.eDomain unexpected inout" ++ ppReadable e)
eDomain _ (AMGate { }) = S.empty

-- ---------------

-- extract from a rule or method:
--  (predicate reads, body reads, body actions)

data UseInfo = UseInfo { user_name :: AId
                       , pred_reads :: [AExpr]
                       , body_reads :: [AExpr]
                       , body_actions :: [AAction]
                       }

cvtARule :: ARule -> UseInfo
cvtARule (ARule rId _ _ _ rPred rActs _ rOrig) = UseInfo
    { user_name = rId
    , pred_reads = [rPred]
    , body_reads = []
    , body_actions = rActs
    }

cvtIfc :: AIFace -> [UseInfo]
cvtIfc (AIAction _ _ ifPred ifId ifRs _) =
    -- note that if we had used cvtIfc from AUses, we wouldn't
    -- have been able to distinguish pred reads from non-pred reads
    [(UseInfo rId [ifPred, rPred] [] rActs)
        | (ARule rId _ _ _ rPred rActs _ _) <- ifRs]
cvtIfc (AIActionValue _ _ ifPred ifId ifRs (ADef dId t _ _) _) =
    -- similar to converting an action, but include the return value
    -- in the body value uses of each split rule
    -- (note that, if the method body is not split into multiple
    -- rule, dId and rId will be the same)
    [(UseInfo rId [ifPred, rPred] [dExpr] rActs)
        | (ARule rId _ _ _ rPred rActs _ _) <- ifRs]
        where dExpr = ASDef t dId
cvtIfc (AIDef _ _ _ ifPred (ADef dId t _ _) _ _)
    | isRdyId dId = []
    | otherwise   = [(UseInfo dId [ifPred] [dExpr] [])]
        where dExpr = ASDef t dId
cvtIfc (AIClock {}) = []
cvtIfc (AIReset {}) = []
cvtIfc (AIInout {}) = []


-- ===============

getABIMap :: String -> M.Map String ABinModInfo -> ABinModInfo
getABIMap mod abi_map =
    case M.lookup mod abi_map of
        Just abi -> abi
        Nothing -> internalError ("SimExpand.getABIMap: " ++ mod)

getABI :: String -> [(String, ABinModInfo)] -> ABinModInfo
getABI mod abis =
    case (lookup mod abis) of
        Nothing -> internalError ("getABI: " ++ mod ++ "\n" ++
                                  ppReadable (map fst abis))
        Just x -> x

-- ===============

-- If the backend is Bluesim,
-- check that the package does not contain any features not supported
-- by the Bluesim backend:
-- - Inout not supported in the provided interface
-- - Inout not supported as a module argument
-- - Dynamic expressions for ports on submodule instantiations
--   (for this, we also inline the
-- Returns the package, possibly with submod port expressions inlined.
-- When compiling for Verilog, we just return the package, unchanged.
-- XXX Note that when the backend is not Bluesim, but the .ba file is not
-- XXX marked Verilog-only, then the following Bluesim-only checks
-- XXX could still be done, but would taint the .ba file to be
-- XXX Verilog-only and we would issue a warning.
-- The first argument is whether the backend is Bluesim
simCheckPackage :: ErrorHandle -> Bool -> APackage -> IO APackage
simCheckPackage errh False apkg = return apkg
simCheckPackage errh True apkg = do
    -- check for unsupported primitives (such as MCD)
    checkBluesimPrimitives errh apkg

    -- check for Inout in the ifc and the arguments
    checkInout errh apkg

    -- check for split methods
    checkSplitMethods errh apkg

    -- check for dynamic ports (and also inline submodule port/param exprs)
    apkg' <- simExpandParams errh apkg

    return apkg'

-- ----------

checkInout :: ErrorHandle -> APackage -> IO ()
checkInout errh apkg = do
    let pos = getPosition (apkg_name apkg)

    -- check for Inout in the ifc
    let inout_ifcs = [ i | (AIInout i _ _) <- apkg_interface apkg ]
        ifc_errs =
            if (null inout_ifcs)
            then []
            else [(pos, EBSimInoutIfc (map getIdString inout_ifcs))]

    -- check for Inout arguments
    let inout_args = [ i | (AAI_Inout i _) <- apkg_inputs apkg ]
        arg_errs =
            if (null inout_args)
            then []
            else [(pos, EBSimInoutArg Nothing (map getIdString inout_args))]

    -- report all the Inout errors together (rather than stop at the first)
    let errs = ifc_errs ++ arg_errs
    when (not (null errs)) $
        bsError errh errs

-- ----------

checkSplitMethods :: ErrorHandle -> APackage -> IO ()
checkSplitMethods errh apkg = do
    let pos = getPosition (apkg_name apkg)
        ifcs = apkg_interface apkg

    let split_methods =
            [ i | (AIAction { aif_name = i, aif_body = rs }) <- ifcs,
                  length rs > 1 ] ++
            [ i | (AIActionValue { aif_name = i, aif_body = rs }) <- ifcs,
                  length rs > 1 ]
    when (not (null split_methods)) $
        bsError errh
            [(pos, EBSimSplitMethods (map getIdString split_methods))]

-- ----------

simExpandParams :: ErrorHandle -> APackage -> IO APackage
simExpandParams errh apkg =
    let
        defs = apkg_local_defs apkg
        dmap = M.fromList [ (i, aSubst dmap e) | ADef i _ e _ <- defs ]
        port_ids = [ i | AAI_Port (i,_) <- apkg_inputs apkg ]

        inlineArg (Param {}, expr) = aSubst dmap expr
        inlineArg (Port {},  expr) = aSubst dmap expr
        inlineArg (_,        expr) = expr

        inlineArgs avi =
            let varginfo = vArgs (avi_vmi avi)
                es = avi_iargs avi
                es' = map inlineArg (zip varginfo es)
            in  avi { avi_iargs = es' }

        insts = apkg_state_instances apkg
        insts' = map inlineArgs insts
        apkg' = apkg { apkg_state_instances = insts' }

        emsgs = concatMap (checkInstArgs port_ids) insts'
    in        if (null emsgs)
        then return apkg'
        else bsError errh emsgs


-- The first argument is a list of ports to the parent module
-- (we will check later that they are constant, so we can assume
-- that they are constant here)
-- We also go ahead and do a (redundant) check that none of the submodule
-- arguments are Inout.
checkInstArgs :: [AId] -> AVInst -> [EMsg]
checkInstArgs port_ids avi =
    let
        inst_name = avi_vname avi
        iarg_pairs = getInstArgs avi
        -- the only clk/rst, if any, are the defaults.
        -- drop them and only consider the other arguments
        iarg_pairs_no_clk =
            filter (\ (i,e) -> not (isClock i || isReset i) ) iarg_pairs
        -- separate Inout from normal ports/params
        (iarg_pairs_inout, iarg_pairs_port_or_param) =
            partition (\ (i,e) -> isInout i ) iarg_pairs_no_clk

        getIArgNames ia_pairs =
            map (getIdString . getVArgInfoName . fst) ia_pairs

        -- Bluesim does not support Inout, so create errors
        inout_iarg_names = getIArgNames iarg_pairs_inout
        inout_iarg_errs =
            if (null iarg_pairs_inout)
            then []
            else [(getPosition inst_name,
                   EBSimInoutArg (Just (getIdString inst_name)) inout_iarg_names)]

        -- Bluesim does not support dynamic ports, so create errors
        dynamic_iarg_pairs =
            filter (not . isConstAExpr port_ids . snd) iarg_pairs_port_or_param
        -- the names of any ports with dynamic exprs
        dynamic_iarg_names = getIArgNames dynamic_iarg_pairs
        dynamic_iarg_errs =
            if (null dynamic_iarg_pairs)
            then []
            else [(getPosition inst_name,
                   EBSimDynamicArg (getIdString inst_name) dynamic_iarg_names)]

    in
        -- report as many at once
        inout_iarg_errs ++ dynamic_iarg_errs

-- ===============

-- Lift AIActionValue return values which are method calls
-- and any method return value which is a foreign call to
-- local defs.

makeMethodTemps :: APackage -> APackage
makeMethodTemps apkg =
  let (defs', iface') = cvt 1 (apkg_local_defs apkg) [] (apkg_interface apkg)
  in apkg { apkg_local_defs = defs', apkg_interface = iface' }
  where cvt _     defs iface [] = (defs, reverse iface)
        cvt seqNo defs iface (aif:aifs) =
          let (is_def, is_av) = case aif of
                                  (AIDef {})         -> (True,False)
                                  (AIActionValue {}) -> (False,True)
                                  otherwise          -> (False,False)
              v = aif_value aif
          in if is_def || is_av
             then case process is_av v (aif_name aif) seqNo of
                    (Just t@(ADef tid ty e props)) ->
                       let aid = adef_objid v
                           -- unclear if propagating the props is correct
                           new_def = (ADef aid ty (ASDef ty tid) props)
                           aif' = aif { aif_value = new_def }
                           in cvt (seqNo + 1) (t:defs) (aif':iface) aifs
                    Nothing -> cvt seqNo defs (aif:iface) aifs
             else cvt seqNo defs (aif:iface) aifs
        process is_av (ADef aid ty e@(AMethCall {}) props) name seqNo =
          if is_av
          then let tid = mkIdTempReturn is_av name seqNo
               in (Just (ADef tid ty e props))
          else Nothing
        process is_av (ADef aid ty e@(AFunCall {}) props) name seqNo =
          if (ae_isC e)
          then let tid = mkIdTempReturn is_av name seqNo
               in (Just (ADef tid ty e props))
          else Nothing
        process _ _ _ _ = Nothing


-- ===============
-- Convert noinline function uses into method calls on module instances

-- Assumes that noinline funcs are all top-level defs,
-- which aNoInline ensures.

-- Returns new defs (that call methods, not noinline functions)
-- and pairs of info for each instance (inst name, mod name)

getNoInlineInfo :: [ADef] -> ( [ADef], [(String, String)] )
getNoInlineInfo defs =
    let
        cvtDef (ADef di dt
                  (ANoInlineFunCall ft fi
                    (ANoInlineFun mod_name _ _ (Just inst_name))
                    es) props) =
            let
                pos = getPosition fi
                methId = mkId pos (mkFString (getIdBaseString fi))
                instId = mkId pos (mkFString inst_name)
                new_def = ADef di dt (AMethCall ft instId methId es) props
            in
                (new_def, Just (inst_name, mod_name))
        cvtDef def = (def, Nothing)

        (new_defs, maybe_inst_infos) = unzip (map cvtDef defs)

        noinline_instances = catMaybes maybe_inst_infos
    in
        (new_defs, noinline_instances)


-- ===============

-- Extract the clock from a clock arg instantiation expr
getClkFromAExpr :: AExpr -> AClock
getClkFromAExpr (ASClock _ aclk) = aclk
getClkFromAExpr e = internalError ("SimExpand: getClkFromAExpr: " ++
                                   "not clock expr: " ++ ppReadable e)

isNoClock :: AClock -> Bool
isNoClock aclk = isFalse (aclock_osc aclk)

noClock :: AClock
noClock = AClock aFalse aFalse

{-
-- Given the expr for a clk, gate, or reset,
-- extract the port that the expr refers to
getPortId :: AExpr -> AId
getPortId (ASPort _ i) = i
getPortId e = internalError ("SimExpand getPortId: not a port: " ++ show e)

-- Alias for extracting an oscillator (in case the representation changes)
getOscId :: AExpr -> AId
getOscId = getPortId

-- Or get the oscillator Id in String form
getOscStr :: AExpr -> String
getOscStr = getIdString . getOscId

-- Alias for extracting a gate
getGateId :: AExpr -> AId
getGateId = getPortId

-- Or get the gate Id in String form
getGateStr :: AExpr -> String
getGateStr = getIdString . getGateId
-}

-- ===============

getWPropDomain :: AId -> WireProps -> ClockDomain
getWPropDomain i wprops =
    case (wpClockDomain wprops) of
        Just x -> x
        Nothing -> internalError ("getWPropDomain: " ++
                                  "rule/method with no clock: " ++
                                  ppReadable i)

-- ===============
-- check whether a module has a method which is required to be enabled
-- (so that Bluesim can reject simulating a design with always_enabled or
-- enabled_when_ready methods at the top-level)

hasEnabledMethod :: ABinModInfo -> Bool
hasEnabledMethod modInfo =
    let
        pps = abmi_pps modInfo
        apkg = abmi_apkg modInfo
        ifcs = apkg_interface apkg

        -- get just the methods with Action component
        getActionIfcs (AIAction { aif_name = i }) = [i]
        getActionIfcs (AIActionValue { aif_name = i }) = [i]
        getActionIfcs _ = []
        action_ifcs = concatMap getActionIfcs ifcs

        -- get just the pps for method enables
        isEnPragma (PPalwaysEnabled {}) = True
        isEnPragma (PPenabledWhenReady {}) = True
        isEnPragma _ = False
        en_pps = filter isEnPragma pps

        isEn i = (isAlwaysEn en_pps i) || (isEnWhenRdy en_pps i)
    in
        -- are any action methods required to be enabled
        (not (null en_pps)) && (any isEn action_ifcs)

-- ===============
-- Get the module arguments and parameters, so that Bluesim can reject
-- designs with top-level args.

getArgsAndParams :: ABinModInfo -> ([String],[String])
getArgsAndParams modInfo =
    let inputs = getAPackageInputs (abmi_apkg modInfo)
        params = filter (isParam . snd) inputs
        ports  = filter (isPort . snd) inputs
        params' = [ getIdBaseString i | (AAI_Port (i,_),_) <- params ]
        ports'  = [ getIdBaseString i | (AAI_Port (i,_),_) <- ports ]
    in (ports',params')

-- ===============

findGates :: [AAbstractInput] -> [AIFace] -> [ADef]  -> [AExpr]
findGates is fs ds =
    let
        in_gate_map = S.fromList [ g | (AAI_Clock _ (Just g)) <- is ]

        findGate e@(AMGate {}) gs                             = (e:gs)
        findGate e@(ASPort t i) gs | (S.member i in_gate_map) = (e:gs)
        findGate e gs                                         = gs

        def_gate_uses = findAExprs (exprFold findGate []) ds
        ifc_gate_uses = findAExprs (exprFold findGate []) fs
    in
        -- combine and remove duplicates
        S.toList $ S.union (S.fromList def_gate_uses) (S.fromList ifc_gate_uses)

-- ===============
