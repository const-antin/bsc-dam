module SimMakeCBlocks ( simMakeCBlocks ) where

import Flags
import PPrint
import ErrorUtil(internalError)
import SimPackage
import SimCCBlock
import SimDomainInfo
import SimBlocksToC(mkSchedName)
import ASyntax
import ASyntaxUtil
import Wires(ResetId, wpClockDomain, wpResets)
import VModInfo
import Pragma
import Prim
import SimPrimitiveModules
import Id
import IntLit(ilDec)
import Position(noPosition)
import FStringCompat(mkFString, concatFString)
import PreStrings(fsUnderscore, fsEmpty)
import SCC(tsort)
import Util
import ParUtil(parMapNF)

import Data.Maybe(mapMaybe, isJust, fromJust, fromMaybe, maybeToList)
import Data.List(partition, nub, union, find, sortBy, sortOn, isPrefixOf, foldl')
import qualified Data.Array as A
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.Map as M
import qualified Data.Set as S

-- import Debug.Trace

-- A set of Ids (used in place of lists, for efficiency)
type IdSet = S.Set AId

-- This is a map from SimBlock names to SBId
type NameMap = M.Map String SBId

-- map from module name to its def map
type ModDefMap = M.Map String DefMap

-- map from method names to method port info
type MethMap = M.Map AId ( Maybe VName            -- enable
                         , [(AType, AId, VName)]  -- args
                         , Maybe (AType, VName)   -- return
                         , Bool                   -- is action
                         , [AId]                  -- rule Ids
                         )

-- map from module name to its method map
type ModMethMap = M.Map String MethMap

-- map from module names to rule method calls
type CallMap = M.Map String (M.Map ARuleId [AId])

findModDef :: ModDefMap -> String -> DefMap
findModDef mdmap inst =
    case M.lookup inst mdmap of
        Just def_map -> def_map
        Nothing -> internalError ("SimMakeCBlocks.findModDef: cannot find " ++
                                  ppReadable inst ++ ppReadable mdmap)

findModMeth :: ModMethMap -> String -> MethMap
findModMeth mmmap inst =
    case M.lookup inst mmmap of
        Just meth_map -> meth_map
        Nothing -> internalError ("SimMakeCBlocks.findModMeth: cannot find " ++
                                  ppReadable inst ++ ppReadable mmmap)

-- Used several places to name the top-level instance
top_blk_name :: String
top_blk_name = "top"

-- Create SimCCBlocks and SimCCScheds from a SimSystem.
-- The result will include one SimCCSched for each clock edge
-- with any associated action, and one SimCCBlock for each module.
simMakeCBlocks :: Flags -> SimSystem ->
                  ([SimCCBlock], [SimCCSched], [SimCCClockGroup], SimCCGateInfo, SBId)
simMakeCBlocks flags sim_system =
  let pkg_map  = ssys_packages sim_system
      pkgs     = M.elems pkg_map
      scheds   = ssys_schedules sim_system
      inst_map = ssys_instmap sim_system

      -- map module names to numeric ids (these become the SBIds)
      first_id  = (maximum (map sb_id primBlocks)) + 1
      names = (zip (map getModuleName pkgs) [first_id..]) ++
              (map (\p -> (sb_name p, sb_id p)) primBlocks)
      name_map  = M.fromList names

      -- make a map from module name (as String) to the map for the defs
      -- in that module, so that the scheduler has access to all defs
      full_dmap =
          let mkPair sp = (getIdString (sp_name sp), sp_local_defs sp)
          in  M.fromList (map mkPair pkgs)

      -- make a map from module name (as String) to the map for all methods
      -- in that module, so that the scheduler has access to all methods
      full_mmap =
          let mkPair sp = (getIdString (sp_name sp),
                           M.fromList (mapMaybe (getPortInfo (sp_pps sp)) (sp_interface sp)))
          in  M.fromList (map mkPair pkgs)

      -- ----------
      -- methods on the top-level module
      top_pkg       = fromJust (M.lookup (ssys_top sim_system) pkg_map)
      top_methods   = sp_interface top_pkg
      (top_ameths, top_vmeths) = partition aIfaceHasAction top_methods
      top_vmeth_set = S.fromList $ concatMap aIfaceResIds top_vmeths
      top_ameth_set = S.fromList $ map aRuleName $ concatMap aIfaceRules top_ameths

      -- action methods called in each rule (needed both for modular segment codegen
      -- inside onePackageToBlock and for top-level schedules)
      method_map = M.fromList $
                   [ ((p_name,m_name), sub_names)
                   | p <- pkgs
                   , let p_name = getModuleName p
                   , let ms = sp_interface p
                   , m <- ms
                   , let m_name = aif_name m
                   , let m_rules = aIfaceRules m
                   , let sub_actions = concatMap arule_actions m_rules
                   , let sub_names = [ (o,m) | (ACall o m _) <- sub_actions ]
                   ]
      getCalls :: String -> AMethodId -> [(AId,AMethodId)]
      getCalls pkg_name mid =
        M.findWithDefault [] (pkg_name, unQualId mid) method_map
      top_mod_name = getModuleName top_pkg
      -- Memoized transitive method calls per (module name, method Id)
      all_meth_calls :: M.Map (String, AMethodId) [AId]
      all_meth_calls = M.fromList
          [ ((p_name, m_name), computeMethCalls p m_name)
          | p <- pkgs
          , let p_name = getModuleName p
          , m <- sp_interface p
          , let m_name = aif_name m
          ]
      computeMethCalls root mid =
          let p_name = getModuleName root
              cs     = getCalls p_name mid
              locals = [ setIdQualString m (getIdString o) | (o,m) <- cs ]
              subs   = [ case findSubPkg sim_system root o of
                           Just root' ->
                             let sub_cs = M.findWithDefault [] (getModuleName root', unQualId m) all_meth_calls
                             in map (addToQual (getIdString o)) sub_cs
                           Nothing -> []
                       | (o,m) <- cs
                       ]
          in stableOrdNub (locals ++ concat subs)
      actionCalls :: SimPackage -> ARule -> [AId]
      actionCalls root r =
        let actions = [ (o,m) | (ACall o m _) <- arule_actions r ]
            locals  = [ setIdQualString m (getIdString o) | (o,m) <- actions ]
            subs    = [ case findSubPkg sim_system root o of
                          Just root' ->
                            let sub_cs = M.findWithDefault [] (getModuleName root', unQualId m) all_meth_calls
                            in map (addToQual (getIdString o)) sub_cs
                          Nothing -> []
                      | (o,m) <- actions
                      ]
        in  stableOrdNub (locals ++ concat subs)
      rule_calls = parMapNF (\p ->
                     let p_name = getModuleName p
                         calls = [ (arule_id r, actionCalls p r)
                                 | r <- sp_rules p
                                 ] ++
                                 (if (p_name == top_mod_name)
                                  then [ (arule_id r, actionCalls p r)
                                       | r <- concatMap aIfaceRules top_ameths
                                       ]
                                  else [])
                     in (p_name, M.fromList calls)) pkgs
      call_map = M.fromList rule_calls

      -- Compute which modular tick domains actually have posedge / negedge ticks
      -- so we never emit empty negedge schedules when no negedge prims exist.
      mod_ticks_map = ssys_mod_ticks sim_system
      pkg_by_name_all = M.fromList [ (getModuleName p, p) | p <- pkgs ]
      buildLocalInstMapFor pkg0 =
          let go prefix cur_pkg =
                  let cur_name = getModuleName cur_pkg
                      avis = M.elems (sp_state_instances cur_pkg)
                      sub_entries = concatMap (\avi ->
                          let inst_s = getIdString (avi_vname avi)
                              full_p = if null prefix then inst_s else prefix ++ "." ++ inst_s
                              m_name = getVNameString (vName (avi_vmi avi))
                              child_rec = case M.lookup m_name pkg_by_name_all of
                                            Just cp -> go full_p cp
                                            Nothing -> []
                          in (full_p, m_name) : child_rec) avis
                  in (prefix, cur_name) : sub_entries
          in M.fromList (go "" pkg0)
      -- Only build recursive local instance maps for modules that actually have
      -- modular segments or modular ticks (avoids walking all 140k+ instances of top_pkg).
      mod_segs_map = ssys_mod_segments sim_system
      local_inst_maps = M.fromList $ parMapNF (\p -> (getModuleName p, buildLocalInstMapFor p))
          [ p | p <- pkgs
          , let mn = getModuleName p
          , M.member mn mod_segs_map || M.member mn mod_ticks_map ]
      mod_tick_edges :: M.Map (String, Int) (Bool, Bool)
      mod_tick_edges =
          M.fromList
            [ ((m_name, smt_dom_idx mt), (checkEdge True m_name mt, checkEdge False m_name mt))
            | (m_name, mts) <- M.toList mod_ticks_map
            , mt <- mts
            ]
        where
          checkEdge is_pos m_name mt =
              let lim = M.findWithDefault M.empty m_name local_inst_maps
              in any (primHasEdge is_pos lim) (smt_prims mt)
          primHasEdge is_pos lim (p_inst, (p_port, _)) =
              case parseModTickId p_port of
                Just cdom ->
                  let inst_name = getIdQualString p_inst
                  in case M.lookup inst_name lim >>= \cm -> M.lookup (cm, cdom) mod_tick_edges of
                       Just (hp, hn) -> if is_pos then hp else hn
                       Nothing       -> False
                Nothing ->
                  let inst_name = getIdString p_inst
                  in case M.lookup inst_name lim of
                       Just pt ->
                         case find (\(n,_,_,_) -> n == pt) primMap of
                           Just (_,_,_,l) ->
                             let tl = if is_pos then filter tickIsPos l else filter tickIsNeg l
                                 pn = getIdBaseString p_port
                             in any (\t -> tickElem t == pn) tl
                           Nothing -> False
                       Nothing -> False

      -- Compute bottom-up eligibility for:
      -- (1) par_safe_mods: modules whose subtree has no foreign calls or system tasks
      --     (safe for opt-in multi-threaded levelized execution under BSC_SIM_THREADS>1)
      -- (2) dirty_eligible: pure state-driven modularized modules eligible for 100%
      --     bit-exact activity-driven skipping (DEF___bsc_dirty).
      isImpureExpr (AFunCall {}) = True
      isImpureExpr (ATaskValue {}) = True
      isImpureExpr (APrim _ _ _ args) = any isImpureExpr args
      isImpureExpr (AMethCall _ _ _ args) = any isImpureExpr args
      isImpureExpr (ANoInlineFunCall _ _ _ args) = any isImpureExpr args
      isImpureExpr (ATuple _ es) = any isImpureExpr es
      isImpureExpr (ATupleSel _ e _) = isImpureExpr e
      isImpureExpr _ = False
      isSafeDirtyTask fn = fn `elem`
          [ "$display", "$displayb", "$displayh", "$displayo"
          , "$write", "$writeb", "$writeh", "$writeo"
          , "$finish", "$fatal", "$error", "$warning", "$info"
          , "dollar_display", "dollar_displayb", "dollar_displayh", "dollar_displayo"
          , "dollar_write", "dollar_writeb", "dollar_writeh", "dollar_writeo"
          , "dollar_finish", "dollar_fatal", "dollar_error", "dollar_warning", "dollar_info"
          ]
      isImpureAct (AFCall {}) = True
      isImpureAct (ATaskAction {}) = True
      isImpureAct (ACall _ _ args) = any isImpureExpr args
      isDirtyImpureAct (AFCall aid fn isC args _) =
          isC ||
          (not (isSafeDirtyTask fn) && not (isSafeDirtyTask (getIdBaseString aid))) ||
          any isImpureExpr args
      isDirtyImpureAct (ATaskAction aid fn isC _ args _ _ _) =
          isC ||
          (not (isSafeDirtyTask fn) && not (isSafeDirtyTask (getIdBaseString aid))) ||
          any isImpureExpr args
      isDirtyImpureAct (ACall _ _ args) = any isImpureExpr args
      ifaceHasImpure actChk m =
          any (any actChk . arule_actions) (aIfaceRules m) ||
          case m of
            AIDef { aif_value = d }         -> isImpureExpr (adef_expr d)
            AIActionValue { aif_value = d } -> isImpureExpr (adef_expr d)
            _                               -> False
      pkgHasImpure actChk p =
          any (isImpureExpr . adef_expr) (M.elems (sp_local_defs p)) ||
          any (any actChk . arule_actions) (sp_rules p) ||
          any (ifaceHasImpure actChk) (sp_interface p)
      pureStatefulPrims = S.fromList
          [ "RegN", "RegA", "RegUN", "RegAligned"
          , "RegTwoN", "RegTwoUN", "RegTwoA"
          , "ConfigRegN", "ConfigRegA", "ConfigRegUN"
          , "RevertReg"
          , "CRegN5", "CRegA5", "CRegUN5", "CRegN", "CRegA", "CRegUN"
          , "FIFO1", "FIFO10", "FIFO2", "FIFO20"
          , "SizedFIFO", "SizedFIFO0", "FIFOL1", "FIFOL10", "FIFOL2", "FIFOL20"
          , "SizedFIFOL", "SizedFIFOL0"
          , "BypassWire", "BypassWire0", "RWire", "RWire0", "PulseWire"
          , "Probe", "ProbeWire"
          , "RegFile", "RegFileLoad"
          , "BRAM1", "BRAM2", "BRAM1Load", "BRAM2Load"
          , "BRAM1BE", "BRAM1BELoad", "BRAM2BE", "BRAM2BELoad"
          , "Counter"
          ]
      par_safe_map = M.fromList
          [ (m_name, isParSafe p)
          | p <- pkgs
          , let m_name = getModuleName p
          ]
        where
          isParSafe p =
              null (sp_noinline_instances p) &&
              not (pkgHasImpure isImpureAct p) &&
              all (\avi -> let cm = getVNameString (vName (avi_vmi avi))
                           in isPrimitiveModule cm || M.findWithDefault False cm par_safe_map)
                  (M.elems (sp_state_instances p))
      par_safe_mods = M.keysSet (M.filter id par_safe_map)
      noinlinePure p =
          all (\(_, nm) -> case M.lookup nm pkg_by_name_all of
                             Just np -> not (pkgHasImpure isDirtyImpureAct np)
                             Nothing -> False)
              (sp_noinline_instances p)
      -- Pure state-driven subtrees (including non-modularized small child wrappers
      -- whose rules/ticks are inlined into their parent) safe inside a dirty-eligible parent.
      dirty_pure_map = M.fromList
          [ (m_name, isDirtyPure m_name p)
          | p <- pkgs
          , let m_name = getModuleName p
          ]
        where
          isDirtyPure m_name p =
              let childOk avi =
                      let cm = getVNameString (vName (avi_vmi avi))
                      in if isPrimitiveModule cm
                         then S.member cm pureStatefulPrims
                         else M.findWithDefault False cm dirty_pure_map
              in length (sp_clock_domains p) <= 1 &&
                 null (sp_gate_map p) &&
                 not (any (\m -> isAlwaysEn (sp_pps p) (aif_name m)) (sp_interface p)) &&
                 noinlinePure p &&
                 not (pkgHasImpure isDirtyImpureAct p) &&
                 all childOk (M.elems (sp_state_instances p))
      dirty_eligible_map = M.fromList
          [ (m_name, isDirtyElig m_name p)
          | p <- pkgs
          , let m_name = getModuleName p
          ]
        where
          isDirtyElig m_name p =
              let segs = M.findWithDefault [] m_name (ssys_mod_segments sim_system)
              in useDirtySkip &&
                 m_name /= top_mod_name &&
                 not (null segs) &&
                 length (sp_clock_domains p) == 1 &&
                 M.findWithDefault False m_name dirty_pure_map
      dirty_eligible = M.keysSet (M.filter id dirty_eligible_map)

      -- ----------
      -- build blocks

      -- build all blocks in parallel (largest-first to avoid parallel tail stragglers),
      -- keeping top_block at the head
      pkgWeight p = M.size (sp_local_defs p) + length (sp_rules p) * 4
      sorted_pkgs = sortOn (negate . pkgWeight) pkgs
      all_blocks = parMapNF (onePackageToBlock flags name_map full_dmap full_mmap call_map
                                               local_inst_maps mod_tick_edges dirty_eligible sim_system) sorted_pkgs
      (top_blocks, other_blocks) = partition (\b -> sb_name b == top_mod_name) all_blocks
      top_block    = case top_blocks of
                       (b:_) -> b
                       []    -> internalError "simMakeCBlocks: missing top_block"
      top_block_id = sb_id top_block

      -- ----------
      -- build schedules

      -- input clocks to the top-level module
      top_gates = [ gate | (AAI_Clock _ (Just gate)) <- sp_inputs top_pkg ]

      -- get and combine stmt lists for each clock edge
      stmt_infos =
        map (mkScheduleStmts flags (ssys_mod_segments sim_system) mod_tick_edges par_safe_mods
                 top_methods top_vmeth_set top_ameth_set top_gates
                 inst_map full_dmap full_mmap call_map)
            scheds
      stmt_map = M.unionsWith combineStmtGroups stmt_infos

      -- make the SimCCScheds from the stmt pairs in the map
      schedules = mapMaybe mkOneSchedule (M.toList stmt_map)

      -- make the SimCCClockGroups from the schedules
      clock_groups = map mkClockGroup scheds

      -- make the clk gate info
      gate_info = mkGateInfo pkg_map top_gates inst_map scheds

  in ((top_block:other_blocks), schedules, clock_groups, gate_info, top_block_id)

-- Get all of the AIds used by AActions, as well as
-- the AIds used by the defs of those AIds, etc.
getIds :: DefMap -> IdSet -> [AAction] -> IdSet
getIds def_map known [] = known
getIds def_map known (act:acts) =
  let known' = getExprIds False def_map known (aact_args act)
  in getIds def_map known' acts

-- Accumulate AIds used by an expression and its sub-expressions.
-- Recurse into (and count) WILL_FIRE signals if we are in the scheduler
-- Skip them (and don't count them) if we're not
getExprIds :: Bool -> DefMap -> IdSet -> [AExpr] -> IdSet
getExprIds _ _ known [] = known
getExprIds in_sched def_map known ((APrim _ _ _ args):es) =
  getExprIds in_sched def_map known (args ++ es)
getExprIds in_sched def_map known ((AMethCall _ _ _ args):es) =
  getExprIds in_sched def_map known (args ++ es)
getExprIds in_sched def_map known ((ATuple _ elems):es) =
  getExprIds in_sched def_map known (elems ++ es)
getExprIds in_sched def_map known ((ATupleSel _ e _):es) =
  getExprIds in_sched def_map known (e:es)
getExprIds in_sched def_map known ((ANoInlineFunCall _ _ _ args):es) =
  getExprIds in_sched def_map known (args ++ es)
getExprIds in_sched def_map known ((AFunCall _ _ _ _ args):es) =
  getExprIds in_sched def_map known (args ++ es)
-- don't recurse into enable or will fire signals
-- note that we mask the Id property when building the scheduler
-- because we need the will fire definitions there
getExprIds in_sched def_map known ((ASDef _ id):es) =
  if id `S.member` known ||
     isIdWillFire id && not (in_sched)
  then getExprIds in_sched def_map known es
  else let known' = id `S.insert` known
       in case M.lookup id def_map of
         (Just def) -> getExprIds in_sched def_map known' ((adef_expr def):es)
         Nothing    -> getExprIds in_sched def_map known' es
getExprIds in_sched def_map known (_:es) = getExprIds in_sched def_map known es

-- Collect ADef IDs needed to schedule a single rule's WILL_FIRE (target_wf),
-- stopping at any OTHER rule's WILL_FIRE (while still expanding method WILL_FIREs
-- such as DEF_WILL_FIRE_m = PORT_EN_m). Without this, when modular scheduling splits
-- higher-urgency rule r1 (Sched+Exec) and lower-urgency rule r2 (Sched) across
-- separate step_seg_k functions, r2 would re-evaluate and overwrite r1's WILL_FIRE
-- after r1 has already executed and mutated state, breaking conflict inhibition.
getRuleSchedExprIds :: AId -> S.Set AId -> DefMap -> IdSet -> [AExpr] -> IdSet
getRuleSchedExprIds _ _ _ known [] = known
getRuleSchedExprIds target_wf meth_wf_set def_map known ((APrim _ _ _ args):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (args ++ es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((AMethCall _ _ _ args):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (args ++ es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((ATuple _ elems):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (elems ++ es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((ATupleSel _ e _):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (e:es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((ANoInlineFunCall _ _ _ args):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (args ++ es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((AFunCall _ _ _ _ args):es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known (args ++ es)
getRuleSchedExprIds target_wf meth_wf_set def_map known ((ASDef _ id):es) =
  if id `S.member` known ||
     (isIdWillFire id && id /= target_wf && not (id `S.member` meth_wf_set))
  then getRuleSchedExprIds target_wf meth_wf_set def_map known es
  else let known' = id `S.insert` known
       in case M.lookup id def_map of
         (Just def) -> getRuleSchedExprIds target_wf meth_wf_set def_map known' ((adef_expr def):es)
         Nothing    -> getRuleSchedExprIds target_wf meth_wf_set def_map known' es
getRuleSchedExprIds target_wf meth_wf_set def_map known (_:es) =
  getRuleSchedExprIds target_wf meth_wf_set def_map known es

modMethWFSet :: ModMethMap -> String -> S.Set AId
modMethWFSet full_meth_map modtype =
  S.fromList [ mkIdWillFire r | (_, _, _, _, rs) <- M.elems (findModMeth full_meth_map modtype), r <- rs ]

-- Create the SimCCBlock for a SimPackage
onePackageToBlock :: Flags -> NameMap -> ModDefMap -> ModMethMap -> CallMap ->
                     M.Map String InstModMap -> M.Map (String, Int) (Bool, Bool) ->
                     S.Set String -> SimSystem -> SimPackage -> SimCCBlock
onePackageToBlock flags name_map full_dmap full_meth_map call_map
                  local_inst_maps mod_tick_edges dirty_eligible ss pkg =
  let
      -- ----------
      -- package fields

      class_name       = getModuleName pkg
      modId            = sp_name pkg
      rules            = sp_rules pkg
      iface            = sp_interface pkg
      def_map          = sp_local_defs pkg
      avinst_map       = sp_state_instances pkg
      noinline_insts   = sp_noinline_instances pkg
      method_order_map = sp_method_order_map pkg
      reset_list       = sp_reset_list pkg
      gate_map         = sp_gate_map pkg

      raw_defs   = M.elems def_map
      -- alphabetize the avis, by inst Id
      raw_avis   = let -- Ord on Id is broken, so use cmpIdByName
                       cmpFn a b = fst a `cmpIdByName` fst b
                   in  map snd $ sortBy cmpFn $ M.toList avinst_map

      -- ----------
      -- the SimCCBlock state info

      state      = map (mkState name_map) raw_avis ++
                   map (mkNoInlineState name_map) noinline_insts

      -- ----------
      -- public and private class defs (public defs are all defs needed
      -- to compute CAN_FIRE and WILL_FIRE signals.
      -- Sort by base name so the order doesn't depend on raw_defs' AId map
      -- order (AId's Ord follows run-dependent interned-FString order).
      all_defs = sortOn (getIdBaseString . snd) (map cvtADef raw_defs)
      cf_wf_ex = [ ASDef t i
                 | (t,i) <- all_defs
                 , (isFire i)
                 ]
      pub_ids  = getExprIds True def_map S.empty cf_wf_ex
      is_dirty_eligible = S.member class_name dirty_eligible
      (pub_defs0, pri_defs) = partition ((`S.member` pub_ids).snd) all_defs
      pub_defs = if is_dirty_eligible
                 then (dirtyFlagType, dirtyFlagId) : pub_defs0
                 else pub_defs0

      task_defs  = [ aid | d@(ADef aid _ (ATaskValue {}) _) <- raw_defs ]

      -- ----------
      -- instantiation parameters (module arguments)
      arg_defs   =
          let ains = [ (ai, name, isPort vainfo)
                     | (ai, vainfo) <- getSimPackageInputs pkg
                     , not (isClock vainfo || isReset vainfo)
                     , let name = getVArgInfoName vainfo
                     ]
              getType (AAI_Port (_,t)) = t
              getType ai = internalError ("onePackageToBlock: " ++
                                          "unexpected abs input: " ++
                                          ppReadable ai)
          in  [ (getType ai,n,ip) | (ai,n,ip) <- ains ]

      -- ----------
      -- gather all method ports
      meth_map  = findModMeth full_meth_map class_name
      meth_ens  = [ (aTBool, vName_to_id vn, vn)
                  | ((Just vn),_,_,_,_) <- M.elems meth_map
                  ]
      meth_args = concat [ ins | (_,ins,_,_,_) <- M.elems meth_map ]
      meth_rets = [ (rt, n, vn)
                  | (n, (_,_,(Just (rt,vn)),_,_)) <- M.toList meth_map
                  ]
      -- Sort by base name so the order doesn't depend on the AId map order
      -- (AId's Ord follows run-dependent interned-FString order).
      ports = sortOn (\(_,a,_) -> getIdBaseString a) (meth_ens ++ meth_args ++ meth_rets)

      -- ----------
      -- clock domains
      findClkDom aid [] = internalError $ "No domain for clock input: " ++ (ppReadable aid)
      findClkDom aid ((dom,aclks):rest) =
          if aid `elem` [i | (AClock (ASPort _ i) _) <- aclks]
          then dom
          else findClkDom aid rest
      domains = map fst (sp_clock_domains pkg)
      input_clks = [ (osc,dom)
                   | (AAI_Clock osc _) <- sp_inputs pkg
                   , let dom = findClkDom osc (sp_clock_domains pkg)
                   ]

      -- ----------
      -- rule functions (parallelized for large modules + O(R) grouping instead of O(R^2) unionsWith)
      -- For dirty-eligible modules with promoted boundary rules (executed outside step_seg_k),
      -- set DEF___bsc_dirty = 3 inside the promoted rule body so the module wakes immediately.
      seg_exec_id_set =
          if not is_dirty_eligible then S.empty
          else S.fromList
                 [ rid
                 | seg <- mod_segs
                 , Exec rid <- sms_nodes seg
                 , null (getIdQualString rid)
                 , not (isModSegId rid)
                 ]
      cvtRuleItem r =
          let rid = aRuleName r
              isPromoted = is_dirty_eligible && S.notMember rid seg_exec_id_set
          in (wpClockDomain (arule_wprops r),
              (rid, cvtARule isPromoted modId def_map method_order_map reset_list r))
      rule_pairs =
          let n = length rules
          in if n < 256
             then map cvtRuleItem rules
             else let chunkSz = max 32 ((n + 15) `div` 16)
                      splitC [] = []
                      splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                  in concat (parMapNF (map cvtRuleItem) (splitC rules))
      rule_fns = M.toList $ M.map reverse $
          foldl' (\m (clk, pair) -> M.insertWith (++) clk [pair] m) M.empty rule_pairs

      -- ----------
      -- method functions (parallelized for large modules + O(M) grouping)
      cvtMethItem m =
          case cvtIFace modId (sp_pps pkg) is_dirty_eligible
                        def_map meth_map method_order_map reset_list m of
            Just m' -> Just (wpClockDomain (aif_props m), (aif_name m, m'))
            Nothing -> Nothing
      meth_pairs =
          let n = length iface
          in if n < 256
             then mapMaybe cvtMethItem iface
             else let chunkSz = max 32 ((n + 15) `div` 16)
                      splitC [] = []
                      splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                  in concat (parMapNF (mapMaybe cvtMethItem) (splitC iface))
      method_fns = M.toList $ M.map reverse $
          foldl' (\m (clk, pair) -> M.insertWith (++) clk [pair] m) M.empty meth_pairs

      -- ----------
      -- output resets

      -- list of output resets and the AReset they are assigned
      output_resets = [ (rstId, arst) | (AIReset rstId arst _) <- iface ]

      -- find the output resets for a particulart AReset
      findOutputRsts arst = [ rstId | (rstId, arst') <- output_resets,
                                      arst' == arst ]

      -- ----------
      -- reset defs and functions

      rst_defs =  [ (aTBool, ae_objid (areset_wire port))
                  | (_,port) <- reset_list
                  ]

      rst_map :: M.Map AReset [(AId, AId)]
      rst_map =
          let edges = [ (rst, [(modId, portId)])
                          | avi <- raw_avis,
                            (ResetArg rstId, ASReset _ rst) <- getInstArgs avi,
                            -- confirm that the port is connected,
                            -- and get the port name
                            (rstId2, (Just portName, _))
                                <- input_resets (vRst (avi_vmi avi)),
                            rstId2 == rstId,
                            let modId = avi_vname avi,
                            -- XXX we only need the String part of the Id
                            let portId = vName_to_id portName
                      ]
          in  M.fromListWith (++) edges

      findRstMods rst_port = M.findWithDefault [] rst_port rst_map

      -- tuples of:
      --  * the numeric resetId
      --  * the wire name
      --  * the submodules which are reset by this wire
      --  * the output resets which are defined as this wire
      reset_instances =
          [ (rst_id, areset_wire port, findRstMods port, findOutputRsts port)
                | (rst_id, port) <- reset_list ]

      reset_fns = map (cvtReset is_dirty_eligible) reset_instances

      -- map from reset wire to the source module and output reset Id
      reset_out_ports =
          [ (wire, (mod_id, rst_id))
                | avi <- raw_avis,
                  let mod_id = avi_vname avi,
                  (rst_id, (wire, _, _)) <- getOutputResetPorts avi ]

      -- in case some resets are unused, filter the used resets
      reset_srcs =
          let used_rsts = map snd rst_defs
              isUsed (i, _) = i `elem` used_rsts
          in  filter isUsed reset_out_ports

      -- ----------
      -- names of input resets

      in_resets =
          -- is it overkill to check for ResetArg?
          -- we could just look for AAI_Reset in "sp_inputs pkg"
          [ port_id
              | (AAI_Reset port_id, ResetArg _) <- getSimPackageInputs pkg ]

      -- ----------
      -- Modular schedule segment functions (step_seg_k & step_reset_en)
      mod_segs = M.findWithDefault [] class_name (ssys_mod_segments ss)
      seg_rule_fns =
          if null mod_segs
          then []
          else
            let local_inst_map = M.findWithDefault M.empty class_name local_inst_maps
                isNotPrimLocal q m =
                    let inst = if null q then getIdQualString m else q ++ "." ++ getIdQualString m
                    in case M.lookup inst local_inst_map of
                         Just x  -> not (isPrimitiveModule x)
                         Nothing -> False
                lookupLocalCalls r =
                    let q = getIdQualString r
                    in case M.lookup q local_inst_map >>= \m -> M.lookup m call_map >>= M.lookup (unQualId r) of
                         Just cs -> filter (isNotPrimLocal q) cs
                         Nothing -> []
                dirtyRef  = ASDef dirtyFlagType dirtyFlagId
                dirtyVal0 = ASInt dummy_id dirtyFlagType (ilDec 0)
                dirtyVal2 = ASInt dummy_id dirtyFlagType (ilDec 2)
                dirtyBit0 = APrim dummy_id aTBool PrimExtract
                              [dirtyRef, ASInt dummy_id (ATBit 32) (ilDec 0), ASInt dummy_id (ATBit 32) (ilDec 0)]
                dirtyEq0  = APrim dummy_id aTBool PrimEQ [dirtyRef, dirtyVal0]
                dirtyShift = SFSAssign False dirtyFlagId
                               (APrim dummy_id aTBool PrimExtract
                                  [dirtyRef, ASInt dummy_id (ATBit 32) (ilDec 1), ASInt dummy_id (ATBit 32) (ilDec 1)])
                dirtyMarkBit1 = SFSAssign False dirtyFlagId
                                  (APrim dummy_id dirtyFlagType PrimOr [dirtyRef, dirtyVal2])
                mkSegFn seg =
                    let fn_name = "step_seg_" ++ show (sms_seg_idx seg)
                        me_inh_map = sms_me_inhibits seg
                        m_set = sms_meth_set seg
                        emitNode (Exec rid) =
                            case parseModSegId rid of
                              Just sub_k ->
                                let sub_inst = getIdQualString rid
                                    call_stmt = SFSFunctionCall (setIdQualString emptyId sub_inst)
                                                                ("step_seg_" ++ show sub_k) []
                                in [call_stmt]
                              Nothing ->
                                let wf = mkIdWillFire rid
                                    exec_stmts = if is_dirty_eligible
                                                 then [SFSRuleExec rid, dirtyMarkBit1]
                                                 else [SFSRuleExec rid]
                                in [SFSCond (ASDef (ATBit 1) wf) exec_stmts []]
                        emitNode (Sched qual_rid) =
                            let bit_type  = ATBit 1
                                cf        = mkIdCanFire qual_rid
                                wf        = mkIdWillFire qual_rid
                                unqual_wf = unQualId wf
                                inst      = getIdQualString qual_rid
                                modtype   = findInstMod local_inst_map inst
                                dmap      = findModDef full_dmap modtype
                                meth_wfs  = modMethWFSet full_meth_map modtype
                                ids       = S.toList $ getRuleSchedExprIds unqual_wf meth_wfs dmap S.empty [ASDef bit_type unqual_wf]
                                defs      = tsortADefs $ map (findDef dmap) ids
                                stmts     = map mkDefAssign defs
                                scopeFn s = if null inst then s else addScope inst s
                                qual_stmts0 = map scopeFn stmts
                                me_inhibitors = M.findWithDefault [] qual_rid me_inh_map
                                mkInhId i = if i `S.member` m_set then mkIdWillFire i else mkIdCanFire i
                                inhibit_ids = map mkInhId me_inhibitors
                                inhibit_expr = reduce PrimBOr (map (ASDef bit_type) inhibit_ids)
                                addInh base_e =
                                    case inhibit_expr of
                                      []    -> base_e
                                      [cfl] -> APrim dummy_id bit_type PrimBAnd
                                                 [base_e, APrim dummy_id bit_type PrimBNot [cfl]]
                                      _     -> internalError "mkSegFn: reduce produced >1"
                                updCF (SFSAssign p i e) | i == cf = SFSAssign p i (addInh e)
                                updCF d = d
                                qual_stmts2 = map updCF qual_stmts0
                                wf_rdys = [ (setIdQualString emptyId (getIdBaseString i_id), unQualId rm)
                                          | (i_id, rm) <- concatMap (aMethCalls . adef_expr) defs
                                          ]
                                rl_rdys = [ (setIdBase m fsEmpty, unQualId (mkRdyId m))
                                          | m <- lookupLocalCalls qual_rid
                                          ]
                                wf_rdy_set = S.fromList wf_rdys
                                rdy_calls = [ scopeFn (SFSMethodCall obj rdy [])
                                            | p@(obj, rdy) <- stableOrdNub rl_rdys
                                            , p `S.notMember` wf_rdy_set
                                            ]
                            in rdy_calls ++ qual_stmts2
                        -- Propagate dirty bit 1 from each distinct dirty-eligible child
                        -- AFTER all its step_seg_k() calls in this segment (outside stableOrdNub,
                        -- which would otherwise deduplicate away propagation for 2nd+ calls).
                        called_dirty_subs =
                            if not is_dirty_eligible then []
                            else stableOrdNub
                                   [ sub_inst
                                   | Exec rid <- sms_nodes seg
                                   , Just _ <- [parseModSegId rid]
                                   , let sub_inst = getIdQualString rid
                                   , Just cm <- [M.lookup sub_inst local_inst_map]
                                   , S.member cm dirty_eligible
                                   ]
                        sub_prop_stmts =
                            [ let sub_flag = ASDef dirtyFlagType (dirtyFlagId `inlineIdFrom` sub_inst)
                                  sub_b1 = APrim dummy_id dirtyFlagType PrimAnd [sub_flag, dirtyVal2]
                              in SFSAssign False dirtyFlagId
                                   (APrim dummy_id dirtyFlagType PrimOr [dirtyRef, sub_b1])
                            | sub_inst <- called_dirty_subs
                            ]
                        body0 = stableOrdNub (concatMap emitNode (sms_nodes seg)) ++ sub_prop_stmts
                        body = if is_dirty_eligible && not (null body0)
                               then [SFSCond dirtyBit0 body0 []]
                               else body0
                    in (mk_homeless_id fn_name, SimCCFn fn_name [] Nothing body)

                -- Reset EN/WF flags for all Action/ActionValue methods of this module
                -- and recursively for any modularized child instances.
                -- For dirty-eligible modules, also clear segment rule CAN_FIRE/WILL_FIRE
                -- flags so a mid-cycle wakeup (DEF___bsc_dirty 0 -> 3 via an Action method)
                -- after a skipped Sched segment can never execute a stale rule or inhibitor.
                own_meth_map = findModMeth full_meth_map class_name
                own_en_wf_stmts =
                    concat [ maybe [] (\v -> [SFSAssign True (vName_to_id v) aFalse]) men ++
                             [ SFSAssign False (mkIdWillFire r) aFalse | r <- rs ]
                           | (men, _, _, _, rs) <- M.elems own_meth_map
                           ]
                seg_exec_rule_ids =
                    if not is_dirty_eligible then []
                    else stableOrdNub
                           [ rid
                           | seg <- mod_segs
                           , Exec rid <- sms_nodes seg
                           , not (isModSegId rid)
                           ]
                seg_sched_rule_ids =
                    if not is_dirty_eligible then []
                    else stableOrdNub
                           [ rid
                           | seg <- mod_segs
                           , Sched rid <- sms_nodes seg
                           , rid `S.notMember` sms_meth_set seg
                           ]
                own_rule_fire_stmts =
                    [ SFSAssign False (mkIdWillFire rid) aFalse | rid <- seg_exec_rule_ids ] ++
                    [ SFSAssign False (mkIdCanFire rid) aFalse  | rid <- seg_sched_rule_ids ]
                child_reset_stmts =
                    [ SFSFunctionCall (avi_vname avi) "step_reset_en" []
                    | avi <- raw_avis
                    , let m_name = getVNameString (vName (avi_vmi avi))
                    , M.member m_name (ssys_mod_segments ss)
                    ]
                reset_en_body =
                    let inner = own_en_wf_stmts ++ own_rule_fire_stmts ++ child_reset_stmts
                    in if is_dirty_eligible
                       then [SFSCond dirtyEq0 [] (dirtyShift : inner)]
                       else inner
                reset_en_fn = (mk_homeless_id "step_reset_en",
                               SimCCFn "step_reset_en" [] Nothing reset_en_body)

                -- Modular per-domain tick functions: step_tick_pos_<d>(), step_tick_neg_<d>(), step_rst_tick_<d>()
                mod_ticks = M.findWithDefault [] class_name (ssys_mod_ticks ss)
                mkLocalTickCall is_pos (p_inst, (p_port, _)) =
                    case parseModTickId p_port of
                      Just cdom ->
                        let inst_name = getIdQualString p_inst
                            has_e = case M.lookup inst_name local_inst_map >>= \cm -> M.lookup (cm, cdom) mod_tick_edges of
                                      Just (hp, hn) -> if is_pos then hp else hn
                                      Nothing       -> False
                            fn = if is_pos then "step_tick_pos_" ++ show cdom else "step_tick_neg_" ++ show cdom
                        in if has_e then [SFSFunctionCall p_inst fn []] else []
                      Nothing ->
                        case doTickCall mod_tick_edges is_pos local_inst_map (p_inst, (p_port, AClock aTrue aTrue)) of
                          Just (_, calls) ->
                            [ SFSFunctionCall obj (getIdBaseString mid) (args ++ [aTrue])
                            | (obj, mid, args) <- calls
                            ]
                          Nothing -> []
                mkLocalRstTickCall (p_inst, p_clk) =
                    case parseModTickId p_clk of
                      Just cdom -> SFSFunctionCall p_inst ("step_rst_tick_" ++ show cdom) []
                      Nothing   -> SFSFunctionCall p_inst ("rst_tick_" ++ getIdBaseString p_clk) [aTrue]
                mkTickFns mt =
                    let d = smt_dom_idx mt
                        pos_stmts0 = concatMap (mkLocalTickCall True) (smt_prims mt)
                        neg_stmts0 = concatMap (mkLocalTickCall False) (smt_prims mt)
                        pos_stmts = if is_dirty_eligible && not (null pos_stmts0)
                                    then [SFSCond dirtyBit0 pos_stmts0 []]
                                    else pos_stmts0
                        neg_stmts = if is_dirty_eligible && not (null neg_stmts0)
                                    then [SFSCond dirtyBit0 neg_stmts0 []]
                                    else neg_stmts0
                        rst_stmts = map mkLocalRstTickCall (smt_prim_resets mt)
                        pos_fn = if null pos_stmts then []
                                 else let fn = "step_tick_pos_" ++ show d
                                      in [(mk_homeless_id fn, SimCCFn fn [] Nothing pos_stmts)]
                        neg_fn = if null neg_stmts then []
                                 else let fn = "step_tick_neg_" ++ show d
                                      in [(mk_homeless_id fn, SimCCFn fn [] Nothing neg_stmts)]
                        rst_fn = if null rst_stmts then []
                                 else let fn = "step_rst_tick_" ++ show d
                                      in [(mk_homeless_id fn, SimCCFn fn [] Nothing rst_stmts)]
                    in pos_fn ++ neg_fn ++ rst_fn
                tick_fns = concatMap mkTickFns mod_ticks
            in [(Nothing, reset_en_fn : (map mkSegFn mod_segs ++ tick_fns))]

      -- ----------
      -- Put it all together
      sim_block  = SimCCBlock (M.findWithDefault 0 class_name name_map)
                              class_name
                              (\ args -> (class_name, args))
                              domains
                              state
                              arg_defs
                              rst_defs
                              ports
                              pub_defs
                              pri_defs
                              (rule_fns ++ seg_rule_fns)
                              method_fns
                              reset_fns
                              task_defs
                              reset_srcs
                              in_resets
                              (map fst output_resets)
                              input_clks
                              gate_map
  in sim_block

-- Get the name of the SimPackage's module as a String
getModuleName :: SimPackage -> String
getModuleName pkg = getIdBaseString (sp_name pkg)

-- Get the SimCCBlock Id corresponding to a module name
modNameToSBId :: NameMap -> String -> SBId
modNameToSBId map name =
  case M.lookup name map of
     (Just sbid) -> sbid
     Nothing     -> internalError ("unknown block name: " ++ name)

-- Extract the values needed for SimCCBlock state from an AVInst
mkState :: NameMap -> AVInst -> (SBId,AId,[AExpr])
mkState name_map avinst =
  let inst_name = avi_vname avinst
      mod_info  = avi_vmi avinst
      sbid      = modNameToSBId name_map (getVNameString (vName mod_info))
      -- get the instantiation argument exprs
      iarg_pairs = getInstArgs avinst
      -- the only clk/rst, if any, are the defaults.
      -- drop them and only consider the other arguments
      iarg_pairs_no_clk =
          filter (\ (i,e) -> not (isClock i || isReset i) ) iarg_pairs
      -- just the exprs
      iarg_exprs_no_clk = map snd iarg_pairs_no_clk
      -- we do not check whether these exprs are static, because that was
      -- already checked both when generating .ba and when reading back in
  in  (sbid, inst_name, iarg_exprs_no_clk)

mkNoInlineState :: NameMap -> (String, String) -> (SBId, AId, [AExpr])
mkNoInlineState name_map (inst, mod) =
  let -- no position is ok, because we only use this as a lookup into
      -- the sb_map
      inst_name = mkId noPosition (mkFString inst)
      sbid = modNameToSBId name_map mod
      inst_args = []
  in  (sbid, inst_name, inst_args)


-- Convert an ADef into an (AType,AId) pair that is used by SimCCBlock
cvtADef :: ADef -> (AType,AId)
cvtADef (ADef aid ty expr _) = (ty,aid)

-- Convert a list of AActions into a list of SimCCFnStmts,
-- where the list also includes assignments for all
-- definitions used by the actions, and definitions used
-- by those definitions, etc.
-- (Takes a list of additional Ids whose defs should be sorted
-- along with the defs needed for any other values, say for an ActionValue,
-- which is unioned with the defs for the action part.)
cvtActions :: Id -> Id ->
              DefMap -> MethodOrderMap -> IdSet -> [AAction] -> [AId] ->
              [SimCCFnStmt]
cvtActions modId rId def_map method_order_map other_defs acts reset_ids =
  let
      -- get all ids for defs used in the actions
      action_ids = getIds def_map S.empty acts
      -- merge in the other defs (needed for, say, an ActionValue)
      ids = other_defs `S.union` action_ids

      -- get their defs
      defs = map (findDef def_map) (S.toList ids)

      -- order the defs and actions, and convert to statements
      -- XXX is it more efficient to pass in the whole def map,
      -- XXX than have this func make its own map of just the defs used?
      ordered_stmts =
          tsortActionsAndDefs modId rId method_order_map defs acts reset_ids
  in ordered_stmts

-- Convert a rule body into a SimCCFn
cvtARule :: Bool -> Id -> DefMap -> MethodOrderMap -> [(ResetId, AReset)] ->
            ARule -> SimCCFn
cvtARule markDirty modId def_map method_order_map reset_list
         (ARule rId _ _ wp _ acts _ _) =
  let name = getIdBaseString rId
      args = []
      reset_ids = map (ae_objid . areset_wire)
                      (mapMaybe (\n -> lookup n reset_list) (wpResets wp))
      body0 = cvtActions modId rId
                  def_map method_order_map S.empty acts reset_ids
      body = if markDirty
             then SFSAssign False dirtyFlagId (ASInt dummy_id dirtyFlagType (ilDec 3)) : body0
             else body0
  in SimCCFn name args Nothing body

-- Convert an interface method body into a SimCCFn
-- Some AIFace variants return Nothing, others
-- build a SimCCFn with the correct name, return type,
-- arguments and body.  As for a rule, the body includes
-- assignments for defs used by the method.
-- The method ports are handled specially, since they exist
-- in the ports sub-structure and may also appear as
-- arguments to the method.
cvtIFace :: Id -> [PProp] -> Bool ->
            DefMap -> MethMap -> MethodOrderMap -> [(ResetId, AReset)] ->
            AIFace -> Maybe SimCCFn
cvtIFace modId pps is_dirty_eligible def_map meth_map method_order_map reset_list m =
  do let name    = aif_name m
         inputs  = aIfaceArgs m
         args    = [ (t,i) | (i,t) <- inputs ]
         -- always_enabled methods need to forcibly check their ready signal
         -- for situations like gated clocks because we've disabled
         -- all errors when the user lies
         check_rdy ss =
             if ((isAlwaysEn pps name) && (aIfaceHasAction m))
             then -- we have to find the name of the port associated
                  -- with the RDY method
                  let rdy_id = mkRdyId (aif_name m)
                      mport = do (_,_,Just (_,vn),_,_) <- M.lookup rdy_id meth_map
                                 return $ ASPort aTBool (vName_to_id vn)
                 in case mport of
                      (Just prt) -> [SFSCond prt ss []]
                      Nothing    -> internalError ("cvtIFace: failed to locate RDY port "
                                                   ++ "for method " ++
                                                   (ppReadable rdy_id))
             else ss
         body = concatMap arule_actions (aIfaceRules m)
         -- is it enough to look at the method's wire props, not each rule's?
         -- it should be because the evaluator should ensure the entire method
         -- is in a single clock domain
         wp      = aIfaceProps m
         rst_ids = map (ae_objid . areset_wire)
                       (mapMaybe (\n -> lookup n reset_list) (wpResets wp))
     (men, ins, mr, _, ifcrules) <- M.lookup name meth_map
     let prt vn     = vName_to_id vn
         rt         = do { (t,_) <- mr; return t }
         en_stmts   = maybe [] (\vn -> [SFSAssign True (prt vn) aTrue]) men
         wf_stmts   = map (\i -> SFSAssign False (mkIdWillFire i) aTrue) ifcrules
         in_stmts   = map (\(t,i,vn) -> SFSAssign True (prt vn) (ASPort t i)) ins
         body_stmts =
           case mr of
             Just (t,vn) ->
               -- account for the possible return of an actionvalue result
               let -- the return def
                   ret_def  = aif_value m
                   ret_id   = adef_objid ret_def
                   ret_type = adef_type ret_def
                   -- the port name
                   port_id  = prt vn
                   -- find all the defs needed to compute the return value
                   def_map' = M.insert ret_id ret_def def_map
                   ret_expr = ASDef ret_type ret_id
                   val_ids = getExprIds False def_map' S.empty [ret_expr]
                   -- convert the body to SimCCFnStmts
                   ss = cvtActions modId name
                            def_map' method_order_map val_ids body rst_ids
                   -- find assignments to ret_def and replace with port_id
                   replaceRetDef (SFSAssign _ i e) | (i == ret_id) =
                     (SFSAssign True port_id e)
                   replaceRetDef (SFSAssignAction _ i a t) | (i == ret_id) =
                     (SFSAssignAction True port_id a t)
                   -- the assignment might be guarded by a reset
                   replaceRetDef (SFSCond c ts fs) =
                     (SFSCond c (map replaceRetDef ts) (map replaceRetDef fs))
                   replaceRetDef s = s
                   ss' = map replaceRetDef ss
                   -- at the end of the method, return the port value
                   ret_stmts = [ SFSReturn (Just (ASPort t port_id)) ]
               in
                   -- XXX This returns the stale port value in the case when
                   -- and always-enabled ActionValue method is called and its
                   -- ready is off (the user lied about it being always_en'd),
                   -- but, at that point, all bets are off anyway
                   check_rdy ss' ++ ret_stmts
             Nothing -> check_rdy $
                        cvtActions modId name
                            def_map method_order_map S.empty body rst_ids
         dirty_stmts =
             if is_dirty_eligible && aIfaceHasAction m
             then [SFSAssign False dirtyFlagId (ASInt dummy_id dirtyFlagType (ilDec 3))]
             else []
         all_stmts  = concat [en_stmts, wf_stmts, dirty_stmts, in_stmts, body_stmts]
     return $ SimCCFn (getIdBaseString name) args rt all_stmts

cvtReset :: Bool -> (ResetId, AExpr, [(AId,AId)], [AId]) -> SimCCFn
cvtReset is_dirty_eligible (rst_num, port, inst_ports, output_resets) =
  let rstval_id  = mk_homeless_id "rst_in"
      rstval_ref = ASPort aTBool rstval_id
      dirty_rst  = if is_dirty_eligible
                   then [SFSAssign False dirtyFlagId (ASInt dummy_id dirtyFlagType (ilDec 3))]
                   else []
      body    = [ SFSAssign True (ae_objid port) rstval_ref ] ++
                dirty_rst ++
                [ SFSFunctionCall inst (mkResetFnName rst) [rstval_ref]
                      | (inst, rst) <- inst_ports ] ++
                [ SFSOutputReset outRstId rstval_ref
                      | outRstId <- output_resets ]
  in  SimCCFn (mkResetFnName (ae_objid port))
              [(aTBool, rstval_id)] Nothing body

-- Create the assignment for a def
mkDefAssign :: ADef -> SimCCFnStmt
mkDefAssign (ADef id _ expr _) = SFSAssign False id expr

buildEnWFZeroStmts :: [(Maybe AId,[AId])] -> [SimCCFnStmt]
buildEnWFZeroStmts xs =
    concat [ en_stmts ++ wf_stmts
           | (men,wfs) <- xs
           , let en_stmts = map (assign True) (maybeToList men)
           , let wf_stmts = map (assign False) wfs
           ]
  where assign is_port i= addScope top_blk_name (SFSAssign is_port i aFalse)

doTickCall :: M.Map (String, Int) (Bool, Bool) -> Bool -> InstModMap -> (AId, (AId,AClock)) ->
              Maybe (AClock, [(AId,AId,[AExpr])])
doTickCall mod_tick_edges is_posedge inst_map (inst_id, (port, clk)) =
  case parseModTickId port of
    Just domIdx ->
      let inst_name = getIdQualString inst_id
          prim_type = case M.lookup inst_name inst_map of
                        (Just t) -> t
                        Nothing  -> internalError $ "unknown modular instance: " ++ inst_name
          has_e = case M.lookup (prim_type, domIdx) mod_tick_edges of
                    Just (hp, hn) -> if is_posedge then hp else hn
                    Nothing       -> False
          fn_name = if is_posedge
                    then "step_tick_pos_" ++ show domIdx
                    else "step_tick_neg_" ++ show domIdx
      in if has_e
         then Just (clk, [(inst_id, mk_homeless_id fn_name, [])])
         else Nothing
    Nothing ->
      let inst_name = getIdString inst_id
          port_name = getIdBaseString port
          prim_type = case M.lookup inst_name inst_map of
                        (Just t) -> t
                        Nothing  -> internalError $ "unknown instance: " ++ inst_name
          prim_entry = find (\(n,_,_,_) -> (n == prim_type)) primMap
          tick_list =
            case prim_entry of
              (Just (_,_,_,l)) -> if is_posedge
                                  then filter tickIsPos l
                                  else filter tickIsNeg l
              Nothing  -> internalError $ "unknown primitive: " ++ prim_type
          port_tick = find (\t -> (tickElem t) == port_name) tick_list
      in case port_tick of
           (Just (Both _)) -> Just (clk, [(inst_id, port, [aSBool is_posedge])])
           (Just (Pos _))  -> Just (clk, [(inst_id, port, [aTrue])])
           (Just (Neg _))  -> Just (clk, [(inst_id, port, [aFalse])])
           Nothing         -> Nothing

buildTickStmts :: M.Map (String, Int) (Bool, Bool) -> Bool -> InstModMap -> [(AId, (AId,AClock))] -> [SimCCFnStmt]
buildTickStmts mod_tick_edges is_posedge inst_map prims =
  let ticks = mapMaybe (doTickCall mod_tick_edges is_posedge inst_map) prims
      sorted_ticks = sortTickCalls ticks
  in  concatMap mkTickStmt sorted_ticks

sortTickCalls :: [(AClock, [(AId,AId,[AExpr])])] ->
                 [(AClock, [(AId,AId,[AExpr])])]
sortTickCalls ticks =
  let
      -- join ticks for the same clock
      grouped_ticks_map = M.fromListWith (++) ticks

      findCalls clk =
          case (M.lookup clk grouped_ticks_map) of
              Just calls -> (clk, calls)
              Nothing -> internalError ("sortTickCalls: missing from map: " ++
                                        ppReadable clk)

      clocks = M.keys grouped_ticks_map
      -- map from a gate to its clock
      clock_map =
          let mkEdge clk = case (aclock_gate clk) of
                               (AMGate _ modId _) -> Just (modId, [clk])
                               (ASPort _ objId)   -> Just (mk_homeless_id (getIdQualString objId), [clk])
                               _ -> Nothing
              es = mapMaybe mkEdge clocks
          in  M.fromListWith (++) es

      -- for a set of ticks, find the Ids of the submods that are ticked
      getModIds calls = map fst3 calls

      -- make the tsort edges
      mkEdge (clk, calls) =
          let mods = getModIds calls
              clocks = concat (mapMaybe (\i -> M.lookup i clock_map) mods)
          in  (clk, clocks)
      edges = map mkEdge (M.toList grouped_ticks_map)
  in  case (tsort edges) of
        Left is -> internalError ("sortTickCalls: cyclic " ++ ppReadable is)
        Right is -> map findCalls (reverse is)

-- map from an edge of a clock expression to schedule stmts, tick calls, etc.
data SchedStmtGroup = SchedFns { sched_stmts :: [SimCCFnStmt]
                               , sched_ticks :: [SimCCFnStmt]
                               , sched_after :: [SimCCFnStmt]
                               }
type SchedStmtMap = M.Map (TickDirection AExpr) SchedStmtGroup

combineStmtGroups :: SchedStmtGroup -> SchedStmtGroup -> SchedStmtGroup
combineStmtGroups (SchedFns a1 b1 c1) (SchedFns a2 b2 c2) =
    SchedFns (a1 ++ a2) (b1 ++ b2) (c1 ++ c2)

-- Convert a SimSchedule into a map from clock edges to pairs of
-- schedule statements and tick statements.
mkScheduleStmts :: Flags -> M.Map String [SimModSegment] ->
                   M.Map (String, Int) (Bool, Bool) -> S.Set String ->
                   [AIFace] -> S.Set AId -> S.Set AId -> [AId] ->
                   InstModMap -> ModDefMap -> ModMethMap -> CallMap ->
                   SimSchedule -> SchedStmtMap
mkScheduleStmts flags mod_segs mod_tick_edges par_safe_mods top_ifc top_vmeth_set top_ameth_set top_gates
                inst_map full_def_map full_meth_map call_map sim_sched =
  let sched_order = ss_sched_order sim_sched
      disjoint_map = ss_disjoint_rules_db sim_sched
      -- This should be a list of one element
      domain_infos = M.toList (ss_domain_info_map sim_sched)

      clk_expr = aclock_osc (ss_clock sim_sched)

      rules = concatMap (di_rules . snd) domain_infos
      lookupMethods r = do mod   <- M.lookup (getIdQualString r) inst_map
                           calls <- M.lookup mod call_map
                           M.lookup (unQualId r) calls
      calls_by_rule = M.fromList $
                      [ (r, maybe [] id (lookupMethods r))
                      | r <- (rules ++ (S.toList top_ameth_set)) -- XXX unnecessary conversion
                      ]
      isNotPrimitive q m =
        let inst = if (null q)
                   then getIdQualString m
                   else q ++ "." ++ (getIdQualString m)
        in  case M.lookup inst inst_map of
              (Just x) -> not (isPrimitiveModule x)
              Nothing  -> internalError $ "bad instance: " ++ (ppReadable m)
      non_prim_calls = M.mapWithKey
                        (\r -> (filter (isNotPrimitive (getIdQualString r))))
                        calls_by_rule

      -- partition sched_order into early_sched_order and edge_sched_order
      early_set = S.fromList (ss_early_rules sim_sched)
      isEarlyNode (Exec rid)  = rid `S.member` early_set
      isEarlyNode (Sched rid) = rid `S.member` early_set
      (early_sched_order, edge_sched_order) = partition isEarlyNode sched_order

      -- build the schedule statements
      sched_ME_inhibits =
          mkMERuleInhibits top_vmeth_set sched_order disjoint_map
      sched_conflicts =
          case (ss_schedule sim_sched) of
            (ASchedule [ASchedEsposito cs] _) -> cs
            (ASchedule as _) ->
                internalError ("mkScheduleStmts: as = " ++ ppReadable as)
      gate_substs = mkGateSubstMap top_gates $
                        concatMap (di_clock_substs . snd) domain_infos
      mkStmt = mkSchedStmts top_ifc top_vmeth_set top_ameth_set
                            inst_map full_def_map full_meth_map non_prim_calls
                            gate_substs sched_conflicts sched_ME_inhibits
      parConcatMkStmt ns =
          let n = length ns
          in if n < 512
             then concatMap mkStmt ns
             else let chunkSz = max 64 ((n + 15) `div` 16)
                      splitChunks [] = []
                      splitChunks xs = let (h, t) = splitAt chunkSz xs in h : splitChunks t
                  in concat (parMapNF (concatMap mkStmt) (splitChunks ns))
      -- Group contiguous runs of >= 8 independent modular segment calls into
      -- SFSParBatch for opt-in multi-threaded simulation (BSC_SIM_THREADS > 1).
      -- When BSC_SIM_THREADS is unset or <= 1, SFSParBatch runs sequentially with 0 threads.
      parBatchMinSize = 8 :: Int
      instPrefixes s = go "" s
        where go acc rest =
                case break (== '.') rest of
                  (_, "")      -> []
                  (w, _:rest') ->
                    let p = if null acc then w else acc ++ "." ++ w
                    in p : go p rest'
      instConflicts inst_s insts prefs =
          S.member inst_s insts || S.member inst_s prefs ||
          any (`S.member` insts) (instPrefixes inst_s)
      addInstPath inst_s (insts, prefs) =
          (S.insert inst_s insts, foldl' (flip S.insert) prefs (instPrefixes inst_s))

      parSegInst (Exec rid) | isModSegId rid =
          let inst_s = getIdQualString rid
          in case M.lookup inst_s inst_map of
               Just m | S.member m par_safe_mods -> Just inst_s
               _ -> Nothing
      parSegInst _ = Nothing

      -- Count par-eligible modular Exec nodes; if fewer than parBatchMinSize exist,
      -- no SFSParBatch can be formed from edge_sched_order, so skip levelization entirely.
      parNodeCount = length [ () | n <- edge_sched_order, isJust (parSegInst n) ]

      -- Levelize par-eligible modular Exec nodes via dense-Int O((V+E) log V) Kahn's BFS
      -- while keeping all non-par nodes (Sched + non-modular Exec) in their exact original
      -- order. Each ready wave from rPar is guaranteed to be an antichain (zero edges
      -- between any two nodes in the wave), so batching within a wave only needs to check
      -- disjoint instance paths (no sched_adj map needed!).
      levelizeAndGroup ns =
          let nCount = length ns
              nodeArr = A.listArray (0, nCount - 1) ns
              idxMap  = M.fromList (zip ns [(0 :: Int)..])
              parInstArr = A.listArray (0, nCount - 1) (map parSegInst ns)
              isParIdx i = isJust (parInstArr A.! i)
              nonParIdxs = [ i | i <- [0 .. nCount - 1], not (isParIdx i) ]
              addEdge m u v = IM.insertWith IS.union u (IS.singleton v) m
              outMap0 = foldl' (\m (u, v) -> addEdge m u v) IM.empty
                               (zip nonParIdxs (drop 1 nonParIdxs))
              outMap = foldl' (\m (vNode, us) ->
                                 case M.lookup vNode idxMap of
                                   Nothing -> m
                                   Just vi ->
                                     foldl' (\acc uNode ->
                                               case M.lookup uNode idxMap of
                                                 Just ui | ui /= vi -> addEdge acc ui vi
                                                 _ -> acc)
                                            m us)
                              outMap0
                              (ss_sched_graph sim_sched)
              incDeg m v =
                  let d = IM.findWithDefault (0 :: Int) v m + 1
                  in d `seq` IM.insert v d m
              inDeg0 = IM.foldl' (\acc vs -> IS.foldl' incDeg acc vs)
                                 (IM.fromDistinctAscList [ (i, 0 :: Int) | i <- [0 .. nCount - 1] ])
                                 outMap
              initReady = [ i | i <- [0 .. nCount - 1], IM.findWithDefault 0 i inDeg0 == 0 ]
              (rParList0, rSeqList0) = partition isParIdx initReady
              rPar0 = IS.fromDistinctAscList rParList0
              rSeq0 = IS.fromDistinctAscList rSeqList0
              release degs rP rS vs =
                  IS.foldl' (\(dMap, pSet, sSet) v ->
                               let d' = IM.findWithDefault 1 v dMap - 1
                                   dMap' = d' `seq` IM.insert v d' dMap
                               in if d' == 0
                                  then if isParIdx v
                                       then (dMap', IS.insert v pSet, sSet)
                                       else (dMap', pSet, IS.insert v sSet)
                                  else (dMap', pSet, sSet))
                            (degs, rP, rS) vs
              -- Round-robin interleave a ready wave across distinct instances, then split
              -- into maximal pairwise-disjoint instance batches (each wave is an antichain).
              batchWave waveIdxs =
                  let grouped = M.elems $ M.fromListWith (++)
                                  [ (fromMaybe "" (parInstArr A.! i), [i]) | i <- reverse waveIdxs ]
                      rr [] = []
                      rr gs = let heads = [ h | (h:_) <- gs ]
                                  tails = [ t | (_:t) <- gs, not (null t) ]
                              in heads ++ rr tails
                      ordered = rr grouped
                      flushBatch bRev =
                          let bs = map (nodeArr A.!) (reverse bRev)
                          in if length bs >= parBatchMinSize
                             then [Right bs]
                             else if null bs then [] else [Left bs]
                      goBatch bRev _ _ [] = flushBatch bRev
                      goBatch bRev insts prefs (i:rest) =
                          let inst_s = fromMaybe "" (parInstArr A.! i)
                          in if not (instConflicts inst_s insts prefs)
                             then let (insts', prefs') = addInstPath inst_s (insts, prefs)
                                  in goBatch (i:bRev) insts' prefs' rest
                             else let (insts1, prefs1) = addInstPath inst_s (S.empty, S.empty)
                                  in flushBatch bRev ++ goBatch [i] insts1 prefs1 rest
                  in goBatch [] S.empty S.empty ordered
              -- Merge adjacent Left groups so parConcatMkStmt processes long sequential runs together
              mergeLefts [] = []
              mergeLefts (Left xs : Left ys : rest) = mergeLefts (Left (xs ++ ys) : rest)
              mergeLefts (g : rest) = g : mergeLefts rest
              go degs rPar rSeq seqRev acc
                | not (IS.null rPar) =
                    let acc0 = if null seqRev then acc else Left (reverse seqRev) : acc
                        wave = IS.toAscList rPar
                        (degs', rPar', rSeq') =
                          foldl' (\(dM, pS, sS) i ->
                                    case IM.lookup i outMap of
                                      Nothing -> (dM, pS, sS)
                                      Just vs -> release dM pS sS vs)
                                 (degs, IS.empty, rSeq) wave
                        groups = batchWave wave
                    in go degs' rPar' rSeq' [] (reverse groups ++ acc0)
                | not (IS.null rSeq) =
                    let (i0, rSeqRest) = IS.deleteFindMin rSeq
                        (degs', rPar', rSeq') =
                          case IM.lookup i0 outMap of
                            Nothing -> (degs, rPar, rSeqRest)
                            Just vs -> release degs rPar rSeqRest vs
                    in go degs' rPar' rSeq' (nodeArr A.! i0 : seqRev) acc
                | otherwise =
                    let accFinal = if null seqRev then acc else Left (reverse seqRev) : acc
                    in mergeLefts (reverse accFinal)
          in go inDeg0 rPar0 rSeq0 [] []

      emitEdgeNodes ns =
          if parNodeCount < parBatchMinSize
          then parConcatMkStmt ns
          else concatMap emitGroup (levelizeAndGroup ns)
        where
          emitGroup (Left seqNs)  = parConcatMkStmt seqNs
          emitGroup (Right parNs) = [SFSParBatch (concatMap mkStmt parNs)]

      -- Batch independent disjoint SFSFunctionCall statements (step_reset_en / step_tick_pos_*)
      batchDisjointCalls extractInst stmts = goSeq [] stmts
        where
          flushPar parRev =
              let ps = reverse parRev
              in if length ps >= parBatchMinSize then [SFSParBatch ps] else ps
          goSeq seqRev [] = reverse seqRev
          goSeq seqRev (s:rest) =
              case extractInst s of
                Just inst_s ->
                  let (insts1, prefs1) = addInstPath inst_s (S.empty, S.empty)
                  in reverse seqRev ++ goPar [s] insts1 prefs1 rest
                Nothing -> goSeq (s:seqRev) rest
          goPar parRev _ _ [] = flushPar parRev
          goPar parRev insts prefs (s:rest) =
              case extractInst s of
                Just inst_s
                  | not (instConflicts inst_s insts prefs) ->
                      let (insts', prefs') = addInstPath inst_s (insts, prefs)
                      in goPar (s:parRev) insts' prefs' rest
                  | otherwise ->
                      let (insts1, prefs1) = addInstPath inst_s (S.empty, S.empty)
                      in flushPar parRev ++ goPar [s] insts1 prefs1 rest
                Nothing -> flushPar parRev ++ goSeq [s] rest

      (pos_rule_stmts, neg_rule_stmts) =
          if (ss_posedge sim_sched)
          then (stableOrdNub (emitEdgeNodes edge_sched_order), [])
          else ([], stableOrdNub (emitEdgeNodes edge_sched_order))
      (after_posedge_stmts, after_negedge_stmts) =
          if (ss_posedge sim_sched)
          then (stableOrdNub (parConcatMkStmt early_sched_order), [])
          else ([], stableOrdNub (parConcatMkStmt early_sched_order))

      -- determine all ids used in the schedule (parallelized for large schedules)
      all_sched_stmts = pos_rule_stmts ++ neg_rule_stmts ++
                        after_posedge_stmts ++ after_negedge_stmts
      used_ids =
          let n = length all_sched_stmts
          in if n < 1024
             then S.fromList (concatMap defs_read all_sched_stmts)
             else let chunkSz = max 256 ((n + 15) `div` 16)
                      splitC [] = []
                      splitC xs = let (h, t) = splitAt chunkSz xs in h : splitC t
                  in S.unions (parMapNF (S.fromList . concatMap defs_read) (splitC all_sched_stmts))
      isUsedId i = (i `inlineIdFrom` top_blk_name) `S.member` used_ids

      -- build the enable-zeroing statements
      schedule_rules = [ i | (Exec i) <- edge_sched_order ]
      getMeths r = do ms <- M.lookup r non_prim_calls
                      let inst = getIdQualString r
                          qms = [ addToQual inst m | m <- ms ]
                      return qms
      schedule_methods = stableOrdNub $ concat $ mapMaybe getMeths schedule_rules
      getEnWFPort m =
        do let inst = getIdQualString m
           mod <- M.lookup inst inst_map
           let meth_map = findModMeth full_meth_map mod
           (e,_,_,_,rs) <- M.lookup (unQualId m) meth_map
           let en = do v <- e
                       return $ (vName_to_id v) `inlineIdFrom` inst
               wfs = [ (mkIdWillFire i) `inlineIdFrom` inst | i <- rs ]
               init_port = (keepFires flags) || (any isUsedId ((maybeToList en) ++ wfs))
           if init_port then return (en,wfs) else Nothing

      schedule_enables = mapMaybe getEnWFPort schedule_methods

      -- For modularized submodule instances referenced on this clock edge,
      -- call step_reset_en() at the start of the cycle so local EN/WF flags are clean.
      seg_insts_this_edge =
          stableOrdNub [ getIdQualString rid
                       | Exec rid <- edge_sched_order
                       , isModSegId rid
                       , let inst_s = getIdQualString rid
                       , case M.lookup inst_s inst_map of
                           Just m  -> M.member m mod_segs
                           Nothing -> False
                       ]
      mod_reset_en_stmts_raw =
          [ addScope top_blk_name
              (SFSFunctionCall (setIdQualString emptyId inst_s) "step_reset_en" [])
          | inst_s <- seg_insts_this_edge
          ]
      -- step_reset_en() and step_tick_pos/neg_*() only touch local EN/WF flags and
      -- synchronous primitives (never foreign/display/task calls), so any pairwise-disjoint
      -- modular instances are 100% safe to execute in parallel under BSC_SIM_THREADS > 1.
      extractDisjointModCall pfx (SFSFunctionCall obj fn [])
          | pfx `isPrefixOf` fn =
              let q0 = getIdQualString obj
                  q  = if "top." `isPrefixOf` q0 then drop 4 q0
                       else if q0 == "top" then "" else q0
              in if null q then Nothing else Just q
      extractDisjointModCall _ _ = Nothing
      mod_reset_en_stmts =
          batchDisjointCalls (extractDisjointModCall "step_reset_en") mod_reset_en_stmts_raw

      (pos_enable_stmts, neg_enable_stmts) =
          if (ss_posedge sim_sched)
          then (buildEnWFZeroStmts schedule_enables ++ mod_reset_en_stmts, [])
          else ([], buildEnWFZeroStmts schedule_enables ++ mod_reset_en_stmts)

      -- build the tick statements
      prims = concatMap (di_prims . snd) domain_infos
      pos_tick_stmts =
          batchDisjointCalls (extractDisjointModCall "step_tick_pos_")
            (buildTickStmts mod_tick_edges True inst_map prims)
      neg_tick_stmts =
          batchDisjointCalls (extractDisjointModCall "step_tick_neg_")
            (buildTickStmts mod_tick_edges False inst_map prims)

      -- build the conditional reset tick stmts
      top_gate_set = S.fromList top_gates
      inst_clk_map = M.fromList [((i,c), ac) | (i,(c,ac)) <- prims]
      addGateInfo (inst,clk) =
          let gate = case M.lookup (inst,clk) inst_clk_map of
                       Just ac ->
                           -- if this is a top-level input, replace with True
                           case (aclock_gate ac) of
                             -- XXX might be cheaper to test that the Id
                             -- XXX qualifier is empty?
                             (ASPort _ portId) | portId `S.member` top_gate_set
                               -> aTrue
                             g -> g
                       Nothing -> internalError $ "mkScheduleStmts: no primitive info for " ++ (ppReadable inst) ++ " with clock " ++ (ppReadable clk)
          in (inst,clk,gate)
      prims_with_reset = concatMap (di_prim_resets . snd) domain_infos
      reset_info = map addGateInfo prims_with_reset
      reset_tick_stmt = mkResetTickStmt reset_info

      -- combine the statements for each edge direction
      pos_stmt_group =
          SchedFns { sched_stmts = pos_enable_stmts ++ pos_rule_stmts
                   , sched_ticks = pos_tick_stmts ++ [reset_tick_stmt]
                   , sched_after = after_posedge_stmts
                   }
      neg_stmt_group =
          SchedFns { sched_stmts = neg_enable_stmts ++ neg_rule_stmts
                   , sched_ticks = neg_tick_stmts
                   , sched_after = after_negedge_stmts
                   }
      edge_stmt_list = [ (Pos clk_expr, pos_stmt_group)
                       , (Neg clk_expr, neg_stmt_group)
                       ]
  in M.fromList edge_stmt_list

-- build a SimCCSched from an edge and sched and tick statement lists
mkOneSchedule :: ((TickDirection AExpr), SchedStmtGroup) -> Maybe SimCCSched
mkOneSchedule (clk, ssg) =
  let clk_expr      = tickElem clk
      is_posedge    = ((Pos clk_expr) == clk)
      fn_name       = mkSchedName (clk_expr, is_posedge, False)
      after_fn_name = mkSchedName (clk_expr, is_posedge, True)
      edge_stmts    = (sched_stmts ssg) ++ (sched_ticks ssg)
      edge_fn       = SimCCFn fn_name [] Nothing edge_stmts
      after_fn      = case (sched_after ssg) of
                        [] -> Nothing
                        xs -> Just $ SimCCFn after_fn_name [] Nothing xs
  in if (null edge_stmts)
     then Nothing
     else Just (SimCCSched { sched_clock    = clk_expr
                           , sched_posedge  = is_posedge
                           , sched_fn       = edge_fn
                           , sched_after_fn = after_fn
                           })

-- build a SimSchedule based on the clocks and instances in a SimSchedule
mkClockGroup :: SimSchedule -> SimCCClockGroup
mkClockGroup ss = let aclk  = ss_clock ss
                      insts = concatMap di_domains (M.elems (ss_domain_info_map ss))
                  in SimCCClockGroup aclk insts

mkGateInfo :: PackageMap -> [AId] -> InstModMap -> [SimSchedule] ->
              SimCCGateInfo
mkGateInfo pkg_map top_gates inst_map scheds =
  let
      -- --------------------
      -- The SimSchedule contains a substitution mapping from gates in the
      -- modules (with fully qualified hierarchy) to the real source of the
      -- gate (a primitive, also with fully qualified hierarchy)

      getDomainGateSubsts sched =
          let
              -- This should be a list of one element
              domain_infos = M.toList (ss_domain_info_map sched)
          in
              mkGateSubstMap top_gates $
                  concatMap (di_clock_substs . snd) domain_infos

      -- the full substitution map for the system
      gateSubsts = M.unions (map getDomainGateSubsts scheds)

      -- --------------------
      -- The individual SimBlocks will not have fully qualified hierarchical
      -- names, so we the following functions to add that hierarchy

      qualifyId :: String -> AId -> AId
      qualifyId inst i =
          let q_str = getIdQualString i
              q_str' = if (q_str == "")
                       then inst
                       else inst ++ "." ++ q_str
          in  setIdQualString i q_str'

      qualifyGate :: String -> AExpr -> AExpr
      qualifyGate inst (AMGate t oid cid) =
          (AMGate t (qualifyId inst oid) cid)
      qualifyGate inst (ASPort t g) = (ASPort t (qualifyId inst g))
      qualifyGate inst e | isTrue e = e
      qualifyGate inst e =
          internalError ("qualifyGate: unexpected expr " ++ ppReadable e)

      -- --------------------

      mkOneGateInfo :: String -> (Int, AExpr) -> (Int, Either Bool AId)
      mkOneGateInfo inst (num, gate) =
          let qual_gate = qualifyGate inst gate
          in  case (M.lookup qual_gate gateSubsts) of
                Just (ASPort _ portId) -> (num, Right portId)
                Just gate_expr | isTrue gate_expr -> (num, Left True)
                Just gate_expr | isFalse gate_expr -> (num, Left False)
                Just gate_expr -> internalError
                                      ("mkOneGateInfo: unexpected src: " ++
                                       show gate_expr)
                Nothing ->
                    --internalError ("mkOneGateInfo: " ++ ppReadable qual_gate)
                    -- This occurs if the clock is instantiated with noClock
                    -- XXX Consider eliminating this by having mergeSched
                    -- XXX include info for the noClock domain?
                    (num, Left False) -- XXX True?

      mkGateInfo :: (String, String) ->
                    Maybe (String, [(Int, Either Bool AId)])
      mkGateInfo (inst, mod) =
          let modId = mk_homeless_id mod
          in  case (M.lookup modId pkg_map) of
                Just pkg ->
                    let gate_map = zip [0..] (sp_gate_map pkg)
                    in  Just (inst, map (mkOneGateInfo inst) gate_map)
                _ | isPrimitiveModule mod -> Nothing
                _ -> internalError ("mkGateInfo: " ++ mod ++ "\n" ++
                                    ppReadable (M.keys pkg_map))
  in
      mapMaybe mkGateInfo (M.toList inst_map)

-- apply a binary primitive to a list to reduce it to a singleton
reduce :: PrimOp -> [AExpr] -> [AExpr]
reduce prim []      = []
reduce prim [e]     = [e]
reduce prim [e1,e2] = [APrim dummy_id (ae_type e1) prim [e1,e2]]
reduce prim es      = reduce prim (concatMap (reduce prim) (pairs es))
  where pairs []         = []
        pairs [x]        = [[x]]
        pairs (x:y:rest) = [[x,y]] ++ (pairs rest)

-- functions for adding instance scope to Id qualifiers when inlining
inlineIdFrom :: Id -> String -> Id
inlineIdFrom aid scope = addToQual scope aid

inlineExprFrom :: AExpr -> String -> AExpr
inlineExprFrom expr scope = mapExprIds (`inlineIdFrom` scope) expr

mapExprIds :: (AId -> AId) -> AExpr -> AExpr
mapExprIds fn expr = mapAExprs (aIdFnToAExprFn fn) expr

mapActionIds :: (AId -> AId) -> AAction -> AAction
mapActionIds fn act = mapAActions (aIdFnToAActionFn fn) act

addScope :: String -> SimCCFnStmt -> SimCCFnStmt
-- if the scope is empty, do nothing
addScope "" x = x
addScope scope (SFSDef p (ty,aid) (Just v)) =
  let aid' = aid `inlineIdFrom` scope
      v'   = v `inlineExprFrom` scope
  in SFSDef p (ty, aid') (Just v')
addScope scope (SFSDef p (ty,aid) Nothing) =
  let aid' = aid `inlineIdFrom` scope
  in SFSDef p (ty, aid') Nothing
addScope scope (SFSAssign p aid v) =
  let aid' = aid `inlineIdFrom` scope
      v'   = v `inlineExprFrom` scope
  in SFSAssign p aid' v'
addScope scope (SFSAction action) =
  SFSAction (mapActionIds (`inlineIdFrom` scope) action)
addScope scope (SFSAssignAction p aid action ty) =
  let aid' = aid `inlineIdFrom` scope
      action' = mapActionIds (`inlineIdFrom` scope) action
  in SFSAssignAction p aid' action' ty
addScope scope (SFSRuleExec rid) =
  let rid'  = rid `inlineIdFrom` scope
  in SFSRuleExec rid'
addScope scope (SFSCond cond ts fs) =
  let cond' = cond `inlineExprFrom` scope
      ts' = map (addScope scope) ts
      fs' = map (addScope scope) fs
  in SFSCond cond' ts' fs'
addScope scope (SFSMethodCall obj meth args) =
  let obj' = obj `inlineIdFrom` scope
      args' = map (`inlineExprFrom` scope) args
  in SFSMethodCall obj' meth args'
addScope scope (SFSFunctionCall obj func args) =
  let obj' = obj `inlineIdFrom` scope
      args' = map (`inlineExprFrom` scope) args
  in SFSFunctionCall obj' func args'
addScope scope (SFSResets stmts) =
  let stmts' = map (addScope scope) stmts
  in SFSResets stmts'
addScope scope (SFSReturn Nothing) = SFSReturn Nothing
addScope scope (SFSReturn (Just v)) =
  let v'  = v `inlineExprFrom` scope
  in SFSReturn (Just v')
-- It is unlikely that scope will be added to an OutputReset, but here it is
addScope scope (SFSOutputReset rstId val) =
  let rstId' = rstId `inlineIdFrom` scope
      val'   = val `inlineExprFrom` scope
  in  SFSOutputReset rstId' val'
addScope scope (SFSParBatch stmts) =
  SFSParBatch (map (addScope scope) stmts)


-- Create the SimCCFnStmts that correspond to a schedule node
mkSchedStmts :: [AIFace] -> S.Set AId -> S.Set AId -> InstModMap -> ModDefMap ->
                ModMethMap -> M.Map ARuleId [AId] -> GateSubstMap ->
                [(AId, [AId])] -> M.Map AId [AId] -> SchedNode -> [SimCCFnStmt]
mkSchedStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap full_meth_map
             calls_by_rule gate_substs sched_conflicts sched_me_inhibits
             (Sched qual_rid) =
  let method_calls = fromMaybe [] (M.lookup qual_rid calls_by_rule)
  in if (qual_rid `S.member` top_vmeth_set)
     then mkValueMethodSchedStmts top_ifc top_vmeth_set top_ameth_set
                                  inst_map full_dmap
                                  gate_substs sched_conflicts sched_me_inhibits
                                  qual_rid
     else if (qual_rid `S.member` top_ameth_set)
          then mkActionMethodSchedStmts top_ifc top_vmeth_set top_ameth_set
                                        inst_map full_dmap method_calls
                                        gate_substs sched_conflicts
                                        sched_me_inhibits qual_rid
          else mkRuleSchedStmts inst_map full_dmap full_meth_map method_calls
                                gate_substs sched_conflicts sched_me_inhibits
                                qual_rid
mkSchedStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap _full_meth_map
             calls_by_rule gate_substs sched_conflicts sched_me_inhibits
             (Exec rid) =
  case parseModSegId rid of
    Just k ->
      let inst_s = getIdQualString rid
      in [addScope top_blk_name
            (SFSFunctionCall (setIdQualString emptyId inst_s) ("step_seg_" ++ show k) [])]
    Nothing ->
      if (rid `S.member` top_vmeth_set)
      then mkValueMethodExecStmts top_ifc top_vmeth_set top_ameth_set
                                  inst_map full_dmap
                                  gate_substs sched_conflicts sched_me_inhibits
                                  rid
      else if (rid `S.member` top_ameth_set)
           then mkActionMethodExecStmts top_ifc top_vmeth_set top_ameth_set
                                        inst_map
                                        full_dmap gate_substs sched_conflicts
                                        sched_me_inhibits rid
           else mkRuleExecStmts top_ifc top_vmeth_set top_ameth_set
                                inst_map full_dmap
                                gate_substs sched_conflicts sched_me_inhibits
                                rid

-- Make statements for determining if a value method is ready
mkValueMethodSchedStmts :: [AIFace] -> S.Set AId -> S.Set AId ->
                           InstModMap -> ModDefMap -> GateSubstMap ->
                           [(AId, [AId])] -> M.Map AId [AId] ->
                           AId -> [SimCCFnStmt]
mkValueMethodSchedStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap
                        gate_substs sched_conflicts sched_me_inhibits
                        qual_rid =
  []

-- Make statements for determining if an action method should fire
mkActionMethodSchedStmts :: [AIFace] -> S.Set AId -> S.Set AId ->
                            InstModMap -> ModDefMap -> [AId] -> GateSubstMap ->
                            [(AId, [AId])] -> M.Map AId [AId] ->
                            AId -> [SimCCFnStmt]
mkActionMethodSchedStmts top_ifc top_vmeth_set top_ameth_set inst_map
                         full_dmap method_calls gate_substs
                         sched_conflicts sched_me_inhibits qual_rid =
  let bit_type  = ATBit 1
      wf        = mkIdWillFire qual_rid
      unqual_wf = unQualId wf

      -- The qualifier tells us which submodule instance this rule is in.
      -- Remove the qualifier and use it to get the def_map for the defs
      -- in that module.  Then process the rule unqualified, using that map.
      inst = getIdQualString qual_rid
      modtype = findInstMod inst_map inst
      def_map = findModDef full_dmap modtype

      -- ----------
      -- Get all the defs needed for the WF expr
      ids = S.toList $ getExprIds True def_map S.empty [ASDef bit_type unqual_wf]
      defs = tsortADefs $ map (findDef def_map) ids

      -- ----------
      -- Call the RDY method for top-level methods, since they may check their
      -- RDY port in the method body.
      call_rdy_method = [ SFSMethodCall (setIdBase emptyId (getIdQual qual_rid))
                                        (mkRdyId (unQualId qual_rid))
                                        []
                        ]

      -- ----------
      -- The sub-methods this method calls may need to check their RDY ports
      -- if they are always_ready, so we need to call the RDY method for
      -- any methods which might be called but are not in the WF expr.
      wf_rdys = [ (setIdQualString emptyId (getIdBaseString inst), unQualId rm)
                | (inst,rm) <-
                    -- "aMethCalls" can return duplicates, but that's OK
                    concatMap (aMethCalls . adef_expr) defs
                ]
      meth_rdys = [ (setIdBase m fsEmpty, unQualId (mkRdyId m))
                  | m <- method_calls
                  ]
      wf_rdy_set = S.fromList wf_rdys
      rdy_calls = [ addScope inst (SFSMethodCall obj rdy [])
                  | p@(obj,rdy) <- stableOrdNub meth_rdys
                  , p `S.notMember` wf_rdy_set
                  ]

      -- ----------
      -- Make the statements
      stmts = (map mkDefAssign defs) ++ call_rdy_method ++ rdy_calls
  in map (addScope top_blk_name) stmts

-- Make statements for determining if a rule should fire
mkRuleSchedStmts :: InstModMap -> ModDefMap -> ModMethMap -> [AId] ->
                    GateSubstMap -> [(AId, [AId])] -> M.Map AId [AId] ->
                    AId -> [SimCCFnStmt]
mkRuleSchedStmts inst_map full_dmap full_meth_map method_calls
                 gate_substs sched_conflicts sched_me_inhibits
                 qual_rid =
  let bit_type  = ATBit 1
      cf        = mkIdCanFire qual_rid
      wf        = mkIdWillFire qual_rid
      unqual_wf = unQualId wf

      -- The qualifier tells us which submodule instance this rule is in.
      -- Remove the qualifier and use it to get the def_map for the defs
      -- in that module.  Then process the rule unqualified, using that map.
      inst = getIdQualString qual_rid
      modtype = findInstMod inst_map inst
      def_map = findModDef full_dmap modtype
      meth_wfs = modMethWFSet full_meth_map modtype

      -- ----------
      -- Get all the defs needed for the WF expr
      ids = S.toList $ getRuleSchedExprIds unqual_wf meth_wfs def_map S.empty [ASDef bit_type unqual_wf]
      defs = tsortADefs $ map (findDef def_map) ids

      -- ----------
      -- Make the statements
      stmts = map mkDefAssign defs

      -- reintroduce the instance hierarchy to the WF and its defs,
      -- so that the variables referenced are from the proper scope.
      qual_stmts0 = map (addScope inst) stmts

      -- ----------
      -- replace any gate references with the substitute value
      -- (the substs have the full scope, so this step requires that the
      -- defs have had the scope added, as was just done above)
      qual_stmts1 = substGateReferences gate_substs qual_stmts0

      -- ----------
      -- Mutual exclusion inhibitors to be added to the CF
      -- The purpose of this is to deal with the way that Bluesim
      -- performs updates directly.  This can cause 2 rules with
      -- mutually exclusive conditions to be fired together erroneously
      -- if the first rule is schedule and executed, and its execution
      -- makes the predicate of the second rule true.  The "solution"
      -- used here is to explicitly add logic to prevent this case.

      me_inhibitors =
          -- XXX we could take advantage of the fact that the inhibits are
          -- XXX in order, so the lookup should be the top of the list
          case (M.lookup qual_rid sched_me_inhibits) of
              Nothing -> []
              Just is -> is
      inhibit_ids = map mkIdCanFire me_inhibitors
      inhibit_expr = reduce PrimBOr (map (ASDef bit_type) inhibit_ids)
      addInhibitExpr base_expr =
          case inhibit_expr of
              [] -> base_expr
              [cfl] -> let not_inhibit = APrim dummy_id bit_type
                                               PrimBNot [cfl]
                       in  APrim dummy_id bit_type
                                 PrimBAnd [base_expr, not_inhibit]
              _ -> internalError "reduce produced a list of length > 1"

      -- ----------
      -- Update the CF with the inhibitor

      updateCFStmt (SFSAssign p i e) | (i == cf) =
          SFSAssign p i (addInhibitExpr e)
      updateCFStmt d = d
      qual_stmts2 = map updateCFStmt qual_stmts1

      -- ----------
      -- Methods in the rule which are always_ready may need to check
      -- their RDY ports, so we need to call the RDY method for any methods
      -- which might be called but are not in the WF expr.
      wf_rdys = [ (setIdQualString emptyId (getIdBaseString inst), unQualId rm)
                | (inst,rm) <-
                    -- "aMethCalls" can return duplicates, but that's OK
                    concatMap (aMethCalls . adef_expr) defs
                ]
      rl_rdys = [ (setIdBase m fsEmpty, unQualId (mkRdyId m))
                | m <- method_calls
                ]
      wf_rdy_set = S.fromList wf_rdys
      rdy_calls = [ addScope inst (SFSMethodCall obj rdy [])
                  | p@(obj,rdy) <- stableOrdNub rl_rdys
                  , p `S.notMember` wf_rdy_set
                  ]
  in  -- in addition to the submodule instance hierarchy,
      -- we add the top module instance to all identifiers
      map (addScope top_blk_name) (rdy_calls ++ qual_stmts2)

-- Make statements for computing value method outputs
mkValueMethodExecStmts :: [AIFace] -> S.Set AId -> S.Set AId ->
                          InstModMap -> ModDefMap -> GateSubstMap ->
                          [(AId, [AId])] -> M.Map AId [AId] ->
                          AId -> [SimCCFnStmt]
mkValueMethodExecStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap
                       gate_substs sched_conflicts sched_me_inhibits rid =
  []

-- Make statements for executing an action method
mkActionMethodExecStmts :: [AIFace] -> S.Set AId -> S.Set AId ->
                           InstModMap -> ModDefMap -> GateSubstMap ->
                           [(AId, [AId])] -> M.Map AId [AId] ->
                           AId -> [SimCCFnStmt]
mkActionMethodExecStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap
                        gate_substs sched_conflicts sched_me_inhibits mid =
  let blk_id = mk_homeless_id top_blk_name
      wf = (mkIdWillFire mid) `inlineIdFrom` top_blk_name
      method = headOrErr ("method not in interface: " ++ (ppReadable mid))
                         [ m | m <- top_ifc, aif_name m == mid ]
      args = [ ASPort t (i `inlineIdFrom` top_blk_name)
             | (i,t) <- aIfaceArgs method ]
      cond_stmt = SFSCond (ASDef (ATBit 1) wf)
                          [SFSMethodCall blk_id mid args]
                          []
  in [cond_stmt]

-- Make statements for executing a rule
mkRuleExecStmts :: [AIFace] -> S.Set AId -> S.Set AId ->
                   InstModMap -> ModDefMap -> GateSubstMap ->
                   [(AId, [AId])] -> M.Map AId [AId] ->
                   AId -> [SimCCFnStmt]
mkRuleExecStmts top_ifc top_vmeth_set top_ameth_set inst_map full_dmap
                gate_substs sched_conflicts sched_me_inhibits rid =
  let wf = mkIdWillFire rid
      cond_stmt = SFSCond (ASDef (ATBit 1) wf) [SFSRuleExec rid] []
  in map (addScope top_blk_name) [cond_stmt]

-- Create the SimCCFnStmt that corresponds to a group of tick calls
-- for a clock.
mkTickStmt :: (AClock, [(AId,AId,[AExpr])]) -> [SimCCFnStmt]
mkTickStmt (clk, ticks) =
  let gate = aclock_gate clk
      mkCall (obj, mid, args) =
        let fn = getIdBaseString mid
        in if isPrefixOf "step_tick_" fn
           then SFSFunctionCall obj fn []
           else SFSFunctionCall obj fn (args ++ [gate])
      calls = map mkCall ticks
  in map (addScope top_blk_name) calls

-- Create the SimCCFnStmt that corresponds to a group of reset tick
-- calls for the primitives clocked by a clock.
mkResetTickStmt :: [(AId,AId,AExpr)] -> SimCCFnStmt
mkResetTickStmt prims =
  let mkCall (obj, clk, gate) =
        case parseModTickId clk of
          Just domIdx -> SFSFunctionCall obj ("step_rst_tick_" ++ show domIdx) []
          Nothing     -> SFSFunctionCall obj ("rst_tick_" ++ getIdBaseString clk) [gate]
      calls = map mkCall prims
  in addScope top_blk_name (SFSResets calls)

-- ===============

tsortActionsAndDefs ::
    Id -> Id -> MethodOrderMap -> [ADef] -> [AAction] -> [AId] ->
    [SimCCFnStmt]
tsortActionsAndDefs modId rId mmap ds acts reset_ids =
    let
        -- we will create a graph where the edges are:
        -- * "Left AId" to represent a def (by it's name)
        -- * "Right Integer" to represent an action (by it's position in acts)

        -- The use of Left and Right was chosen to make Defs lower in
        -- the Ord order than Actions.  This way, tsort puts them first.

        -- ----------
        -- Defs

        -- the Ids of the defs
        -- (we only want to make edges for variable uses from this list)
        ds_ids = map adef_objid ds
        -- for efficiency, make it a set
        s = S.fromList ds_ids

        -- make edges for def-to-def dependencies
        def_edges = [ (Left i, map Left uses)
                          | ADef i _ e _ <- ds,
                            let uses = filter (`S.member` s) (aVars e) ]

        -- ----------
        -- Actions

        -- give the actions a unique number and make a mapping
        -- (this is necessary because the same action can be repeated
        -- more than once ... for instance, $display on the same arguments)

        -- (numbering in order also helps the Ord order, for tsort)
        numbered_acts = zip [1..] acts
        act_map = M.fromList numbered_acts
        getAct n = case (M.lookup n act_map) of
                       Just d -> d
                       Nothing -> internalError "tsortActionsAndDefs: getAct"

        -- separate the sorts of actions
        -- * method calls we will re-order, respecting sequential composability
        -- * foreign task/function calls we will keep in order, but allow
        --   other things to come between them (because tasks can return
        --   values)

        isACall (_, ACall {}) = True
        isACall _ = False

        isATaskAction (_, ATaskAction {}) = True
        isATaskAction _ = False

        (method_calls, foreign_calls) = partition isACall numbered_acts
        task_calls = filter isATaskAction foreign_calls

        -- ----------
        -- foreign-to-foreign edges
        -- (to maintain the user-specified order of system/foreign-func calls)

        -- (are these still needed now that we use Ord to bias tsort?)
        foreign_edges =
            if (length foreign_calls > 1)
            then let mkEdge (n1,_) (n2,_) = (Right n2, [Right n1])
                 in  zipWith mkEdge (init foreign_calls) (tail foreign_calls)
            else []

        -- ----------
        -- Action to def edges

        -- any defs used by an action have to be computed before the
        -- action is called

        act_def_edges = [ (Right n, map Left uses)
                              | (n,a) <- numbered_acts,
                                let uses = filter (`S.member` s) (aVars a) ]

        -- ----------
        -- Action method to Action method edges

        -- function to create order edges
        --    m1 `isBefore` m2 == True
        --       when (m1 SB m2) is in the VModInfo for the submodule
        isBefore (ACall obj1 meth1 _) (ACall obj2 meth2 _) =
            -- do they act on the same object?
            if (obj1 /= obj2)
            then False
            else let mset = findMethodOrderSet mmap obj1
                 in  (unQualId meth1, unQualId meth2) `S.member` mset
        isBefore _ _ = False

        -- order the method calls
        --   The edges must be of the form (a, as) s.t. all actions in "as"
        --   have to execute before "a".
        meth_edges = [ (Right n1, ns)
                          | (n1,a1) <- method_calls,
                            let ns = [ Right n2 | (n2,a2) <- numbered_acts,
                                                 a2 /= a1,
                                                 a2 `isBefore` a1 ] ]

        -- ----------
        -- ActionValue method edges

        (av_meth_edges, av_meth_set, av_meth_local_vars) =
            mkAVMethEdges ds method_calls

        -- ----------
        -- ActionValue task edges

        -- Make edges from the task to the def that it sets
        -- (ATaskValue is always a top-level def, and the Id is stored
        -- in the ATaskAction by the ATaskSplice stage.)
        -- (Rather than remove the def for the ATaskValue and make edges from
        --  the users of that def to the ATaskAction, we leave the def in
        --  the graph and just generate nothing for it when we make statements
        --  from the flattened graph.)
        av_task_edges =
            [ (Left tmp_id, [Right n]) |
               (n, ATaskAction { ataskact_temp=(Just tmp_id) }) <- task_calls ]

        -- ----------
        -- Action / Value method call edges

        -- like isBefore, but for Action vs Value method
        isVMethSB v_obj v_meth (ACall a_obj a_meth _) =
            -- do they act on the same object?
            if (v_obj /= a_obj)
            then False
            else let mset = findMethodOrderSet mmap v_obj
                 in  (unQualId v_meth, unQualId a_meth) `S.member` mset
        isVMethSB _ _ _ = False

        isAMethSB v_obj v_meth (ACall a_obj a_meth _) =
            -- do they act on the same object?
            if (v_obj /= a_obj)
            then False
            else let mset = findMethodOrderSet mmap v_obj
                 in  (unQualId a_meth, unQualId v_meth) `S.member` mset
        isAMethSB _ _ _ = False

        -- value method calls which are SB with action methods
        -- need to be properly ordered
        --   Edges must be of the form (m1, m2) where the method "m2"
        --   has to be executed before "m1".
        mdef_edges =
            [ edge | ADef i _ e _ <- ds,
                     -- "aMethCalls" can return duplicates, but that's OK
                     (obj,meth) <- aMethCalls e,
                     edge <-
                           -- def SB act
                           [ (Right n, [Left i])
                               | (n,a) <- method_calls,
                                 isVMethSB obj meth a ] ++
                           -- act SB def (XXX can this happen?)
                           [ (Left i, map Right ns)
                               | let ns = map fst $
                                          filter ((isAMethSB obj meth) . snd)
                                              method_calls,
                                 not (null ns) ]
            ]

        -- ----------
        -- put it together into one graph

        g =
{-
            trace ("acts = " ++ ppReadable numbered_acts) $
            trace ("foreign_edges = " ++ ppReadable (foreign_edges :: [Edge])) $
            trace ("av_task_edges = " ++ ppReadable av_task_edges) $
            trace ("av_meth_edges = " ++ ppReadable av_meth_edges) $
            trace ("meth_edges = " ++ ppReadable (meth_edges :: [Edge])) $
            trace ("mdef_edges = " ++ ppReadable mdef_edges) $
            trace ("act_def_edges = " ++ ppReadable (act_def_edges :: [Edge])) $
-}
            M.fromListWith union $ concat [ foreign_edges
                                          , av_task_edges
                                          , av_meth_edges
                                          , meth_edges
                                          , mdef_edges
                                          , act_def_edges
                                          , def_edges
                                          ]

        -- Convert the graph to the format expected by tsort.
        g_edges = M.toList g

        -- tsort breaks ties by node Ord (for defs, the run-dependent AId Ord),
        -- so rank def nodes by id-name before tsort and map back for a stable
        -- order.  (Actions keep their position; Left<Right keeps defs first.)
        g_def_ids :: [AId]
        g_def_ids = S.toList $ S.fromList [ i | (n,ns) <- g_edges, Left i <- n:ns ]
        rank_map :: M.Map AId Integer
        rank_map = M.fromList $
                     zip (sortOn getIdString g_def_ids)
                         [(0::Integer)..]
        unrank_map :: M.Map Integer AId
        unrank_map = M.fromList [ (r,i) | (i,r) <- M.toList rank_map ]
        encNode :: Node -> EncNode
        encNode (Left i)  = Left (fromJust (M.lookup i rank_map))
        encNode (Right n) = Right n
        decNode :: EncNode -> Node
        decNode (Left r)  = Left (fromJust (M.lookup r unrank_map))
        decNode (Right n) = Right n
        enc_edges :: [EncEdge]
        enc_edges = [ (encNode n, map encNode ns) | (n,ns) <- g_edges ]

        -- ----------
        -- convert a graph node back into a def/action
        -- and then to a SimCCFnStmt

        -- map def ids back to their exprs
        -- (remember to substitute away AMethValue references)
        defmap = M.fromList [ (i,d) | d@(ADef i _ _ _) <- ds ]
        getDef i = case (M.lookup i defmap) of
                       Just d -> (mapAExprs substAV d)
                       Nothing -> internalError "tsortActionsAndDefs: getDef"

        -- function to substitute ASDef for AMethValue
        substAV (AMethValue ty obj meth) = ASDef ty (mkAVMethTmpId obj meth)
        substAV (ATuple ts es) = ATuple ts (map substAV es)
        substAV (ATupleSel t e i) = ATupleSel t (substAV e) i
        substAV (APrim i t o es) = (APrim i t o (map substAV es))
        substAV (AMethCall t o m es) = (AMethCall t o m (map substAV es))
        substAV (AFunCall t o f isC es) = (AFunCall t o f isC (map substAV es))
        substAV e = e

        -- allow statements to be conditional on the rule not being reset
        reset_cond = reduce PrimBOr
                            [ APrim dummy_id aTBool PrimEQ [ASPort aTBool rst_id, aFalse]
                            | rst_id <- reset_ids
                            ]
        addRstCond s =
          case reset_cond of
              []  -> s
              [c] -> [ SFSCond (aNot c) s [] ]
              _   -> internalError "reduce produced a list of length > 1"

        -- defs are SFSAssigns, actions are actions,
        -- actionvalue are assignactions
        -- filter out the ATaskValue defs (see av_task_edges)
        convertNode (Left (ADef _ _ (ATaskValue {}) _)) = Nothing
        convertNode (Left d) = Just [mkDefAssign d]
        convertNode (Right (False,acts)) = Just (map cvt_action acts)
        convertNode (Right (True,acts))  = Just (addRstCond (map cvt_action acts))
        cvt_action a@(ACall obj meth _) =
            case (M.lookup (obj,meth) av_meth_set) of
              Just ty -> SFSAssignAction False (mkAVMethTmpId obj meth) a ty
              Nothing -> SFSAction a
        cvt_action a@(ATaskAction { aact_objid = f_id
                                  , ataskact_temp = maybe_tmp_id
                                  , ataskact_value_type = ty
                                  }) =
            case (maybe_tmp_id) of
              Just tmp_id -> SFSAssignAction False tmp_id a ty
              Nothing     -> SFSAction a
        cvt_action a@(AFCall {}) = SFSAction a

        -- g++ sometimes has a hard time with sequences of conditionals,
        -- so we try to group system tasks, etc. with the same reset
        -- condition into one if block.
        -- It's OK to leave stale values for these when in reset,
        -- since Verilog does as well.
        hasRst (Left _)           = False
        hasRst (Right (ACall {})) = False
        hasRst (Right _)          = True
        groupRsts [] = []
        groupRsts ((Left d):rest) = (Left d):(groupRsts rest)
        groupRsts l@(x@(Right _):_) =
            let rst = hasRst x
                sameRight (Left _) = False
                sameRight r        = hasRst r == rst
                (group,rest) = span sameRight l
            in (Right (rst,[act | (Right act) <- group])):(groupRsts rest)
    in  -- tsort returns Left if there is a loop, Right if sorted.
        -- (In the absence of restrictive edges, tsort uses Ord to put
        -- the lower valued nodes first.  Thus, we have chosen the node
        -- representation to put Defs first, followed by Actions in the
        -- order that they were give by the user.)
        case (tsort enc_edges) of
            Left iss ->
                let -- lookup def and action nodes
                    lookupFn = either (Left . getDef) (Right . getAct)
                    xss = map (map (lookupFn . decNode)) iss
                in  internalError ("tsortActionsAndDefs: cyclic: " ++
                                   ppReadable (modId, rId) ++
                                   ppReadable xss)
            Right is ->
                let -- lookup def and action nodes
                    xs = map ((either (Left . getDef) (Right . getAct)) . decNode) is
                    -- group by reset conditions
                    grouped = groupRsts xs
                in -- declare the local temporaries
                   av_meth_local_vars ++
                   -- convert the sorted and grouped nodes
                   concat (mapMaybe convertNode grouped)


-- ----------

type Node = Either AId Integer
type Edge = (Node, [Node])

-- A Node with its def id (the Left) replaced by that id's integer rank,
-- so tsort's Ord-based tie-breaking is stable rather than AId-order dependent.
type EncNode = Either Integer Integer
type EncEdge = (EncNode, [EncNode])

-- ----------

-- Given the defs and a list of only the action method calls (ACall),
-- returns:
-- * a list of edges between the defs using the value and any
--   ActionValue ACall which is producing the value
-- * a set of the ACall which are action value (mapped to their types)
-- * a list of declarations for the new defs (holding the values)
mkAVMethEdges :: [ADef] -> [(Integer, AAction)] ->
                 ([Edge], M.Map (AId,AId) AType, [SimCCFnStmt])
mkAVMethEdges ds method_calls =
    let
        -- check whether an AMethValue is from a particular action
        isMethValueOf v_obj v_meth (ACall a_obj a_meth _) =
            (v_obj == a_obj) && (v_meth == a_meth)
        isMethValueOf _ _ _ = False

        -- find the AMethValue references
        av_meth_refs = [ (i, refs) | ADef i _ e _ <- ds,
                                     -- "aMethValues" can return duplicates
                                     let refs = nub $ aMethValues e,
                                     not (null refs) ]

        -- the value reference from an ActionValue needs to come after
        -- the action method call.
        --   Edges must be of the form (i, as) where all actions in "as"
        --   have to execute before "i" is computed.
        av_meth_edges = [ (Left i, map Right ns)
                            | (i, refs) <- av_meth_refs,
                              (obj,meth,_) <- refs,
                              let ns = map fst $
                                       filter ((isMethValueOf obj meth) . snd)
                                           method_calls,
                              not (null ns) ]

        mkAVMethDecl (obj,meth,ty) =
            let id = mkAVMethTmpId obj meth
            in  SFSDef False (ty, id) Nothing

        av_meths = unions (map snd av_meth_refs)
        av_meth_local_vars = map mkAVMethDecl av_meths

        av_meth_set = M.fromList (map (\ (o,m,t) -> ((o,m),t)) av_meths)

    in
        (av_meth_edges, av_meth_set, av_meth_local_vars)


-- We'll need to declare local variables for the actionvalues,
-- and replace AMethValue with (bogus) ASDef reference for the new
-- temporary (prior to being converted to CC)
mkAVMethTmpId :: Id -> Id -> Id
mkAVMethTmpId obj meth =
    -- XXX make sure this Id is unique?
    mkId noPosition (concatFString [mkFString "AVMeth_",
                                    getIdBase obj,
                                    fsUnderscore,
                                    getIdBase meth])


-- ===============

type GateSubstMap = M.Map AExpr AExpr

mkGateSubstMap :: [AId] -> [(AClock, AClock)] -> GateSubstMap
mkGateSubstMap top_gates es =
    let
        -- For now, replace top-level input gates with True
        mkTopSubst gateId = (ASPort (ATBit 1) gateId, aTrue)
        top_subst = M.fromList $ map mkTopSubst top_gates

        -- And update the existing substitutions
        substTop (orig, new) = (orig, M.findWithDefault new new top_subst)

        -- Convert a clock substitution into a gate substitution
        convEdge (orig_aclk, new_aclk) =
            (aclock_gate orig_aclk, aclock_gate new_aclk)

        es_subst = M.fromList $ map (substTop . convEdge) es
    in
        -- more efficient when the bigset is first
        es_subst `M.union` top_subst

-- This should only be called on a list of converted defs
-- (so the stmt list should only contain SFSAssign stmts)
substGateReferences :: GateSubstMap -> [SimCCFnStmt] -> [SimCCFnStmt]
substGateReferences smap stmts =
    let
        -- replace a gate if found in the map
        substInAExpr e@(AMGate {}) = M.findWithDefault e e smap
        substInAExpr e@(ASPort {}) = M.findWithDefault e e smap
        -- otherwise, follow exprs
        substInAExpr e@(APrim { ae_args = es }) =
            e { ae_args = map substInAExpr es }
        substInAExpr e@(AMethCall { ae_args = es }) =
            e { ae_args = map substInAExpr es }
        substInAExpr e@(ATuple { ae_elems = es }) =
            e { ae_elems = map substInAExpr es }
        substInAExpr e@(ATupleSel { ae_exp = e1 }) =
            e { ae_exp = substInAExpr e1 }
        substInAExpr e@(ANoInlineFunCall { ae_args = es }) =
            e { ae_args = map substInAExpr es }
        substInAExpr e@(AFunCall { ae_args = es }) =
            e { ae_args = map substInAExpr es }
        substInAExpr e = e

        substInStmt (SFSAssign p i e) = (SFSAssign p i (substInAExpr e))
        substInStmt s = internalError ("substGateReferences: non-assign: " ++
                                       ppReadable s)
    in
        map substInStmt stmts


-- ===============
-- Inserting mutual exclusion inhibitors

mkMERuleInhibits :: S.Set AId -> [SchedNode] -> DisjointRulesDB -> M.Map AId [AId]
mkMERuleInhibits top_vmeth_set sched_order disjoint_map =
    let
        -- value methods can't change state, so they don't need to inhibit

        foldfunc :: (IdSet, [(AId,[AId])]) -> SchedNode ->
                    (IdSet, [(AId,[AId])])
        foldfunc (seen_exec_nodes, res) (Exec r) =
            if (S.member r top_vmeth_set)
            then (seen_exec_nodes, res)
            else (S.insert r seen_exec_nodes, res)
        foldfunc (seen_exec_nodes, res) (Sched r) =
            case (M.lookup r disjoint_map) of
                Nothing -> (seen_exec_nodes, res)
                Just dset ->
                    let inhibit_set = S.intersection dset seen_exec_nodes
                        new_res = (r, S.toList inhibit_set)
                    in  (seen_exec_nodes, new_res:res)
    in
        M.fromList $ reverse $ snd $ foldl foldfunc (S.empty, []) sched_order


-- ===============
