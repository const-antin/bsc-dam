module SimCOpt ( simCOpt
               , SimCOptEnv
               , prepareSimCOpt
               , optSimCCBlock
               , optSimCCScheds
               ) where

import Flags
import SimCCBlock
import ASyntax
import ASyntaxUtil
import Id( Id, getIdBaseString, setIdBaseString
         , getIdQualString, setIdQualString, getIdString
         , unQualId, isFire )
import ABinUtil(InstModMap)
import ErrorUtil(internalError)
import Util(mapSnd)
import SimPrimitiveModules(isPrimitiveModule)
import Eval(NFData(..), rnf2)
import ParUtil(parMapNF)

import Data.Maybe(maybeToList)
import Data.List(find, intercalate, sortOn, partition, foldl')
import Data.List.Split(split, condense, oneOf)
import qualified Data.Map as M
import qualified Data.Set as S

import PPrint

-- import Debug.Trace

-- Split a list into chunks of size at most `sz`
splitChunks :: Int -> [a] -> [[a]]
splitChunks _ [] = []
splitChunks sz xs = let (h, t) = splitAt sz xs in h : splitChunks sz t

-- Parallel concatMap for large lists
parConcatMapNF :: NFData b => Int -> (a -> [b]) -> [a] -> [b]
parConcatMapNF thresh f xs =
  let n = length xs
  in if n < thresh
     then concatMap f xs
     else let chunkSz = max 128 ((n + 15) `div` 16)
          in concat (parMapNF (concatMap f) (splitChunks chunkSz xs))

-- ---------------------
-- type used to keep track of writers and readers for each def

type FnLoc = (String,Bool)  -- fn name, is_schedule
data DefRecord = DF (S.Set FnLoc) (S.Set FnLoc)  -- writers, readers

instance NFData DefRecord where
    rnf (DF ws rs) = rnf2 ws rs

printFnLoc :: FnLoc -> Doc
printFnLoc (s,_) = text s

instance PPrint DefRecord where
    pPrint _ _ (DF ws rs) =
        let wtxt = map printFnLoc (S.toList ws)
            rtxt = map printFnLoc (S.toList rs)
        in (text "Writers:") $+$ (nest 2 (commaSep wtxt)) $+$
           (text "Readers:") $+$ (nest 2 (commaSep rtxt))

-- create records for a bunch of reads or writes
readsIds :: FnLoc -> [AId] -> [(AId, DefRecord)]
fl `readsIds`  ids = [ (aid,DF S.empty (S.singleton fl)) | aid <- ids]
writesIds :: FnLoc -> [AId] -> [(AId, DefRecord)]
fl `writesIds` ids = [ (aid,DF (S.singleton fl) S.empty) | aid <- ids]

combine_refs :: DefRecord -> DefRecord -> DefRecord
combine_refs (DF w1 r1) (DF w2 r2) = DF (w1 `S.union` w2) (r1 `S.union` r2)

-- Get the AIds read or written by a SimCCFnStmt
getStmtRefs :: FnLoc -> SimCCFnStmt -> [(AId, DefRecord)]
getStmtRefs fl (SFSDef _ (_,_)   Nothing)  = []
getStmtRefs fl (SFSDef _ (_,aid) (Just e)) = (fl `writesIds` [aid]) ++
                                             (fl `readsIds` (aVars e))
getStmtRefs fl (SFSAssign _ aid e)         = (fl `writesIds` [aid]) ++
                                             (fl `readsIds` (aVars e))
getStmtRefs fl (SFSAction act)             = fl `readsIds` (aVars act)
getStmtRefs fl (SFSAssignAction _ aid act _) = (fl `writesIds` [aid]) ++
                                               (fl `readsIds` (aVars act))
getStmtRefs _  (SFSRuleExec _)             = []
getStmtRefs fl (SFSCond e ts fs)           = (fl `readsIds` (aVars e)) ++
                                             (concatMap (getStmtRefs fl) ts) ++
                                             (concatMap (getStmtRefs fl) fs)
getStmtRefs fl (SFSMethodCall _ _ args) =
    concatMap (\e -> fl `readsIds` (aVars e)) args
getStmtRefs fl (SFSFunctionCall _ _ args) =
    concatMap (\e -> fl `readsIds` (aVars e)) args
getStmtRefs fl (SFSResets stmts)           = concatMap (getStmtRefs fl) stmts
getStmtRefs _  (SFSReturn Nothing)         = []
getStmtRefs fl (SFSReturn (Just e))        = fl `readsIds` (aVars e)
getStmtRefs fl (SFSOutputReset _ e)        = fl `readsIds` (aVars e)
getStmtRefs fl (SFSParBatch stmts)         = concatMap (getStmtRefs fl) stmts

-- Get the AIds read or written by a SimCCFn
getFnRefs :: Bool -> SimCCFn -> [(AId, DefRecord)]
getFnRefs is_sched fn = concatMap (getStmtRefs (sf_name fn, is_sched)) (sf_body fn)

-- Single-pass definite-assignment analysis over a function body:
-- returns the subset of `cands` that may be read before being unconditionally
-- written along any execution path in `stmts`. Any candidate NOT in the
-- returned set is strictly written-before-read in this function and therefore
-- carries zero state across function invocations.
collectReadBeforeWrite :: S.Set AId -> [SimCCFnStmt] -> S.Set AId
collectReadBeforeWrite cands stmts
  | S.null cands = S.empty
  | otherwise    = snd (goStmts S.empty S.empty stmts)
  where
    checkReads assigned bad vs =
      foldl' (\b v -> if S.member v cands && S.notMember v assigned
                      then S.insert v b
                      else b) bad vs

    goStmts assigned bad [] = (assigned, bad)
    goStmts assigned bad (s:ss) =
      let (assigned', bad') = goStmt assigned bad s
      in goStmts assigned' bad' ss

    goStmt assigned bad (SFSDef _ (_, i) Nothing) =
      (if S.member i cands then S.insert i assigned else assigned, bad)
    goStmt assigned bad (SFSDef _ (_, i) (Just e)) =
      let bad' = checkReads assigned bad (aVars e)
          assigned' = if S.member i cands then S.insert i assigned else assigned
      in (assigned', bad')
    goStmt assigned bad (SFSAssign _ i e) =
      let bad' = checkReads assigned bad (aVars e)
          assigned' = if S.member i cands then S.insert i assigned else assigned
      in (assigned', bad')
    goStmt assigned bad (SFSAction act) =
      (assigned, checkReads assigned bad (aVars act))
    goStmt assigned bad (SFSAssignAction _ i act _) =
      let bad' = checkReads assigned bad (aVars act)
          assigned' = if S.member i cands then S.insert i assigned else assigned
      in (assigned', bad')
    goStmt assigned bad (SFSRuleExec _) = (assigned, bad)
    goStmt assigned bad (SFSCond cond ts fs) =
      let bad0 = checkReads assigned bad (aVars cond)
          (assT, badT) = goStmts assigned bad0 ts
          (assF, badF) = goStmts assigned bad0 fs
          assigned' = S.union assigned (S.intersection assT assF)
      in (assigned', S.union badT badF)
    goStmt assigned bad (SFSMethodCall _ _ args) =
      (assigned, checkReads assigned bad (concatMap aVars args))
    goStmt assigned bad (SFSFunctionCall _ _ args) =
      (assigned, checkReads assigned bad (concatMap aVars args))
    goStmt assigned bad (SFSResets rs) =
      let (_, bad') = goStmts assigned bad rs
      in (assigned, bad')
    goStmt assigned bad (SFSReturn Nothing) = (assigned, bad)
    goStmt assigned bad (SFSReturn (Just e)) =
      (assigned, checkReads assigned bad (aVars e))
    goStmt assigned bad (SFSOutputReset _ e) =
      (assigned, checkReads assigned bad (aVars e))
    goStmt assigned bad (SFSParBatch ss) = goStmts assigned bad ss

-- ---------------------
-- Precomputed lightweight cross-block and schedule reference environment
-- enabling 100% independent per-block optimization and streaming fusion
-- with SimBlocksToC.

data SimCOptEnv = SimCOptEnv
  { sce_noVcd          :: !Bool
  , sce_flags          :: Flags
  , sce_top_sbid       :: !(Maybe SBId)
  , sce_block_id_set   :: !(S.Set SBId)
  , sce_block_state_map :: !(M.Map SBId (M.Map String SBId))
  , sce_xrefs_by_blk   :: !(M.Map SBId (M.Map AId DefRecord))
  , sce_srefs_by_blk   :: !(M.Map SBId (M.Map AId DefRecord))
  , sce_sqids_by_blk   :: !(M.Map SBId (M.Map AId (S.Set AId)))
  }

splitDots :: String -> [String]
splitDots s = case break (== '.') s of
                (w, "")     -> if null w then [] else [w]
                (w, _:rest) -> w : splitDots rest

resolveChildSBId :: S.Set SBId -> M.Map SBId (M.Map String SBId) -> SBId -> String -> Maybe SBId
resolveChildSBId block_id_set block_state_map start_sbid q = go start_sbid (splitDots q)
  where go cur [] = if cur `S.member` block_id_set then Just cur else Nothing
        go cur (seg:segs) =
            case M.lookup cur block_state_map >>= M.lookup seg of
              Just next_sbid -> go next_sbid segs
              Nothing        -> Nothing

prepareSimCOpt :: Bool -> Flags -> InstModMap -> [SimCCBlock] -> [SimCCSched] -> SimCOptEnv
prepareSimCOpt noVcd flags instmodmap blocks scheds =
  let block_id_set = S.fromList (map sb_id blocks)
      block_state_map = M.fromList
          [ (sb_id b, M.fromList [ (getIdString inst_id, child_sbid)
                                 | (child_sbid, inst_id, _) <- sb_state b
                                 ])
          | b <- blocks
          ]
      mod_sbid_map = M.fromList [ (sb_name b, sb_id b) | b <- blocks ]
      top_sbid = do mod_nm <- M.lookup "" instmodmap
                    blk <- find (\b -> sb_name b == mod_nm) blocks
                    return (sb_id blk)

      -- Sort blocks largest-first for balanced parallel work distribution
      blockWeight b = length (sb_publicDefs b) + length (sb_privateDefs b) +
                      sum [ length (sf_body fn) | (_, fns) <- sb_rules b, (_, fn) <- fns ]
      sorted_blocks = sortOn (negate . blockWeight) blocks

      -- Scan ONLY cross-block qualified refs in parallel (tiny compared to local refs;
      -- avoids building and merging giant global local-ref maps across all blocks!)
      per_block_xrefs = parMapNF (\b ->
          let sbid = sb_id b
              fns = (get_rule_fns b) ++ (get_method_fns b) ++ (sb_resets b)
              collectX (aid, dr) =
                  let q = getIdQualString aid
                  in if null q
                     then Nothing
                     else case resolveChildSBId block_id_set block_state_map sbid q of
                            Just target_sbid -> Just (target_sbid, (unQualId aid, dr))
                            Nothing          -> Nothing
              xlist = [ x | ref <- concatMap (getFnRefs False) fns, Just x <- [collectX ref] ]
          in foldl' (\m (tsb, (aid, dr)) ->
                       M.insertWith (M.unionWith combine_refs) tsb (M.singleton aid dr) m)
                    M.empty xlist)
        sorted_blocks
      xrefs_by_blk = M.unionsWith (M.unionWith combine_refs) per_block_xrefs

      -- Scan schedule functions in parallel (chunked over large sf_body lists),
      -- partitioning directly by target SBId.
      scanSchedFn fn =
          let fl = (sf_name fn, True)
              stmts = sf_body fn
              scanChunk chunk =
                  foldl' (\(rm, qm) (qual_id, dr) ->
                            let inst = getIdQualString (dropTopInst qual_id)
                                mod_nm = M.findWithDefault
                                           (internalError $ "Unknown instance " ++ inst)
                                           inst instmodmap
                            in if isPrimitiveModule mod_nm
                               then (rm, qm)
                               else case M.lookup mod_nm mod_sbid_map of
                                      Nothing -> internalError $ "No block for " ++ mod_nm
                                      Just sbid ->
                                        let uq = unQualId qual_id
                                            rm' = M.insertWith (M.unionWith combine_refs)
                                                               sbid (M.singleton uq dr) rm
                                            qm' = M.insertWith (M.unionWith S.union)
                                                               sbid (M.singleton uq (S.singleton qual_id)) qm
                                        in (rm', qm'))
                         (M.empty, M.empty)
                         (concatMap (getStmtRefs fl) chunk)
              n = length stmts
          in if n < 512
             then [scanChunk stmts]
             else let chunkSz = max 128 ((n + 15) `div` 16)
                  in parMapNF scanChunk (splitChunks chunkSz stmts)
      all_sched_fns = [ fn | s <- scheds, fn <- sched_fn s : maybeToList (sched_after_fn s) ]
      sched_chunk_results = concatMap scanSchedFn all_sched_fns
      srefs_by_blk = M.unionsWith (M.unionWith combine_refs) (map fst sched_chunk_results)
      sqids_by_blk = M.unionsWith (M.unionWith S.union)      (map snd sched_chunk_results)
  in SimCOptEnv
       { sce_noVcd           = noVcd
       , sce_flags           = flags
       , sce_top_sbid        = top_sbid
       , sce_block_id_set    = block_id_set
       , sce_block_state_map = block_state_map
       , sce_xrefs_by_blk    = xrefs_by_blk
       , sce_srefs_by_blk    = srefs_by_blk
       , sce_sqids_by_blk    = sqids_by_blk
       }

-- Optimize a single SimCCBlock completely independently (moveDefsOntoStack + removeUnusedLocals).
-- Returns the optimized block AND any schedule-dest moves `(sched_fn_name, (sbid, aid, ty, isPort))`.
optSimCCBlock :: SimCOptEnv -> SimCCBlock -> (SimCCBlock, [(String, (SBId, AId, AType, Bool))])
optSimCCBlock env b =
  let noVcd   = sce_noVcd env
      flags   = sce_flags env
      sbid    = sb_id b
      fns     = (get_rule_fns b) ++ (get_method_fns b) ++ (sb_resets b)

      -- Local refs for this block only (keyed by AId; parallelized for giant modules!)
      scanLocalFn fn =
          [ (aid, dr)
          | (aid, dr) <- getFnRefs False fn
          , let q = getIdQualString aid
          , null q || case resolveChildSBId (sce_block_id_set env) (sce_block_state_map env) sbid q of
                        Just _  -> False
                        Nothing -> True
          ]
      loc_map =
          if length fns < 256
          then M.fromListWith combine_refs (concatMap scanLocalFn fns)
          else let chunkSz = max 32 ((length fns + 15) `div` 16)
                   chunks = splitChunks chunkSz fns
                   perChunk = parMapNF (M.fromListWith combine_refs . concatMap scanLocalFn) chunks
               in M.unionsWith combine_refs perChunk
      x_map   = M.findWithDefault M.empty sbid (sce_xrefs_by_blk env)
      s_map   = M.findWithDefault M.empty sbid (sce_srefs_by_blk env)
      all_defs = M.unionWith combine_refs (M.unionWith combine_refs loc_map x_map) s_map
      cross_block_set = M.keysSet x_map

      btype_map = M.fromList [ (aid, ty)
                             | (ty, aid) <- (sb_publicDefs b) ++
                                            (sb_privateDefs b) ++
                                            [ (t, i) | (t, i, _) <- sb_methodPorts b ]
                             ]
      port_set  = S.fromList [ aid | (_, aid, _) <- sb_methodPorts b ]
      atask_set = S.fromList (sb_taskDefs b)
      isTopSysC = (genSysC flags) && (sce_top_sbid env == Just sbid)

      shouldMove aid =
          let sizeOkToMove = case M.lookup aid btype_map of
                               Just ty -> (ty == ATReal) ||
                                          ((not (isStringType ty)) &&
                                           (not (isTupleType ty)) &&
                                           ((aSize ty) <= 64))
                               Nothing -> False
              exprOkToMove  = S.notMember aid atask_set
              cfwfOkToMove  = noVcd || not ((isFire aid) && (keepFires flags))
              isPort        = aid `S.member` port_set
              portOkToMove  = noVcd || not (isPort && (keepFires flags))
              syscOkToMove  = not (isPort && isTopSysC)
              notCrossBlock = S.notMember aid cross_block_set
              notDirtyFlag  = getIdBaseString aid /= "__bsc_dirty"
          in sizeOkToMove && exprOkToMove && cfwfOkToMove &&
             portOkToMove && syscOkToMove && notCrossBlock && notDirtyFlag

      -- 1) single-function defs (split into block-local moves vs schedule-dest moves)
      (blk_single_moves, sched_moves) =
          foldl' (\(bm, sm) (aid, DF ws rs) ->
                    let fs = ws `S.union` rs
                    in if S.size fs == 1 && shouldMove aid
                       then let (fnm, is_sched) = S.findMin fs
                            in if is_sched
                               then let ty = M.findWithDefault
                                               (internalError "SimCOpt.optSimCCBlock btype_lookup")
                                               aid btype_map
                                        isP = S.member aid port_set
                                    in (bm, (fnm, (sbid, aid, ty, isP)) : sm)
                               else ((fnm, [aid]) : bm, sm)
                       else (bm, sm))
                 ([], [])
                 (M.toList all_defs)

      -- 2) multi-function non-port defs within this block where EVERY referencing
      --    function unconditionally writes the def before reading it
      multi_cands =
          [ (aid, S.toList fs)
          | (aid, DF ws rs) <- M.toList all_defs
          , let fs = ws `S.union` rs
          , S.size fs > 1
          , all (not . snd) (S.toList fs)
          , S.notMember aid port_set
          , shouldMove aid
          ]
      blk_multi_moves =
          if null multi_cands
          then []
          else let candSet = S.fromList (map fst multi_cands)
                   fnMap = M.fromList [ (sf_name f, f) | f <- fns ]
                   refFnNames = S.toList $ S.fromList [ fnm | (_, flocs) <- multi_cands, (fnm, _) <- flocs ]
                   badSet =
                     let refFns = [ f | fnm <- refFnNames, Just f <- [M.lookup fnm fnMap] ]
                     in if length refFns < 128
                        then S.unions [ collectReadBeforeWrite candSet (sf_body f) | f <- refFns ]
                        else let chunkSz = max 32 ((length refFns + 15) `div` 16)
                             in S.unions (parMapNF (S.unions . map (collectReadBeforeWrite candSet . sf_body))
                                                   (splitChunks chunkSz refFns))
               in [ (fnm, [aid])
                  | (aid, flocs) <- multi_cands
                  , S.notMember aid badSet
                  , (fnm, _) <- flocs ]

      move_map = M.fromListWith (++) (blk_single_moves ++ blk_multi_moves)
      moved_set = S.fromList (concat (M.elems move_map) ++ [ aid | (_, (_, aid, _, _)) <- sched_moves ])
      used_set  = M.keysSet all_defs
      isKept aid = S.member aid used_set && S.notMember aid moved_set
      isPortKept aid = S.notMember aid moved_set

      btype_lookup aid = case M.lookup aid btype_map of
                           Just ty -> ty
                           Nothing -> internalError "SimCOpt.optSimCCBlock btype_lookup"
      moveAndClean fn =
          let fname = sf_name fn
              moved_aids = sortOn getIdBaseString (M.findWithDefault [] fname move_map)
              new_defs = [ SFSDef (S.member aid port_set) (btype_lookup aid, aid) Nothing
                         | aid <- moved_aids ]
              fn1 = if null new_defs then fn else fn { sf_body = new_defs ++ sf_body fn }
          in removeUnusedLocals fn1

      sndOf3 (_, x, _) = x
      pubs  = filter (isKept . snd) (sb_publicDefs b)
      privs = filter (isKept . snd) (sb_privateDefs b)
      (promoted_privs, privs') =
          partition (\(_, aid) -> S.member aid cross_block_set) privs
      pubs' = if null promoted_privs
              then pubs
              else sortOn (getIdBaseString . snd) (pubs ++ promoted_privs)
      ports = filter (isPortKept . sndOf3) (sb_methodPorts b)
      parMapSndClean pairs =
          let n = length pairs
          in if n < 256
             then mapSnd moveAndClean pairs
             else let chunkSz = max 32 ((n + 15) `div` 16)
                  in concat (parMapNF (mapSnd moveAndClean) (splitChunks chunkSz pairs))
      rls   = [ (mcd, parMapSndClean fs) | (mcd, fs) <- sb_rules b ]
      meths = [ (mcd, parMapSndClean fs) | (mcd, fs) <- sb_methods b ]
      rsts  = map removeUnusedLocals (sb_resets b)
      b' = b { sb_publicDefs  = pubs'
             , sb_privateDefs = privs'
             , sb_methodPorts = ports
             , sb_rules       = rls
             , sb_methods     = meths
             , sb_resets      = rsts
             }
  in (b', sched_moves)

-- Apply schedule-dest moves and removeUnusedLocals to all SimCCScheds.
optSimCCScheds :: SimCOptEnv -> [(String, (SBId, AId, AType, Bool))] -> [SimCCSched] -> [SimCCSched]
optSimCCScheds env all_sched_moves scheds =
  let move_map = M.fromListWith (++) [ (fnm, [item]) | (fnm, item) <- all_sched_moves ]
      sqids_by_blk = sce_sqids_by_blk env
      inline aid = let q = getIdQualString aid
                       b = getIdBaseString aid
                       segs = filter (/=".") $ split (condense (oneOf ".")) q
                       name = intercalate "_" $ (map ("INST_"++) segs) ++ ["DEF_" ++ b]
                   in setIdBaseString (unQualId aid) name
      optSchedFn fn =
          let fname = sf_name fn
              moves = M.findWithDefault [] fname move_map
              fn1 = if null moves
                    then fn
                    else let lookupQids sbid aid =
                               M.findWithDefault S.empty aid
                                 (M.findWithDefault M.empty sbid sqids_by_blk)
                             sorted_defs = sortOn (\(_, (_, q)) -> (getIdQualString q, getIdBaseString q))
                                           [ (isPort, (ty, qual_id))
                                           | (sbid, aid, ty, isPort) <- moves
                                           , qual_id <- S.toList (lookupQids sbid aid) ]
                             new_defs = [ SFSDef isPort (ty, qual_id) Nothing
                                        | (isPort, (ty, qual_id)) <- sorted_defs ]
                             idmap = M.fromList [ (qual_id, inline qual_id)
                                                | (sbid, aid, _, _) <- moves
                                                , qual_id <- S.toList (lookupQids sbid aid) ]
                             body0 = new_defs ++ sf_body fn
                             body' = if M.null idmap
                                     then body0
                                     else parConcatMapNF 1024 (\s -> [renameIds idmap s]) body0
                         in fn { sf_body = body' }
          in removeUnusedLocalsSched fn1
  in [ s { sched_fn       = optSchedFn (sched_fn s)
         , sched_after_fn = fmap optSchedFn (sched_after_fn s)
         }
     | s <- scheds
     ]

simCOpt :: Bool -> Flags -> InstModMap ->
           ([SimCCBlock], [SimCCSched], [SimCCClockGroup], SimCCGateInfo) ->
           ([SimCCBlock], [SimCCSched], [SimCCClockGroup], SimCCGateInfo)
simCOpt noVcd flags instmodmap (blocks, scheds, clk_groups, gate_info) =
  let env = prepareSimCOpt noVcd flags instmodmap blocks scheds
      indexed = zip [(0 :: Int)..] blocks
      blockWeight b = length (sb_publicDefs b) + length (sb_privateDefs b) +
                      sum [ length (sf_body fn) | (_, fns) <- sb_rules b, (_, fn) <- fns ]
      sorted = sortOn (negate . blockWeight . snd) indexed
      optResults = parMapNF (\(idx, b) -> let (b', sm) = optSimCCBlock env b in (idx, (b', sm))) sorted
      ordered = map snd (sortOn fst optResults)
      blocks' = map fst ordered
      all_sched_moves = concatMap snd ordered
      scheds' = optSimCCScheds env all_sched_moves scheds
  in (blocks', scheds', clk_groups, gate_info)

dropTopInst :: Id -> Id
dropTopInst a = let q = (dropWhile (/= '.')) (getIdQualString a)
                in if (null q)
                   then unQualId a
                   else setIdQualString a (tail q)

-- ---------------------
-- Optimization that removes unused local defs from a SimCCFn

removeUnusedLocals :: SimCCFn -> SimCCFn
removeUnusedLocals fn =
    let body0 = sf_body fn
        local_defs = S.fromList [ aid | (SFSDef _ (_,aid) _) <- body0 ]
    in if S.null local_defs
       then fn
       else let used_defs = S.fromList (concatMap defs_read body0)
                collectAV (SFSAssignAction _ aid _ _) = [aid]
                collectAV (SFSCond _ ts fs) = concatMap collectAV ts ++ concatMap collectAV fs
                collectAV (SFSResets ss)    = concatMap collectAV ss
                collectAV (SFSParBatch ss)  = concatMap collectAV ss
                collectAV _                 = []
                action_values = S.fromList (concatMap collectAV body0)
                keep_defs = (used_defs `S.union` action_values)
                args = S.fromList (map snd (sf_args fn))
                isUnusedDef (SFSDef p (_,aid) _) =
                    (aid `S.notMember` keep_defs) || (p && (aid `S.member` args))
                isUnusedDef (SFSAssign p aid _)  =
                    (aid `S.member` local_defs) &&
                    ((aid `S.notMember` keep_defs) || (p && (aid `S.member` args)))
                isUnusedDef _                    = False
                filterStmts = concatMap go
                  where
                    go s | isUnusedDef s = []
                    go (SFSCond c ts fs) = [SFSCond c (filterStmts ts) (filterStmts fs)]
                    go (SFSResets ss)    = [SFSResets (filterStmts ss)]
                    go (SFSParBatch ss)  = [SFSParBatch (filterStmts ss)]
                    go s                 = [s]
                body = filterStmts body0
            in fn { sf_body = body }

-- Parallelized variant for huge top-level schedule functions
removeUnusedLocalsSched :: SimCCFn -> SimCCFn
removeUnusedLocalsSched fn =
    let body0 = sf_body fn
        local_defs = S.fromList [ aid | (SFSDef _ (_,aid) _) <- body0 ]
    in if S.null local_defs
       then fn
       else if length body0 < 1024
            then removeUnusedLocals fn
            else let chunkSz = max 256 ((length body0 + 15) `div` 16)
                     chunks = splitChunks chunkSz body0
                     used_defs = S.unions (parMapNF (S.fromList . concatMap defs_read) chunks)
                     collectAV (SFSAssignAction _ aid _ _) = [aid]
                     collectAV (SFSCond _ ts fs) = concatMap collectAV ts ++ concatMap collectAV fs
                     collectAV (SFSResets ss)    = concatMap collectAV ss
                     collectAV (SFSParBatch ss)  = concatMap collectAV ss
                     collectAV _                 = []
                     action_values = S.unions (parMapNF (S.fromList . concatMap collectAV) chunks)
                     keep_defs = used_defs `S.union` action_values
                     args = S.fromList (map snd (sf_args fn))
                     isUnusedDef (SFSDef p (_,aid) _) =
                         (aid `S.notMember` keep_defs) || (p && (aid `S.member` args))
                     isUnusedDef (SFSAssign p aid _)  =
                         (aid `S.member` local_defs) &&
                         ((aid `S.notMember` keep_defs) || (p && (aid `S.member` args)))
                     isUnusedDef _                    = False
                     filterStmts = concatMap go
                       where
                         go s | isUnusedDef s = []
                         go (SFSCond c ts fs) = [SFSCond c (filterStmts ts) (filterStmts fs)]
                         go (SFSResets ss)    = [SFSResets (filterStmts ss)]
                         go (SFSParBatch ss)  = [SFSParBatch (filterStmts ss)]
                         go s                 = [s]
                     body = concat (parMapNF filterStmts chunks)
                 in fn { sf_body = body }
