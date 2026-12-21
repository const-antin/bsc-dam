{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE CPP #-}
#if MIN_VERSION_GLASGOW_HASKELL(9,1,0,0)
#else
{-
This is needed for ghc 8.8.4 on Ubuntu 22.04 LTS, or else `type
ExprSubstCtx ctx a = SubstContext ctx (IExpr a)` triggers

* Non type-variable argument
    in the constraint: SubstContext ctx (IExpr a)
  (Use FlexibleContexts to permit this)
-}
{-# LANGUAGE FlexibleContexts #-}
#endif

module ISyntaxSubst(
        -- Public API
        tSubst,
        eSubst,
        etSubst,
        tSubstBatch,
        eSubstBatch,
        eSubstClosedBatch,
        -- Internal types (exposed for testing/debugging)
        SubstContext(..),
        SomeCtx(..),
        EmptyExpr(..),
        SingleExpr(..),
        BatchExpr(..),
        EmptyType(..),
        SingleType(..),
        BatchType(..),
        ExprSubstCtx,
        TypeSubstCtx
) where

import ISyntax
import Changed
import Id
import qualified Data.Set as S
import qualified Data.Map as M

-- ============================================================
-- Substitution contexts

-- Existential wrapper for when context type changes
data SomeCtx v where
  SomeCtx :: SubstContext ctx v => ctx -> SomeCtx v

-- Type family for batch context types
type family BatchCtx v where
  BatchCtx (IExpr a) = BatchExpr a
  BatchCtx IType = BatchTypeNorm

-- Typeclass for substitution contexts (unified for IExpr and IType)
class SubstContext ctx v | ctx -> v where
  lookupVar :: Id -> ctx -> Maybe v
  ctxIsEmpty :: ctx -> Bool
  ctxContainsVar :: Id -> ctx -> Bool
  ctxRemove :: Id -> ctx -> SomeCtx v
  ctxAdd :: Id -> v -> ctx -> BatchCtx v
  ctxNorm :: ctx -> v -> Changed v

-- Constraint synonyms for clarity
type ExprSubstCtx ctx a = SubstContext ctx (IExpr a)
type TypeSubstCtx ctx = SubstContext ctx IType

-- ============================================================
-- Expression substitution contexts

-- Empty context (size 0)
data EmptyExpr a = EmptyExpr

instance SubstContext (EmptyExpr a) (IExpr a) where
  lookupVar _ _ = Nothing
  ctxIsEmpty _ = True
  ctxContainsVar _ _ = False
  ctxRemove _ _ = SomeCtx (EmptyExpr :: EmptyExpr a)
  ctxAdd _ _ _ = error "ctxAdd on EmptyExpr: impossible (no free vars to cause alpha-conversion)"
  ctxNorm _ _ = Unchanged

-- Single substitution (size 1) - uses direct equality, no Map
data SingleExpr a = SingleExpr !Id !(IExpr a) !(S.Set Id)

instance SubstContext (SingleExpr a) (IExpr a) where
  lookupVar i' (SingleExpr i x _) = if i == i' then Just x else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleExpr _ _ fvs) = i' `S.member` fvs
  ctxRemove i' s@(SingleExpr i _ _) =
    if i == i' then SomeCtx (EmptyExpr :: EmptyExpr a) else SomeCtx s
  ctxAdd i' x' (SingleExpr i x fvs) =
    BatchExpr (M.fromList [(i,x), (i',x')]) (fvs `S.union` fVars x')
  ctxNorm _ _ = Unchanged

-- Batch substitution (size >= 2) - uses Map
data BatchExpr a = BatchExpr !(M.Map Id (IExpr a)) !(S.Set Id)

instance SubstContext (BatchExpr a) (IExpr a) where
  lookupVar i (BatchExpr m _) = M.lookup i m
  ctxIsEmpty _ = False  -- BatchExpr always has size >= 2
  ctxContainsVar i (BatchExpr _ fvs) = i `S.member` fvs
  ctxRemove i (BatchExpr m fvs) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx (EmptyExpr :: EmptyExpr a)
         1 -> let (j, x) = M.findMin m'
              in SomeCtx $ SingleExpr j x fvs
         _ -> SomeCtx $ BatchExpr m' fvs
  ctxAdd i x (BatchExpr m fvs) =
    BatchExpr (M.insert i x m) (fvs `S.union` fVars x)
  ctxNorm _ _ = Unchanged

-- ============================================================
-- Type substitution contexts

-- Empty type context
data EmptyType = EmptyType

instance SubstContext EmptyType IType where
  lookupVar _ _ = Nothing
  ctxIsEmpty _ = True
  ctxContainsVar _ _ = False
  ctxRemove _ _ = SomeCtx EmptyType
  ctxAdd _ _ _ = error "ctxAdd on EmptyType: impossible (no free vars to cause alpha-conversion)"
  ctxNorm _ _ = Unchanged

-- Single type substitution
data SingleType = SingleType !Id !IType !(S.Set Id)

instance SubstContext SingleType IType where
  lookupVar i' (SingleType i t _) = if i == i' then Just t else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleType _ _ fvs) = i' `S.member` fvs
  ctxRemove i' s@(SingleType i _ _) =
    if i == i' then SomeCtx EmptyType else SomeCtx s
  ctxAdd i' t' (SingleType i t fvs) =
    BatchTypeNorm (M.fromList [(i,t), (i',t')]) (fvs `S.union` fTVars t') (\ _ -> Unchanged)
  ctxNorm _ _ = Unchanged

-- Single type substitution with normalization
data SingleTypeNorm = SingleTypeNorm !Id !IType !(S.Set Id) !(IType -> Changed IType)

instance SubstContext SingleTypeNorm IType where
  lookupVar i' (SingleTypeNorm i t _ _) = if i == i' then Just t else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleTypeNorm _ _ fvs _) = i' `S.member` fvs
  ctxRemove i' s@(SingleTypeNorm i _ _ _) =
    if i == i' then SomeCtx EmptyType else SomeCtx s
  ctxAdd i' t' (SingleTypeNorm i t fvs norm) =
    BatchTypeNorm (M.fromList [(i,t), (i',t')]) (fvs `S.union` fTVars t') norm
  ctxNorm (SingleTypeNorm _ _ _ norm) = norm

-- Batch type substitution
data BatchType = BatchType !(M.Map Id IType) !(S.Set Id)

instance SubstContext BatchType IType where
  lookupVar i (BatchType m _) = M.lookup i m
  ctxIsEmpty _ = False
  ctxContainsVar i (BatchType _ fvs) = i `S.member` fvs
  ctxRemove i (BatchType m fvs) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx EmptyType
         1 -> let (j, t) = M.findMin m'
              in SomeCtx $ SingleType j t fvs
         _ -> SomeCtx $ BatchType m' fvs
  ctxAdd i t (BatchType m fvs) =
    BatchTypeNorm (M.insert i t m) (fvs `S.union` fTVars t) (\ _ -> Unchanged)
  ctxNorm _ _ = Unchanged

-- Batch type substitution with normalization
data BatchTypeNorm = BatchTypeNorm !(M.Map Id IType) !(S.Set Id) !(IType -> Changed IType)

instance SubstContext BatchTypeNorm IType where
  lookupVar i (BatchTypeNorm m _ _) = M.lookup i m
  ctxIsEmpty _ = False
  ctxContainsVar i (BatchTypeNorm _ fvs _) = i `S.member` fvs
  ctxRemove i (BatchTypeNorm m fvs norm) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx EmptyType
         1 -> let (j, t) = M.findMin m'
              in SomeCtx $ SingleTypeNorm j t fvs norm
         _ -> SomeCtx $ BatchTypeNorm m' fvs norm
  ctxAdd i t (BatchTypeNorm m fvs norm) =
    BatchTypeNorm (M.insert i t m) (fvs `S.union` fTVars t) norm
  ctxNorm (BatchTypeNorm _ _ norm) = norm

-- ============================================================
-- Type substitution

-- Internal type substitution with context
{-# SPECIALIZE tSubstWith :: EmptyType -> S.Set Id -> IType -> Changed IType #-}
{-# SPECIALIZE tSubstWith :: SingleType -> S.Set Id -> IType -> Changed IType #-}
{-# SPECIALIZE tSubstWith :: BatchType -> S.Set Id -> IType -> Changed IType #-}
tSubstWith :: TypeSubstCtx tctx => tctx -> S.Set Id -> IType -> Changed IType
tSubstWith tctx allIds t
    | ctxIsEmpty tctx = Unchanged
    | otherwise = sub tctx allIds t
  where
    -- sub needs to be polymorphic because the context type can change at
    -- ctxAdd (to batch) or ctxRemove (to single or empty)
    sub :: TypeSubstCtx tctx' => tctx' -> S.Set Id -> IType -> Changed IType
    sub tctx allIds tt@(ITForAll i k t) =
      case lookupVar i tctx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess tt because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call tSubstWith so that we check if the context is now empty.
          case ctxRemove i tctx of
            SomeCtx tctx' -> tSubstWith tctx' allIds tt
        Nothing ->
          if ctxContainsVar i tctx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                tctx'   = ctxAdd i (ITVar i') tctx
                allIds' = S.insert i' allIds
            in Changed $ ITForAll i' k $ changedOr t (sub tctx' allIds' t)
          else -- No conflict: continue with same context
            changed1 (ITForAll i k) (sub tctx allIds t)
    sub tctx allIds tt@(ITAp f a) =
      changed2 normITAp f a (sub tctx allIds f) (sub tctx allIds a)
    sub tctx _      tt@(ITVar i) = maybe Unchanged Changed (lookupVar i tctx)
    sub _    _      tt@(ITCon _ _ _) = Unchanged
    sub _    _      tt@(ITNum _) = Unchanged
    sub _    _      tt@(ITStr _) = Unchanged

-- Fast zero-allocation check for whether a type contains any free type variables.
hasFreeTVars :: IType -> Bool
hasFreeTVars = go S.empty
  where
    go !bound (ITVar i)        = not (i `S.member` bound)
    go !bound (ITAp f a)       = go bound f || go bound a
    go !bound (ITForAll i _ t) = go (S.insert i bound) t
    go _      (ITCon _ _ _)    = False
    go _      (ITNum _)        = False
    go _      (ITStr _)        = False

-- Fast monomorphic single closed type substitution (zero dictionaries, zero aTVars).
subSingleClosedType :: Id -> IType -> IType -> Changed IType
subSingleClosedType !k v = go
  where
    go (ITVar i)
      | i == k    = Changed v
      | otherwise = Unchanged
    go (ITAp f a) =
      case (go f, go a) of
        (Unchanged, Unchanged) -> Unchanged
        (cf, ca) -> Changed (normITAp (changedOr f cf) (changedOr a ca))
    go (ITForAll i ki body)
      | i == k    = Unchanged
      | otherwise = case go body of
                      Unchanged -> Unchanged
                      Changed b -> Changed (ITForAll i ki b)
    go (ITCon _ _ _) = Unchanged
    go (ITNum _)     = Unchanged
    go (ITStr _)     = Unchanged

-- Public API: single type substitution
{-# INLINE tSubst #-}
tSubst :: Id -> IType -> IType -> IType
tSubst i t ty
  | not (hasFreeTVars t) = changedOr ty (subSingleClosedType i t ty)
  | otherwise = changedOr ty (tSubstWith (SingleType i t (fTVars t)) (fTVars t `S.union` aTVars ty) ty)

-- Public API: batch type substitution
{-# INLINE tSubstBatch #-}
tSubstBatch :: M.Map Id IType -> IType -> IType
tSubstBatch typeMap t
  | M.null typeMap = t
  | M.size typeMap == 1 =
      let (i, ty) = M.findMin typeMap
      in tSubst i ty t
  | not (M.foldr (\ty acc -> hasFreeTVars ty || acc) False typeMap) =
      changedOr t (subClosedType typeMap t)
  | otherwise =
      let ftx = S.unions $ M.elems $ M.map fTVars typeMap
          tctx = BatchType typeMap ftx
          allIds = ftx `S.union` aTVars t
      in changedOr t (tSubstWith tctx allIds t)

-- ============================================================
-- Expression and type substitution

-- Helper: apply type and expression substitution to IConInfo.
-- tsubFn substitutes/normalizes types; esubFn substitutes expressions.
etSubstIConInfo :: (IType -> Changed IType) -> (IExpr a -> Changed (IExpr a))
                -> IConInfo a -> Changed (IConInfo a)
-- ICVerilog: substitute iConType and each type in vMethTs
etSubstIConInfo tsubFn _ ii@(ICVerilog { }) =
  changed2 (\t vts -> ii { iConType = t, vMethTs = vts })
           (iConType ii) (vMethTs ii)
           (tsubFn (iConType ii)) (mapChanged (mapChanged tsubFn) (vMethTs ii))
-- ICType: iConType is always itType (no free variables), only substitute iType
etSubstIConInfo tsubFn _ ii@(ICType { }) =
  changed1 (\t' -> ii { iType = t' }) (tsubFn (iType ii))
-- ICUndet: substitute iConType and recurse into optional expression
etSubstIConInfo tsubFn esubFn ii@(ICUndet { imVal = mval }) =
  changed2 (\ct mv -> ii { iConType = ct, imVal = mv })
           (iConType ii) mval
           (tsubFn (iConType ii)) (mapMaybeChanged esubFn mval)
-- ICClock: recurse into clock wires (iConType is always Bit 1, no substitution needed)
etSubstIConInfo _tsubFn esubFn ii@(ICClock { iClock = clk }) =
  changed1 (\clk' -> ii { iClock = clk' }) (subClk esubFn clk)
-- ICReset: recurse into reset wires (iConType is always Bit 1, no substitution needed)
etSubstIConInfo _tsubFn esubFn ii@(ICReset { iReset = rst }) =
  changed1 (\rst' -> ii { iReset = rst' }) (subRst esubFn rst)
-- ICInout: substitute iConType and recurse into inout (clock + reset + wire)
etSubstIConInfo tsubFn esubFn ii@(ICInout { iInout = io }) =
  changed2 (\ct io' -> ii { iConType = ct, iInout = io' })
           (iConType ii) io
           (tsubFn (iConType ii)) (subIo esubFn io)
-- ICLazyArray: substitute iConType and recurse into uninit expressions
-- (the array pointer itself is left alone)
etSubstIConInfo tsubFn esubFn ii@(ICLazyArray { uninit = mu }) =
  changed2 (\ct mu' -> ii { iConType = ct, uninit = mu' })
           (iConType ii) mu
           (tsubFn (iConType ii)) (mapMaybeChanged (subPair esubFn) mu)
-- ICDef: top-level definition; don't follow recursive references
etSubstIConInfo _ _ ii@(ICDef { }) = Unchanged
-- ICValue: evaluator-created definition; too late to substitute
etSubstIConInfo _ _ ii@(ICValue { }) = Unchanged
-- Catch-all: substitute iConType only
-- We do not have special handling for ICStateVar because we do not enter the
-- IStateVar it contains. This is because we don't want the IStateVars in ICStateVars
-- and the IStateVars store in the evaluator's monad to become inconsistent.
etSubstIConInfo tsubFn _ ii =
  changed1 (\t' -> ii { iConType = t' }) (tsubFn (iConType ii))

-- Helpers for recursing into clock/reset/inout structures
subClk :: (IExpr a -> Changed (IExpr a)) -> IClock a -> Changed (IClock a)
subClk esubFn clk =
  changed1 (\w -> clk { ic_wires = w }) (esubFn (ic_wires clk))

subRst :: (IExpr a -> Changed (IExpr a)) -> IReset a -> Changed (IReset a)
subRst esubFn rst =
  changed2 (\c w -> rst { ir_clock = c, ir_wire = w })
           (ir_clock rst) (ir_wire rst)
           (subClk esubFn (ir_clock rst)) (esubFn (ir_wire rst))

subIo :: (IExpr a -> Changed (IExpr a)) -> IInout a -> Changed (IInout a)
subIo esubFn io =
  changed3 (\c r w -> io { io_clock = c, io_reset = r, io_wire = w })
           (io_clock io) (io_reset io) (io_wire io)
           (subClk esubFn (io_clock io)) (subRst esubFn (io_reset io))
           (esubFn (io_wire io))

subPair :: (IExpr a -> Changed (IExpr a)) -> (IExpr a, IExpr a)
        -> Changed (IExpr a, IExpr a)
subPair esubFn (a, b) = changed2 (,) a b (esubFn a) (esubFn b)

-- Internal expression substitution with contexts
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> SingleTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> SingleTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
eSubstWith :: (ExprSubstCtx ectx a, TypeSubstCtx tctx)
           => ectx -> tctx -> S.Set Id -> IExpr a -> Changed (IExpr a)
eSubstWith ectx tctx allIds e
    | ctxIsEmpty ectx && ctxIsEmpty tctx = Unchanged
    | otherwise = sub ectx tctx allIds e
  where
    tSubWithNorm :: (TypeSubstCtx tctx') => tctx' -> S.Set Id -> IType -> Changed IType
    tSubWithNorm tctx allIds t =
      -- Need to normalize the entire type after substitution, because even if the original type is in normal form,
      -- we may substitute into a type function application that can now be reduced.
      changed1 (changedOrId $ ctxNorm tctx) $ tSubstWith tctx allIds t
    -- sub needs to be polymorphic because the context type can change at
    -- ctxAdd (to batch) or ctxRemove (to single or empty) for both contexts
    sub :: (ExprSubstCtx ectx' a, TypeSubstCtx tctx') => ectx' -> tctx' -> S.Set Id -> IExpr a -> Changed (IExpr a)
    sub ectx tctx allIds ee@(ILam i t e) =
      case lookupVar i ectx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess ee because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call eSubstWith so that we check if the context is now empty.
          case ctxRemove i ectx of
            SomeCtx ectx' -> eSubstWith ectx' tctx allIds ee
        Nothing ->
          if ctxContainsVar i ectx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                ectx'   = ctxAdd i (IVar i') ectx
                allIds' = S.insert i' allIds
                !t'     = changedOr t (tSubWithNorm tctx allIds' t)
                !e'     = changedOr e (sub ectx' tctx allIds' e)
            in Changed $ ILam i' t' e'
          else -- No conflict: continue with same contexts
            changed2 (ILam i) t e (tSubWithNorm tctx allIds t) (sub ectx tctx allIds e)
    sub ectx tctx allIds ee@(ILAM i k e) =
      case lookupVar i tctx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess ee because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call eSubstWith so that we check if both contexts are now empty.
          case ctxRemove i tctx of
            SomeCtx tctx' -> eSubstWith ectx tctx' allIds ee
        Nothing ->
          if ctxContainsVar i tctx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                tctx'   = ctxAdd i (ITVar i') tctx
                allIds' = S.insert i' allIds
                !e'     = changedOr e (sub ectx tctx' allIds' e)
            in Changed $ ILAM i' k e'
          else -- No conflict: continue with same contexts
            changed1 (ILAM i k) (sub ectx tctx allIds e)
    sub ectx _    _      ee@(IVar i) = maybe Unchanged Changed (lookupVar i ectx)
    sub ectx tctx allIds ee@(IAps f ts es) =
        changed3 IAps f ts es (sub ectx tctx allIds f) (mapChanged (tSubWithNorm tctx allIds) ts) (mapChanged (sub ectx tctx allIds) es)
    -- Use helper for IConInfo (handles both type and expression substitution)
    sub ectx tctx allIds ee@(ICon i ii) =
        changed1 (ICon i) (etSubstIConInfo (tSubWithNorm tctx allIds)
                                           (sub ectx tctx allIds) ii)
    sub _    _    _      ee@(IRefT _ _ _ _) = Unchanged  -- no free tyvar inside IRef

-- Public API: single expression substitution
{-# INLINE eSubst #-}
eSubst :: Id -> IExpr a -> IExpr a -> IExpr a
eSubst i x e
    | Changed e' <- result = e'
    | otherwise = e
  where fvx = fVars x
        allIds = fvx `S.union` aVars e
        result = eSubstWith (SingleExpr i x fvx) EmptyType allIds e

-- Public API: type substitution in expression
{-# INLINE etSubst #-}
etSubst :: forall a. Id -> IType -> IExpr a -> IExpr a
etSubst i t e
    | Changed e' <- result = e'
    | otherwise = e
  where ftx = fTVars t
        allIds = ftx `S.union` aVars e
        result = eSubstWith (EmptyExpr :: EmptyExpr a) (SingleType i t ftx) allIds e

-- Public API: batch expression and type substitution, with normalization
{-# INLINE eSubstBatch #-}
eSubstBatch :: forall a. (IType -> Changed IType) -> M.Map Id (IExpr a) -> M.Map Id IType -> IExpr a -> IExpr a
eSubstBatch norm exprMap typeMap e
    | exprSize == 0 && typeSize == 0 = e
    | Changed e' <- result = e'
    | otherwise = e
  where
    exprSize = M.size exprMap
    typeSize = M.size typeMap
    result = case (exprSize, typeSize) of
          (0, 1) -> let (i, t) = M.findMin typeMap
                        ftx = fTVars t
                    in eSubstWith (EmptyExpr :: EmptyExpr a) (SingleTypeNorm i t ftx norm) (ftx `S.union` aVars e) e
          (0, _) -> let ftx = S.unions $ M.elems $ M.map fTVars typeMap
                    in eSubstWith (EmptyExpr :: EmptyExpr a) (BatchTypeNorm typeMap ftx norm) (ftx `S.union` aVars e) e
          (1, 0) -> let (i, x) = M.findMin exprMap
                        fvx = fVars x
                    in eSubstWith (SingleExpr i x fvx) EmptyType (fvx `S.union` aVars e) e
          (1, 1) -> let (ei, ex) = M.findMin exprMap
                        (ti, tt) = M.findMin typeMap
                        fvx = fVars ex
                        ftx = fTVars tt
                    in eSubstWith (SingleExpr ei ex fvx) (SingleTypeNorm ti tt ftx norm) (fvx `S.union` ftx `S.union` aVars e) e
          (1, _) -> let (ei, ex) = M.findMin exprMap
                        fvx = fVars ex
                        ftx = S.unions $ M.elems $ M.map fTVars typeMap
                    in eSubstWith (SingleExpr ei ex fvx) (BatchTypeNorm typeMap ftx norm) (fvx `S.union` ftx `S.union` aVars e) e
          (_, 0) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                    in eSubstWith (BatchExpr exprMap fvx) EmptyType (fvx `S.union` aVars e) e
          (_, 1) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                        (ti, tt) = M.findMin typeMap
                        ftx = fTVars tt
                    in eSubstWith (BatchExpr exprMap fvx) (SingleTypeNorm ti tt ftx norm) (fvx `S.union` ftx `S.union` aVars e) e
          (_, _) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                        ftx = S.unions $ M.elems $ M.map fTVars typeMap
                    in eSubstWith (BatchExpr exprMap fvx) (BatchTypeNorm typeMap ftx norm) (fvx `S.union` ftx `S.union` aVars e) e

-- Fast path for closed expression substitution maps (all values in exprMap
-- came from IExpand's toHeap and have no free value vars). Uses monomorphic,
-- zero-dictionary specialized walkers that skip type traversals entirely when
-- typeMap is empty and skip alpha-conversion checks when typeMap is closed.
{-# INLINE eSubstClosedBatch #-}
eSubstClosedBatch :: forall a. (IType -> Changed IType) -> M.Map Id (IExpr a) -> M.Map Id IType -> IExpr a -> IExpr a
eSubstClosedBatch norm exprMap typeMap e
    | M.null exprMap && M.null typeMap = e
    | M.null typeMap =
        case M.size exprMap of
          1 -> let (i, x) = M.findMin exprMap
               in changedOr e (subSingleClosedExpr i x e)
          _ -> changedOr e (subBatchClosedExpr exprMap e)
    | otherwise =
        if not (M.foldr (\t acc -> hasFreeTVars t || acc) False typeMap)
          then changedOr e (subClosedExprType norm exprMap typeMap e)
          else -- Rare fallback: typeMap contains free type variables
               let ftx = if M.size typeMap == 1
                         then fTVars (snd (M.findMin typeMap))
                         else S.unions $ M.elems $ M.map fTVars typeMap
                   result = case (M.size exprMap, M.size typeMap) of
                        (0, 1) -> let (i, t) = M.findMin typeMap
                                  in eSubstWith (EmptyExpr :: EmptyExpr a) (SingleTypeNorm i t ftx norm) (ftx `S.union` aVars e) e
                        (0, _) -> eSubstWith (EmptyExpr :: EmptyExpr a) (BatchTypeNorm typeMap ftx norm) (ftx `S.union` aVars e) e
                        (1, 1) -> let (ei, ex) = M.findMin exprMap
                                      (ti, tt) = M.findMin typeMap
                                  in eSubstWith (SingleExpr ei ex S.empty) (SingleTypeNorm ti tt ftx norm) (ftx `S.union` aVars e) e
                        (1, _) -> let (ei, ex) = M.findMin exprMap
                                  in eSubstWith (SingleExpr ei ex S.empty) (BatchTypeNorm typeMap ftx norm) (ftx `S.union` aVars e) e
                        (_, 1) -> let (ti, tt) = M.findMin typeMap
                                  in eSubstWith (BatchExpr exprMap S.empty) (SingleTypeNorm ti tt ftx norm) (ftx `S.union` aVars e) e
                        (_, _) -> eSubstWith (BatchExpr exprMap S.empty) (BatchTypeNorm typeMap ftx norm) (ftx `S.union` aVars e) e
               in changedOr e result

-- Monomorphic closed single-expr substitution (typeMap is empty: zero type walks!)
subSingleClosedExpr :: Id -> IExpr a -> IExpr a -> Changed (IExpr a)
subSingleClosedExpr !k v = go
  where
    go (IVar i)
      | i == k    = Changed v
      | otherwise = Unchanged
    go (IAps f ts es) =
      case (go f, mapChanged go es) of
        (Unchanged, Unchanged) -> Unchanged
        (cf, ces) -> Changed (IAps (changedOr f cf) ts (changedOr es ces))
    go (ILam i t body)
      | i == k    = Unchanged
      | otherwise = case go body of
                      Unchanged -> Unchanged
                      Changed b -> Changed (ILam i t b)
    go (ILAM i ki body) =
      case go body of
        Unchanged -> Unchanged
        Changed b -> Changed (ILAM i ki b)
    go (ICon i ii) =
      case subIconExpr go ii of
        Unchanged  -> Unchanged
        Changed ii' -> Changed (ICon i ii')
    go (IRefT _ _ _ _) = Unchanged

-- Monomorphic closed batch-expr substitution (typeMap is empty: zero type walks!)
subBatchClosedExpr :: M.Map Id (IExpr a) -> IExpr a -> Changed (IExpr a)
subBatchClosedExpr !m0 = go m0
  where
    go !m (IVar i) = maybe Unchanged Changed (M.lookup i m)
    go !m (IAps f ts es) =
      case (go m f, mapChanged (go m) es) of
        (Unchanged, Unchanged) -> Unchanged
        (cf, ces) -> Changed (IAps (changedOr f cf) ts (changedOr es ces))
    go !m (ILam i t body) =
      let m' = if M.member i m then M.delete i m else m
      in if M.null m'
           then Unchanged
           else case go m' body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ILam i t b)
    go !m (ILAM i ki body) =
      case go m body of
        Unchanged -> Unchanged
        Changed b -> Changed (ILAM i ki b)
    go !m (ICon i ii) =
      case subIconExpr (go m) ii of
        Unchanged   -> Unchanged
        Changed ii' -> Changed (ICon i ii')
    go _ (IRefT _ _ _ _) = Unchanged

-- Only these 5 IConInfo variants can contain sub-expressions.
{-# INLINE subIconExpr #-}
subIconExpr :: (IExpr a -> Changed (IExpr a)) -> IConInfo a -> Changed (IConInfo a)
subIconExpr esub ii@(ICUndet { imVal = Just val }) =
  case esub val of
    Unchanged  -> Unchanged
    Changed v' -> Changed (ii { imVal = Just v' })
subIconExpr esub ii@(ICClock { iClock = clk }) =
  changed1 (\clk' -> ii { iClock = clk' }) (subClk esub clk)
subIconExpr esub ii@(ICReset { iReset = rst }) =
  changed1 (\rst' -> ii { iReset = rst' }) (subRst esub rst)
subIconExpr esub ii@(ICInout { iInout = io }) =
  changed1 (\io' -> ii { iInout = io' }) (subIo esub io)
subIconExpr esub ii@(ICLazyArray { uninit = Just u }) =
  changed1 (\u' -> ii { uninit = Just u' }) (subPair esub u)
subIconExpr _ _ = Unchanged

-- Monomorphic closed type substitution (all values in tmap have no free TVars).
subClosedType :: M.Map Id IType -> IType -> Changed IType
subClosedType !tm0
  | M.size tm0 == 1 = let (k, v) = M.findMin tm0 in subSingleClosedType k v
  | otherwise       = go tm0
  where
    go !tm (ITVar i) = maybe Unchanged Changed (M.lookup i tm)
    go !tm (ITAp f a) =
      case (go tm f, go tm a) of
        (Unchanged, Unchanged) -> Unchanged
        (cf, ca) -> Changed (normITAp (changedOr f cf) (changedOr a ca))
    go !tm (ITForAll i k body) =
      let tm' = if M.member i tm then M.delete i tm else tm
      in if M.null tm'
           then Unchanged
           else case go tm' body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ITForAll i k b)
    go _ (ITCon _ _ _) = Unchanged
    go _ (ITNum _)     = Unchanged
    go _ (ITStr _)     = Unchanged

-- Monomorphic closed expr+type substitution with normalization (zero dictionaries,
-- zero alpha-conversion checks because both exprMap and typeMap are closed).
-- Specializes empty/single exprMap and common IConInfo variants to avoid Map
-- lookups and closure allocations.
subClosedExprType :: (IType -> Changed IType) -> M.Map Id (IExpr a) -> M.Map Id IType -> IExpr a -> Changed (IExpr a)
subClosedExprType norm !em0 !tm0
  | M.null em0       = subClosedTypeOnly norm tm0
  | M.size em0 == 1  = let (ek, ev) = M.findMin em0 in subSingleClosedExprType norm ek ev tm0
  | otherwise        = go em0 tm0
  where
    tSub !tm t =
      if M.null tm then Unchanged
      else case subClosedType tm t of
             Unchanged -> Unchanged
             Changed t' -> Changed (changedOrId norm t')

    go !em _ (IVar i) =
      if M.null em then Unchanged else maybe Unchanged Changed (M.lookup i em)
    go !em !tm (IAps f ts es) =
      let cf  = go em tm f
          cts = if M.null tm then Unchanged else mapChanged (tSub tm) ts
          ces = mapChanged (go em tm) es
      in changed3 IAps f ts es cf cts ces
    go !em !tm (ILam i t body) =
      let em' = if M.member i em then M.delete i em else em
          ct  = tSub tm t
          cb  = if M.null em' && M.null tm then Unchanged else go em' tm body
      in changed2 (ILam i) t body ct cb
    go !em !tm (ILAM i ki body) =
      let tm' = if M.member i tm then M.delete i tm else tm
      in if M.null em && M.null tm'
           then Unchanged
           else case go em tm' body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ILAM i ki b)
    go !em !tm (ICon i ii) =
      if M.null tm
        then case subIconExpr (go em tm) ii of
               Unchanged   -> Unchanged
               Changed ii' -> Changed (ICon i ii')
        else case ii of
               ICDef {}   -> Unchanged
               ICValue {} -> Unchanged
               ICPrim {}  -> case tSub tm (iConType ii) of
                               Unchanged  -> Unchanged
                               Changed t' -> Changed (ICon i (ii { iConType = t' }))
               ICSel {}   -> case tSub tm (iConType ii) of
                               Unchanged  -> Unchanged
                               Changed t' -> Changed (ICon i (ii { iConType = t' }))
               ICTuple {} -> case tSub tm (iConType ii) of
                               Unchanged  -> Unchanged
                               Changed t' -> Changed (ICon i (ii { iConType = t' }))
               ICCon {}   -> case tSub tm (iConType ii) of
                               Unchanged  -> Unchanged
                               Changed t' -> Changed (ICon i (ii { iConType = t' }))
               ICInt {}   -> case tSub tm (iConType ii) of
                               Unchanged  -> Unchanged
                               Changed t' -> Changed (ICon i (ii { iConType = t' }))
               _          -> changed1 (ICon i) (etSubstIConInfo (tSub tm) (go em tm) ii)
    go _ _ (IRefT _ _ _ _) = Unchanged

-- Specialized closed type-only substitution (exprMap is empty: zero expr lookups!)
subClosedTypeOnly :: (IType -> Changed IType) -> M.Map Id IType -> IExpr a -> Changed (IExpr a)
subClosedTypeOnly norm !tm0 = go tm0
  where
    tSub !tm t =
      case subClosedType tm t of
        Unchanged  -> Unchanged
        Changed t' -> Changed (changedOrId norm t')

    go _ (IVar _) = Unchanged
    go !tm (IAps f ts es) =
      changed3 IAps f ts es (go tm f) (mapChanged (tSub tm) ts) (mapChanged (go tm) es)
    go !tm (ILam i t body) =
      changed2 (ILam i) t body (tSub tm t) (go tm body)
    go !tm (ILAM i ki body) =
      let tm' = if M.member i tm then M.delete i tm else tm
      in if M.null tm'
           then Unchanged
           else case go tm' body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ILAM i ki b)
    go !tm (ICon i ii) =
      case ii of
        ICDef {}   -> Unchanged
        ICValue {} -> Unchanged
        ICPrim {}  -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICSel {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICTuple {} -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICCon {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICInt {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        _          -> changed1 (ICon i) (etSubstIConInfo (tSub tm) (go tm) ii)
    go _ (IRefT _ _ _ _) = Unchanged

-- Specialized closed single-expr + type substitution (direct Id compare, zero Map lookup!)
subSingleClosedExprType :: (IType -> Changed IType) -> Id -> IExpr a -> M.Map Id IType -> IExpr a -> Changed (IExpr a)
subSingleClosedExprType norm !ek ev !tm0 = go tm0
  where
    tSub !tm t =
      case subClosedType tm t of
        Unchanged  -> Unchanged
        Changed t' -> Changed (changedOrId norm t')

    go _ (IVar i)
      | i == ek   = Changed ev
      | otherwise = Unchanged
    go !tm (IAps f ts es) =
      changed3 IAps f ts es (go tm f) (mapChanged (tSub tm) ts) (mapChanged (go tm) es)
    go !tm (ILam i t body)
      | i == ek   = changed2 (ILam i) t body (tSub tm t) (subClosedTypeOnly norm tm body)
      | otherwise = changed2 (ILam i) t body (tSub tm t) (go tm body)
    go !tm (ILAM i ki body) =
      let tm' = if M.member i tm then M.delete i tm else tm
      in if M.null tm'
           then case subSingleClosedExpr ek ev body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ILAM i ki b)
           else case go tm' body of
                  Unchanged -> Unchanged
                  Changed b -> Changed (ILAM i ki b)
    go !tm (ICon i ii) =
      case ii of
        ICDef {}   -> Unchanged
        ICValue {} -> Unchanged
        ICPrim {}  -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICSel {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICTuple {} -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICCon {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        ICInt {}   -> case tSub tm (iConType ii) of
                        Unchanged  -> Unchanged
                        Changed t' -> Changed (ICon i (ii { iConType = t' }))
        _          -> changed1 (ICon i) (etSubstIConInfo (tSub tm) (go tm) ii)
    go _ (IRefT _ _ _ _) = Unchanged

{-# INLINE mapChanged #-}
mapChanged :: (a -> Changed a) -> [a] -> Changed [a]
mapChanged _ [] = Unchanged
mapChanged f xs0@(x:xs) = changed2 (:) x xs (f x) (mapChanged f xs)
