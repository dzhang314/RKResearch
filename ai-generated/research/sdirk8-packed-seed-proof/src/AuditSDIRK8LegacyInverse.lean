module

public import AuditSDIRK8LegacyLFromHeadQ
public import AuditSDIRK8PrimitiveFLeaves
public import AuditSDIRK8PrimitiveFNormalization
public import PrimitiveFComplete
public import CArmComplete
public import TerminalGridComplete
public import EAttachComplete

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse

open IntegerPolyRootReplay IntegerPolyRootReplay.RationalResidue
open IntegerPolyRootReplay.ClearedProduct IntegerPolyRootReplay.ScaledResidueChain
open ConstructorInternal (vec vecAt factorHeads allFactors ell deltaNumerator)
open IntegerGuard (D Dlambda diffDen diffNum zProd ellNum deltaNum)
open CenteredF (dInt lambdaInt headCenter headQ)
open scoped BigOperators

private theorem prod_range5 {M : Type*} [CommMonoid M] (f : Nat → M) :
    ((List.range 5).map f).prod = ∏ i : Fin 5, f i.val := by
  have h : (List.range 5).map f = List.ofFn (fun i : Fin 5 => f i.val) := rfl
  rw [h, List.prod_ofFn]

private theorem eval_vec5 {K : Type*} [Field K] (y : K) (f : Nat → QP) :
    (((vec 5 f).toList).map (fun p => qEval p y)).prod =
      ∏ i : Fin 5, qEval (vecAt (vec 5 f) i.val) y := by
  calc
    _ = ((List.range 5).map (fun j => qEval (f j) y)).prod := by
      change (((List.range 5).map f).map (fun p => qEval p y)).prod = _
      simp only [List.map_map, Function.comp_def]
    _ = ∏ i : Fin 5, qEval (f i.val) y := prod_range5 _
    _ = _ := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [vecAt, vec, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]

private theorem eval_guard_head_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    qEval guardProduct y =
      (∏ i : Fin 5, qEval (vecAt factorHeads.1 i.val) y) *
      (∏ i : Fin 5, qEval (vecAt factorHeads.2 i.val) y) *
      qEval ell y * qEval deltaNumerator y := by
  change qEval (prodQ P 28 (allFactors factorHeads.1 factorHeads.2)) y = _
  rw [eval_prodQ root]
  simp only [allFactors, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, factorHeads]
  rw [eval_vec5, eval_vec5]
  ac_rfl

private theorem eval_diff_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    eval (zProd ((List.range 5).map diffNum)) y =
      (D : K)^45*(∏ i : Fin 5, qEval (vecAt factorHeads.1 i.val) y) := by
  rw [zProd, eval_prodZ root, List.map_map, prod_range5]
  have h : (∏ i : Fin 5, eval (diffNum i.val) y) =
      ∏ i : Fin 5, (D : K)^9 * qEval (vecAt factorHeads.1 i.val) y := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simpa only [diffDen, Nat.cast_pow] using LegacyRead.eval_legacy_diff_scaled root i
  simpa only [Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Function.comp_def] using h

private def weightScale (K : Type*) [CommRing K] : K := 161280*(D : K)^9*(Dlambda : K)

private theorem eval_L_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    (weightScale K)^5*(∏ i : Fin 5, qEval (vecAt factorHeads.2 i.val) y) =
      (∏ i : Fin 5, headCenter y i)*((dInt : K)^40*(∏ i : Fin 5, (headQ i).read y)) := by
  have h : (∏ i : Fin 5, weightScale K * qEval (vecAt factorHeads.2 i.val) y) =
      ∏ i : Fin 5, headCenter y i*((dInt : K)^8*(headQ i).read y) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact CenteredF.eval_legacy_L_from_headQ root i
  simpa only [Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul] using h

private theorem eval_F_product {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    eval (scale PrimitiveF.finalContent PrimitiveEAttachment.Data.f0) y =
      (∏ i : Fin 5, (headQ i).read y)*eval ellNum y*eval deltaNum y := by
  have hd : PrimitiveF.deltaValue.read y = eval deltaNum y :=
    (PrimitiveF.eval_deltaValue_factored root).trans (LegacyRead.eval_deltaNum_factored root).symm
  rw [Fin.prod_univ_five, ← PrimitiveF.eval_ellValue y, ← hd]
  exact PrimitiveF.eval_primitiveF_checked root

private theorem eval_C_content {K : Type*} [CommRing K] (y : K) :
    PrimitiveC.groupedRow.out.read y =
      (PrimitiveC.groupedCommon : K)*(PrimitiveC.groupedLocal : K)*eval PrimitiveCTerminal.c0 y := by
  simp only [PrimitiveC.groupedRow, PrimitiveCTerminal.c0, Value.read, eval_scale, Int.cast_mul]

private def tau (K : Type*) [CommRing K] : K :=
  (4 : K)^20*(D : K)^45*(weightScale K)^5*(6*(D : K))*(30*(D : K)^3)*
    (PrimitiveEAttachment.Data.uDen : K)

private theorem tau_matches_scale {K : Type*} [CommRing K] :
    (PrimitiveC.groupedCommon : K)*(PrimitiveC.groupedLocal : K)*
      ((dInt : K)^40*(PrimitiveF.finalContent : K))*(PrimitiveEAttachment.Data.k : K)*
        (PrimitiveCTerminal.Data.tau0 : K) = tau K := by
  calc
    _ = ((4 : K)^20*161280^5*180)*(D : K)^94*(Dlambda : K)^5*
        (PrimitiveEAttachment.Data.uDen : K) := by
      simpa only [PrimitiveF.uDenInt, lambdaInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.ofNat_eq_natCast, Int.cast_natCast] using
          congrArg (fun n : Int => (n : K)) PrimitiveF.total_scale_checked
    _ = _ := by unfold tau weightScale; ring

private theorem uDen_nonzero : PrimitiveEAttachment.Data.uDen ≠ 0 := by decide +kernel

/-- The evaluated legacy guard is one. No factor or stage clock is
canceled: only the common nonzero integer scale of the entire product. -/
theorem eval_guardProduct_mul_groupInverse {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    qEval guardProduct y * qEval groupInverse y = 1 := by
  have hD : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
  have hDl : (Dlambda : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
  have hU : (PrimitiveEAttachment.Data.uDen : K) ≠ 0 := Nat.cast_ne_zero.mpr uDen_nonzero
  have h4 : (4 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (4 : Nat) ≠ 0)
  have h6 : (6 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (6 : Nat) ≠ 0)
  have h30 : (30 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (30 : Nat) ≠ 0)
  have h161280 : (161280 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (161280 : Nat) ≠ 0)
  have hS : weightScale K ≠ 0 :=
    mul_ne_zero (mul_ne_zero h161280 (pow_ne_zero _ hD)) hDl
  have hτ : tau K ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ hD)) (pow_ne_zero _ hS))
        (mul_ne_zero h6 hD)) (mul_ne_zero h30 (pow_ne_zero _ hD))) hU
  have hu : (PrimitiveEAttachment.Data.uDen : K)*qEval groupInverse y =
      eval PrimitiveEAttachment.Data.u0 y := by
    rw [PrimitiveEAttachment.eval_groupInverse_seed, mul_div_cancel₀ _ hU]
  have hc : PrimitiveC.groupedRow.out.read y =
      (∏ i : Fin 5, headCenter y i)*
        ((4 : K)^20*((D : K)^45*(∏ i : Fin 5, qEval (vecAt factorHeads.1 i.val) y))) := by
    rw [← eval_diff_product root]
    exact PrimitiveC.eval_grouped_C_checked root
  have hf := eval_F_product root
  have ⟨he, hd⟩ := LegacyRead.eval_legacy_ell_delta_scaled root
  apply mul_left_cancel₀ hτ
  rw [mul_one]
  calc
    _ =
      ((D : K)^45*(∏ i : Fin 5, qEval (vecAt factorHeads.1 i.val) y)) *
      ((weightScale K)^5*(∏ i : Fin 5, qEval (vecAt factorHeads.2 i.val) y)) *
      (6*(D : K)*qEval ell y) * (30*(D : K)^3*qEval deltaNumerator y) *
      ((PrimitiveEAttachment.Data.uDen : K)*qEval groupInverse y)*(4 : K)^20 := by
        rw [eval_guard_head_product root]
        unfold tau
        ring
    _ = PrimitiveC.groupedRow.out.read y * (dInt : K)^40 *
      eval (scale PrimitiveF.finalContent PrimitiveEAttachment.Data.f0) y *
      eval PrimitiveEAttachment.Data.u0 y := by
        rw [eval_L_product root, ← he, ← hd, hu, hc, hf]
        ring
    _ = (PrimitiveC.groupedCommon : K)*(PrimitiveC.groupedLocal : K)*
      ((dInt : K)^40*(PrimitiveF.finalContent : K)) *
      (eval PrimitiveCTerminal.c0 y *
        (eval PrimitiveEAttachment.Data.f0 y * eval PrimitiveEAttachment.Data.u0 y)) := by
        rw [eval_C_content, eval_scale]
        ring
    _ = (PrimitiveC.groupedCommon : K)*(PrimitiveC.groupedLocal : K)*
      ((dInt : K)^40*(PrimitiveF.finalContent : K))*(PrimitiveEAttachment.Data.k : K)*
        (PrimitiveCTerminal.Data.tau0 : K) := by
        rw [PrimitiveEAttachment.attachment_read_checked root]
        calc
          _ = (PrimitiveC.groupedCommon : K)*(PrimitiveC.groupedLocal : K)*
              ((dInt : K)^40*(PrimitiveF.finalContent : K))*(PrimitiveEAttachment.Data.k : K)*
              (eval PrimitiveCTerminal.c0 y * eval PrimitiveCTerminal.Data.e0 y) := by ring
          _ = _ := by rw [PrimitiveCTerminal.terminal_read_checked root]
    _ = _ := tau_matches_scale

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse
