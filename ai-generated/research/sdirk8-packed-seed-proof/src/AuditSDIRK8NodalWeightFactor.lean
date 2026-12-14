module

public import AuditSDIRK8BarycentricLowMoments
public import AuditSDIRK8LegacyL
import all AuditSDIRK8LegacyL
import all AuditSDIRK8NodalMoments
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Data.Fin.Rev
import Init.Data.List.Erase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! The actual stored L factor is its nodal moment plus the affine
correction. Its reflected factor is the negative, not a weight-sign
assumption. This leaf does not identify the output weight b. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (clocks factorHeads moment nodal qadd qmul vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue
open IntegerGuard (D atClock zd momentNum nodalNum wDen diffDen excludedClockProduct
  eval_momentNum_nodalNum eval_momentNum_reflected)
open Polynomial RKResearch.Certified.CenteredMoments
open scoped Polynomial BigOperators

private theorem prod_range_erase {M : Type*} [CommMonoid M] {n : ℕ}
    (i : Fin n) (f : ℕ → M) :
    (((List.range n).erase i.val).map f).prod =
      ∏ j ∈ (Finset.univ.erase i), f j.val := by
  have hs : ((List.range n).erase i.val).toFinset =
      (Finset.univ.erase i).map Fin.valEmbedding := by
    ext j
    rw [List.mem_toFinset, (List.nodup_range (n := n)).mem_erase_iff, Finset.mem_map]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨⟨j,List.mem_range.mp hmem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      exact fun e => hne (congrArg Fin.val e)
    · rintro ⟨k, hk, rfl⟩
      exact ⟨fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e), List.mem_range.mpr k.isLt⟩
  have hn := List.Nodup.erase i.val (List.nodup_range (n := n))
  simpa only [hs, Finset.prod_map, Fin.valEmbedding_apply] using (List.prod_toFinset f hn).symm

-- Lean 4.34 uses a wrapper here; 4.36 retains the conversion as an alias.
set_option linter.deprecated false in
private theorem ofFinsupp_prod_list {K : Type*} [CommRing K]
    (p : List (AddMonoidAlgebra K ℕ)) :
    ofFinsupp p.prod = (p.map ofFinsupp).prod := by
  induction p with
  | nil => simp only [List.prod_nil, List.map_nil, ofFinsupp_one]
  | cons a p ih => simp only [List.prod_cons, ofFinsupp_mul, ih, List.map_cons]

set_option linter.deprecated false in
private theorem excluded_eq_nodal {K : Type*} [CommRing K] (y : K) (i : Fin 10) :
    ofFinsupp (excludedClockProduct y i) =
      Lagrange.nodal (Finset.univ.erase i) (fun j => eval (atClock j.val) y) := by
  unfold IntegerGuard.excludedClockProduct
  rw [ofFinsupp_prod_list, List.map_map, Lagrange.nodal_eq]
  simp only [Function.comp_def, ofFinsupp_sub, ofFinsupp_single,
    monomial_one_one_eq_X, monomial_zero_left]
  exact prod_range_erase i (fun j => X - C (eval (atClock j) y))

private theorem scaleRoots_nodal {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x : I → K) (d : K) :
    (Lagrange.nodal s x).scaleRoots d = Lagrange.nodal s (fun j => d*x j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Lagrange.nodal_empty, one_scaleRoots]
  | @insert i s hi ih =>
    simp only [Lagrange.nodal_eq, Finset.prod_insert hi,
      mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots] at ih ⊢
    rw [ih, mul_comm (x i) d]

set_option linter.deprecated false in
private theorem scaled_monomial_read {K : Type*} [Field K] [CharZero K]
    (p : K[X]) (degree : p.natDegree = 9) (d z : K) :
    finiteMonomialRead (d*z) (p.scaleRoots d).toFinsupp =
      (2520*d^9) * normalizedClockMoment z p := by
  simp only [finiteMonomialRead, normalizedClockMoment, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, lcoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (p.scaleRoots d).toFinsupp.coeff j.val = p.coeff j.val*d^(9-j.val) := by
    change (p.scaleRoots d).coeff j.val = _
    rw [coeff_scaleRoots, degree]
  have hj : j.val+(9-j.val) = 9 := by have h := j.isLt; omega
  rw [hc, LegacyRead.frac2520 j, mul_pow]
  calc
    _ = (2520*(d^j.val*d^(9-j.val))) *
        ((z^j.val / ((j.val+1 : ℕ) : K)) * p.coeff j.val) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [← pow_add, hj]

set_option linter.deprecated false in
/-- Exactly 2520 times the ninth power of the common clearing denominator. -/
theorem eval_momentNum_eq_normalizedClockMoment {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    eval (momentNum (nodalNum i.val)) y = (wDen : K) *
      normalizedClockMoment (qEval z y)
        (Lagrange.nodal (Finset.univ.erase i) (fun j => qEval (vecAt clocks j.val) y)) := by
  let x (j : Fin 10) := qEval (vecAt clocks j.val) y
  let n := Lagrange.nodal (Finset.univ.erase i) x
  have hdeg : n.natDegree = 9 := by
    simp only [n, Lagrange.natDegree_nodal,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hpoly : ofFinsupp (excludedClockProduct y i) = n.scaleRoots (D : K) := by
    change ofFinsupp (excludedClockProduct y i) =
      (Lagrange.nodal (Finset.univ.erase i) x).scaleRoots (D : K)
    rw [excluded_eq_nodal, scaleRoots_nodal]
    exact congrArg (Lagrange.nodal (Finset.univ.erase i))
      (funext (LegacyRead.legacy_clock_scale root))
  have hcoeff : excludedClockProduct y i = (n.scaleRoots (D : K)).toFinsupp :=
    congrArg (fun p : K[X] => p.toFinsupp) hpoly
  rw [eval_momentNum_nodalNum root i, LegacyRead.legacy_z_scale y, hcoeff]
  have hs : (wDen : K) = 2520*(D : K)^9 := by
    simp only [wDen, diffDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hs]
  exact scaled_monomial_read n hdeg (D : K) (qEval z y)

private theorem momentNum_mirror {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    eval (momentNum (nodalNum (9-i.val))) y = -eval (momentNum (nodalNum i.val)) y := by
  let v := eval zd y
  let t (j : Fin 5) := 2 * eval (atClock j.val) y-v
  let r (j : Fin 4) := (t (i.succAbove j))^2
  let H := ∑ k : Fin 5, ((315/(2*k.val+1) : ℕ) : K) * centeredQuarticCoeff r k * v^(2*k.val)
  let a := eval (momentNum (nodalNum i.val)) y
  let b := eval (momentNum (nodalNum (9-i.val))) y
  have ha : (2 : K)^9 * a = 8*t i*H := eval_momentNum_reflected root i false
  have hb : (2 : K)^9 * b = 8*(-t i)*H := eval_momentNum_reflected root i true
  have hn : (2 : K)^9 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))
  apply mul_left_cancel₀ hn
  change (2 : K)^9 * b = (2 : K)^9 * (-a)
  calc
    _ = 8*(-t i)*H := hb
    _ = -(8*t i*H) := by rw [mul_neg, neg_mul]
    _ = -((2 : K)^9*a) := congrArg Neg.neg ha.symm
    _ = _ := (mul_neg _ _).symm

private theorem affine_value {K : Type*} [Field K] (z x l : K) :
    (x-(1/2 : K)*z)*l = (affineWeightPatch z l).eval x := by
  simp only [affineWeightPatch, eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv, one_mul]
  ring

private theorem affine_mirror {K : Type*} [Field K] [CharZero K] (z x l : K) :
    (affineWeightPatch z l).eval (z-x) = -(affineWeightPatch z l).eval x := by
  simp only [affineWeightPatch, eval_mul, eval_sub, eval_X, eval_C]
  field_simp
  ring

/-- At the head and its physical reflection, the literal pre-derivative
factors are the nodal quadrature read plus the same affine patch. -/
theorem eval_legacy_L_nodal_pair {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    let k : Fin 10 := ⟨i.val, i.isLt.trans (by decide)⟩
    let x (j : Fin 10) := qEval (vecAt clocks j.val) y
    let v := qEval z y
    let R (j : Fin 10) := normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase j) x) +
      (affineWeightPatch v (qEval lambdaSeed y)).eval (x j)
    let l := qEval (vecAt factorHeads.2 i.val) y
    l = R k ∧ -l = R k.rev := by
  dsimp only
  let k : Fin 10 := ⟨i.val, i.isLt.trans (by decide)⟩
  let x (j : Fin 10) := qEval (vecAt clocks j.val) y
  let v := qEval z y
  let N (j : Fin 10) := normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase j) x)
  let A (j : Fin 10) := (affineWeightPatch v (qEval lambdaSeed y)).eval (x j)
  let l := qEval (vecAt factorHeads.2 i.val) y
  change l = N k+A k ∧ -l = N k.rev+A k.rev
  have hn : (wDen : K) ≠ 0 := by
    have hd : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
    simp only [wDen, diffDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by decide : (2520 : ℕ) ≠ 0)) (pow_ne_zero _ hd)
  have hfirst : eval (momentNum (nodalNum i.val)) y = (wDen : K) * N k :=
    eval_momentNum_eq_normalizedClockMoment root k
  have hmoment : qEval (moment (nodal i.val)) y = N k :=
    mul_left_cancel₀ hn ((LegacyRead.eval_legacy_moment_scaled root i
      (LegacyRead.legacy_z_scale y) (LegacyRead.legacy_clock_scale root)).symm.trans hfirst)
  have hhead : l = N k + A k := by
    change qEval (vecAt factorHeads.2 i.val) y = _
    rw [LegacyRead.legacy_L_slot, qadd, eval_addQ root, qmul, eval_mulQ root,
      LegacyRead.eval_qsub root, LegacyRead.eval_qscale, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, hmoment]
    exact congrArg (fun t : K => N k+t) (affine_value v (x k) (qEval lambdaSeed y))
  have hk : k.rev.val = 9-i.val := by
    rw [Fin.val_rev]
    change 10-(i.val+1) = 9-i.val
    omega
  have hlast : eval (momentNum (nodalNum (9-i.val))) y = (wDen : K) * N k.rev := by
    have h := eval_momentNum_eq_normalizedClockMoment root k.rev
    rw [hk] at h
    exact h
  have hN : N k.rev = -N k := by
    apply mul_left_cancel₀ hn
    rw [← hlast, mul_neg, ← hfirst]
    exact momentNum_mirror root i
  have hx : x k.rev = v-x k := by
    change qEval (vecAt clocks k.rev.val) y = _
    rw [hk]
    exact LegacyRead.legacy_clock_mirror root i
  have hA : A k.rev = -A k :=
    (congrArg ((affineWeightPatch v (qEval lambdaSeed y)).eval) hx).trans
      (affine_mirror v (x k) (qEval lambdaSeed y))
  refine ⟨hhead, ?_⟩
  rw [hhead, hN, hA, neg_add_rev, add_comm (-A k) (-N k)]

end RKResearch.Certified.SDIRK8ACWordWitness
