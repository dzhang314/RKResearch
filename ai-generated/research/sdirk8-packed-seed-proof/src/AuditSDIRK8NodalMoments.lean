module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard
public import RKCert.ReviewedNative.CenteredMonomialMoments
public import Mathlib.Algebra.BigOperators.Fin

import RKCert.ReviewedNative.ObservedIndexedFold
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! At a selector root, the actual integer fold reads the ordinary stage-clock
coefficients with the same ten weights as the centered moment calculation. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open RKResearch.Certified.ObservedIndexedFold RKResearch.Certified.CenteredMoments
open scoped BigOperators

theorem eval_zPowers {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (j : Fin 10) :
    eval (zPowers.getD j.val []) y = (eval zd y) ^ j.val := by
  have hone : eval ([1] : ZP) y = 1 := by simp [eval]
  have hstep (v : ZP) : eval (zMul zd v) y = eval zd y * eval v y :=
    eval_mulZ root 28 zd v
  change eval ((powerPrefix [1] [] (fun v => zMul zd v) 9).getD j.val []) y = _
  exact (observe_powerPrefix (fun v => eval v y) [1] [] (fun v => zMul zd v)
    (eval zd y) hone hstep 9).2 j.val (Nat.le_of_lt_succ j.isLt)

/-- The actual list fold agrees with the abstract coefficient read. The ten
coefficient equations are a representation bridge, not an order condition. -/
theorem eval_momentNum_read {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (p : List ZP) (len : p.length = 10)
    (q : AddMonoidAlgebra K ℕ)
    (coeffs : ∀ i : Fin 10, q.coeff i.val = eval (p.getD i.val []) y) :
    eval (momentNum p) y = finiteMonomialRead (eval zd y) q := by
  let g (o : ZP) (s : ZP × ℕ) : ZP :=
    add o (scale (Int.ofNat (2520 / (s.2 + 1))) (zMul s.1 (zPowers.getD s.2 [])))
  let term (v : ZP) (j : ℕ) : K :=
    ((2520 / (j + 1) : Nat) : K) * eval (zPowers.getD j []) y * eval v y
  have hstep (o v : ZP) (j : ℕ) : eval (g o (v, j)) y = eval o y + term v j := by
    change eval (add o (scale (Int.ofNat (2520 / (j + 1)))
      (zMul v (zPowers.getD j [])))) y = eval o y + term v j
    rw [eval_add, eval_scale, Int.ofNat_eq_natCast, Int.cast_natCast, zMul, eval_mulZ root]
    dsimp only [term]
    ac_rfl
  have hfold := observe_foldl_zipIdx (fun a => eval a y) g term hstep [] p [] 0
  have hempty : eval ([] : ZP) y = 0 := rfl
  have hsum : eval (momentNum p) y = ∑ i : Fin p.length, term (p.getD i.val []) i.val := by
    change eval ((p.zipIdx 0).foldl g []) y = _
    simpa only [hempty, zero_add] using hfold
  rw [hsum, len, finiteMonomialRead]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only [term]
  rw [eval_zPowers root i, coeffs i]

#print axioms eval_zPowers
#print axioms eval_momentNum_read

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

/-! Reading the actual punctured nodal list as a stage-clock polynomial.
All arithmetic below is symbolic after observing at the selector root. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open RKResearch.Certified.CenteredMoments

private noncomputable abbrev X (K : Type*) [CommRing K] : AddMonoidAlgebra K ℕ :=
  AddMonoidAlgebra.single 1 1

private noncomputable abbrev C (K : Type*) [CommRing K] : K →+* AddMonoidAlgebra K ℕ :=
  AddMonoidAlgebra.singleZeroRingHom

private noncomputable def clockHorner {K : Type*} [CommRing K]
    (y : K) : List ZP → AddMonoidAlgebra K ℕ
  | [] => 0
  | a :: as => C K (eval a y) + X K * clockHorner y as

private theorem shift_coeff_zero {K : Type*} [CommRing K] (q : AddMonoidAlgebra K ℕ) :
    (X K * q).coeff 0 = 0 := by
  apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
  intro j
  omega

private theorem shift_coeff_succ {K : Type*} [CommRing K]
    (q : AddMonoidAlgebra K ℕ) (j : ℕ) :
    (X K * q).coeff (j + 1) = q.coeff j := by
  have h : ∀ d ∈ q.coeff.support, 1 + d = j + 1 ↔ d = j := by
    intro d _
    omega
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff j h, one_mul]

private theorem clockHorner_coeff {K : Type*} [CommRing K]
    (y : K) (p : List ZP) (j : ℕ) :
    (clockHorner y p).coeff j = eval (p.getD j []) y := by
  induction p generalizing j with
  | nil => simp [clockHorner, eval]
  | cons a as ih =>
      cases j with
      | zero =>
          change (AddMonoidAlgebra.single 0 (eval a y) + X K * clockHorner y as).coeff 0 =
            eval ((a :: as).getD 0 []) y
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same, shift_coeff_zero, add_zero, List.getD_cons_zero]
      | succ j =>
          have hn : (0 : ℕ) ≠ j + 1 := by omega
          change (AddMonoidAlgebra.single 0 (eval a y) + X K * clockHorner y as).coeff (j + 1) =
            eval ((a :: as).getD (j + 1) []) y
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, ite_eq_right hn, shift_coeff_succ,
            zero_add, List.getD_cons_succ, ih]

private theorem timesLinear_cons_read {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (x a : ZP) (as : List ZP) :
    clockHorner y (timesLinear x (a :: as)) =
      -(C K (eval x y) * C K (eval a y)) +
        X K * (C K (eval a y) + clockHorner y (timesLinear x as)) := by
  have hneg (v : ZP) :
      C K (eval (scale (-1) (zMul x v)) y) = -(C K (eval x y) * C K (eval v y)) := by
    rw [eval_scale, zMul, eval_mulZ root]
    simp
  have hsub (v w : ZP) :
      C K (eval (sub v (zMul x w)) y) = C K (eval v y) - C K (eval x y) * C K (eval w y) := by
    rw [eval_sub, zMul, eval_mulZ root, map_sub, map_mul]
  cases as with
  | nil =>
      have hl : timesLinear x [a] = [scale (-1) (zMul x a), a] := by
        simp only [timesLinear, List.zip_nil_right, List.map_nil, List.cons_append,
          List.nil_append, List.getLastD_cons, List.getLastD_nil]
      rw [hl]
      simp only [timesLinear, clockHorner, hneg, mul_zero, add_zero]
  | cons b bs =>
      let rest : List ZP := (((b :: bs).zip bs).map (fun (v,w) => sub v (zMul x w))) ++
        [(b :: bs).getLastD []]
      have hl : timesLinear x (a :: b :: bs) =
          scale (-1) (zMul x a) :: sub a (zMul x b) :: rest := by
        simp only [timesLinear, rest, List.zip_cons_cons, List.map_cons,
          List.cons_append, List.nil_append, List.getLastD_cons]
      have hr : timesLinear x (b :: bs) = scale (-1) (zMul x b) :: rest := by
        simp only [timesLinear, rest, List.cons_append, List.nil_append]
      rw [hl, hr]
      simp only [clockHorner, hneg, hsub]
      ring

private theorem clockHorner_timesLinear {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (x : ZP) (p : List ZP) :
    clockHorner y (timesLinear x p) = clockHorner y p * (X K - C K (eval x y)) := by
  induction p with
  | nil => simp [timesLinear, clockHorner]
  | cons a as ih =>
      rw [timesLinear_cons_read root, ih]
      change -(C K (eval x y) * C K (eval a y)) +
        X K * (C K (eval a y) + clockHorner y as * (X K - C K (eval x y))) =
        (C K (eval a y) + X K * clockHorner y as) * (X K - C K (eval x y))
      ring

private theorem timesLinear_length (x : ZP) (p : List ZP) (hp : p ≠ []) :
    (timesLinear x p).length = p.length + 1 := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a as =>
      have hmin : min (as.length + 1) as.length = as.length := min_eq_right (Nat.le_succ _)
      simp only [timesLinear, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_zip, hmin]
      omega

private theorem read_clock_fold {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (js : List ℕ) (p : List ZP) (hp : p ≠ []) :
    let q := js.foldl (fun q j => timesLinear (atClock j) q) p
    clockHorner y q =
        clockHorner y p * (js.map (fun j => X K - C K (eval (atClock j) y))).prod ∧
      q.length = p.length + js.length := by
  induction js generalizing p with
  | nil => simp
  | cons j js ih =>
      have hlen := timesLinear_length (atClock j) p hp
      have hne : timesLinear (atClock j) p ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      have h := ih (timesLinear (atClock j) p) hne
      refine ⟨?_, ?_⟩
      · rw [List.foldl_cons, h.1, clockHorner_timesLinear root,
          List.map_cons, List.prod_cons, mul_assoc]
      · rw [List.foldl_cons, h.2, hlen, List.length_cons]
        omega

private theorem nodalNum_erase_fold (i : ℕ) :
    nodalNum i = ((List.range 10).erase i).foldl (fun p j => timesLinear (atClock j) p) [[1]] := by
  have ht : (fun j : ℕ => decide (¬ i = j)) = (fun j : ℕ => j != i) := by
    funext j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [nodalNum, List.foldl_ite_right, (List.nodup_range (n := 10)).erase_eq_filter i, ht]

/-- The ordinary degree-nine nodal polynomial omitting stage `i`, in the
full natural-exponent coefficient algebra. -/
noncomputable def excludedClockProduct {K : Type*} [CommRing K]
    (y : K) (i : Fin 10) : AddMonoidAlgebra K ℕ :=
  (((List.range 10).erase i.val).map
    (fun j => AddMonoidAlgebra.single 1 (1 : K) - AddMonoidAlgebra.single 0 (eval (atClock j) y))).prod

theorem eval_momentNum_nodalNum {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    eval (momentNum (nodalNum i.val)) y = finiteMonomialRead (eval zd y) (excludedClockProduct y i) := by
  have hf := read_clock_fold root ((List.range 10).erase i.val) [[1]] (by simp)
  have hH : clockHorner y [[1]] = 1 := by
    simp [clockHorner, eval, ← AddMonoidAlgebra.one_def]
  have model : clockHorner y (nodalNum i.val) = excludedClockProduct y i := by
    rw [nodalNum_erase_fold, hf.1, hH, one_mul, excludedClockProduct]
    rfl
  have len : (nodalNum i.val).length = 10 := by
    rw [nodalNum_erase_fold, hf.2, List.length_cons, List.length_nil,
      List.length_erase_of_mem (List.mem_range.mpr i.isLt), List.length_range]
  rw [← model]
  exact eval_momentNum_read root _ len _ (fun j => clockHorner_coeff y _ j.val)

#print axioms eval_momentNum_nodalNum

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

/-! Reflect the punctured degree-nine clock product before reading it.
No quotient or concrete coefficient arithmetic is used here. -/
namespace RKResearch.Certified.CenteredMoments

open scoped BigOperators

private def puncturePairIndices (i : Fin 5) (omitTail : Bool) : List ℕ :=
  let pair := fun j : Fin 4 => [(i.succAbove j).val, 9 - (i.succAbove j).val]
  (if omitTail then i.val else 9 - i.val) :: (pair 0 ++ pair 1 ++ pair 2 ++ pair 3)

/-- This check concerns only the ten labels; it never reads a clock value. -/
private theorem puncturePairIndices_perm : ∀ (i : Fin 5) (omitTail : Bool),
    ((List.range 10).erase (if omitTail then 9 - i.val else i.val)).Perm
      (puncturePairIndices i omitTail) := by decide +kernel

private theorem rangeTen_punctured_pairs {M : Type*} [CommMonoid M]
    (f : ℕ → M) (i : Fin 5) (omitTail : Bool) :
    (((List.range 10).erase (if omitTail then 9 - i.val else i.val)).map f).prod =
      (if omitTail then f i.val else f (9 - i.val)) *
        ∏ j : Fin 4, f (i.succAbove j).val * f (9 - (i.succAbove j).val) := by
  calc
    _ = ((puncturePairIndices i omitTail).map f).prod :=
      ((puncturePairIndices_perm i omitTail).map f).prod_eq
    _ = _ := by
      rw [Fin.prod_univ_four]
      simp only [puncturePairIndices, List.map_cons, List.map_append, List.map_nil,
        List.prod_cons, List.prod_append, List.prod_nil, mul_one, mul_assoc]
      rw [apply_ite f]

private noncomputable abbrev clockConst (K : Type*) [CommRing K] :
    K →+* AddMonoidAlgebra K ℕ := AddMonoidAlgebra.singleZeroRingHom

private theorem clock_smul {K : Type*} [CommRing K] (a : K) (q : AddMonoidAlgebra K ℕ) :
    a • q = clockConst K a * q := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro j
  change (a • q).coeff j = (AddMonoidAlgebra.single 0 a * q).coeff j
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single_zero_mul, smul_eq_mul]

/-- Coefficients in ascending order of the monic quartic with the four roots
`r`. The paired form avoids an expanded coefficient table. -/
@[expose] def centeredQuarticCoeff {K : Type*} [CommRing K] (r : Fin 4 → K) (k : Fin 5) : K :=
  let sa := r 0 + r 1
  let sb := r 2 + r 3
  let pa := r 0 * r 1
  let pb := r 2 * r 3
  if k = 0 then pa * pb else
    if k = 1 then -(sa * pb + sb * pa) else
      if k = 2 then pa + sa * sb + pb else
        if k = 3 then -(sa + sb) else 1

private theorem centeredQuartic_eval {K : Type*} [CommRing K]
    (u : AddMonoidAlgebra K ℕ) (r : Fin 4 → K) :
    (∏ j : Fin 4, (u^2 - clockConst K (r j))) =
      ∑ k : Fin 5, centeredQuarticCoeff r k • u^(2 * k.val) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_five]
  change _ =
    (r 0 * r 1 * (r 2 * r 3)) • u^0 +
    (-((r 0 + r 1) * (r 2 * r 3) + (r 2 + r 3) * (r 0 * r 1))) • u^2 +
    (r 0 * r 1 + (r 0 + r 1) * (r 2 + r 3) + r 2 * r 3) • u^4 +
    (-((r 0 + r 1) + (r 2 + r 3))) • u^6 + (1 : K) • u^8
  simp only [clock_smul, map_mul, map_add, map_neg, map_one]
  ring

private theorem read_smul {K : Type*} [CommRing K] (z a : K) (q : AddMonoidAlgebra K ℕ) :
    finiteMonomialRead z (a • q) = a * finiteMonomialRead z q := by
  rw [finiteMonomialRead, finiteMonomialRead, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- One cleared identity for either omission in any reflected pair. The
omission keeps the opposite node, so the affine factor has the sign of the
omitted node's centered clock. No inversion of two is assumed. -/
theorem finiteMonomialRead_mirrored_puncture {K : Type*} [CommRing K]
    (E : ℕ → K) (z : K) (mirror : ∀ j : Fin 5, E (9 - j.val) = z - E j.val)
    (i : Fin 5) (omitTail : Bool) :
    let t : Fin 5 → K := fun j => 2 * E j.val - z
    let s := if omitTail then -(t i) else t i
    let r : Fin 4 → K := fun j => (t (i.succAbove j))^2
    (2 : K)^9 * finiteMonomialRead z
        ((((List.range 10).erase (if omitTail then 9 - i.val else i.val)).map
          (fun j => AddMonoidAlgebra.single 1 (1 : K) - AddMonoidAlgebra.single 0 (E j))).prod) =
      8 * s * (∑ k : Fin 5, ((315 / (2 * k.val + 1) : ℕ) : K) *
        centeredQuarticCoeff r k * z^(2 * k.val)) := by
  dsimp only
  let x := AddMonoidAlgebra.single (1 : ℕ) (1 : K)
  let u := (2 : K) • x - clockConst K z
  let t : Fin 5 → K := fun j => 2 * E j.val - z
  let s := if omitTail then -(t i) else t i
  let r : Fin 4 → K := fun j => (t (i.succAbove j))^2
  let g := fun j : ℕ => x - clockConst K (E j)
  let Q := (((List.range 10).erase (if omitTail then 9 - i.val else i.val)).map g).prod
  have c2 : clockConst K (2 : K) = (2 : AddMonoidAlgebra K ℕ) :=
    map_ofNat (clockConst K) 2
  have side (j : Fin 5) :
      2 * g j.val = u - clockConst K (t j) ∧
      2 * g (9 - j.val) = u + clockConst K (t j) := by
    constructor
    · simp only [g, u, t, clock_smul, map_sub, map_mul, c2]
      ring
    · simp only [g, u, t, mirror j, clock_smul, map_sub, map_mul, c2]
      ring
  have pair (j : Fin 4) :
      4 * (g (i.succAbove j).val * g (9 - (i.succAbove j).val)) =
        u^2 - clockConst K (r j) := by
    calc
      _ = (2 * g (i.succAbove j).val) * (2 * g (9 - (i.succAbove j).val)) := by ring
      _ = _ := by
        change _ = u^2 - clockConst K ((t (i.succAbove j))^2)
        rw [(side (i.succAbove j)).1, (side (i.succAbove j)).2, map_pow]
        ring
  have lone :
      2 * (if omitTail then g i.val else g (9 - i.val)) = u + clockConst K s := by
    cases omitTail
    · exact (side i).2
    · change 2 * g i.val = u + clockConst K (-(t i))
      rw [map_neg, ← sub_eq_add_neg]
      exact (side i).1
  have pairs :
      (4 : AddMonoidAlgebra K ℕ)^4 *
        (∏ j : Fin 4, g (i.succAbove j).val * g (9 - (i.succAbove j).val)) =
      ∏ j : Fin 4, (u^2 - clockConst K (r j)) := by
    calc
      _ = ∏ j : Fin 4, 4 * (g (i.succAbove j).val * g (9 - (i.succAbove j).val)) := by
        symm
        rw [Finset.prod_mul_distrib, Fin.prod_const]
      _ = _ := Finset.prod_congr rfl (fun j _ => pair j)
  have scaled :
      (2 : AddMonoidAlgebra K ℕ)^9 * Q =
        (u + clockConst K s) * (∏ j : Fin 4, (u^2 - clockConst K (r j))) := by
    calc
      _ = (2 * (if omitTail then g i.val else g (9 - i.val))) *
          ((4 : AddMonoidAlgebra K ℕ)^4 *
            ∏ j : Fin 4, g (i.succAbove j).val * g (9 - (i.succAbove j).val)) := by
        rw [show Q = _ from rangeTen_punctured_pairs g i omitTail]
        ring
      _ = _ := by rw [lone, pairs]
  calc
    _ = finiteMonomialRead z (((2 : K)^9) • Q) := (read_smul z _ Q).symm
    _ = finiteMonomialRead z ((u + clockConst K s) *
        (∑ k : Fin 5, centeredQuarticCoeff r k • u^(2 * k.val))) := by
      rw [clock_smul, map_pow, c2, scaled, centeredQuartic_eval]
    _ = _ := finiteMonomialRead_affine_even z s (centeredQuarticCoeff r)

end RKResearch.Certified.CenteredMoments

namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open RKResearch.Certified.CenteredMoments
open scoped BigOperators

/-- This pairing is literal in the stored clock array, before root reduction. -/
theorem atClock_reflected (j : ℕ) (hj : j < 5) :
    atClock (9 - j) = sub zd (atClock j) := by
  obtain rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals rfl

theorem eval_atClock_reflected {K : Type*} [CommRing K] (y : K) (j : Fin 5) :
    eval (atClock (9 - j.val)) y = eval zd y - eval (atClock j.val) y := by
  rw [atClock_reflected j.val j.isLt, eval_sub]

/-- Read a true omitted stage, head or tail, using the same four squared roots.
The selector root pays only for the preceding integer reduction. -/
theorem eval_momentNum_reflected {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (i : Fin 5) (omitTail : Bool) :
    let z := eval zd y
    let t : Fin 5 → K := fun j => 2 * eval (atClock j.val) y - z
    let s := if omitTail then -(t i) else t i
    let r : Fin 4 → K := fun j => (t (i.succAbove j))^2
    (2 : K)^9 * eval (momentNum (nodalNum (if omitTail then 9 - i.val else i.val))) y =
      8 * s * (∑ k : Fin 5, ((315 / (2 * k.val + 1) : ℕ) : K) *
        centeredQuarticCoeff r k * z^(2 * k.val)) := by
  dsimp only
  let j : Fin 10 := ⟨if omitTail then 9 - i.val else i.val, by
    cases omitTail
    · exact i.isLt.trans (by decide)
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩
  change (2 : K)^9 * eval (momentNum (nodalNum j.val)) y = _
  rw [eval_momentNum_nodalNum root j, excludedClockProduct]
  exact finiteMonomialRead_mirrored_puncture (fun k => eval (atClock k) y)
    (eval zd y) (eval_atClock_reflected y) i omitTail

#print axioms finiteMonomialRead_mirrored_puncture
#print axioms eval_momentNum_reflected

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard
