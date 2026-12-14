module

public import AuditSDIRK8NodalMoments
import Mathlib.Tactic.FieldSimp

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open IntegerPolyRootReplay.RationalResidue (denominator_ne_zero denominator_dvd
  fractions qEval eval_fractions)
open RKResearch.Certified.CenteredMoments
open scoped BigOperators

/-- Evaluate the actual cleared weight numerator after restoring its scalar
denominator. The four squared roots are shared by both members of a reflected
pair. This is the normalized weight factor before division by the nodal
derivative, not the final Runge--Kutta output weight. -/
theorem eval_weightNum_fraction_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) (omitTail : Bool) :
    let j := if omitTail then 9 - i.val else i.val
    let z := eval zd y
    let t : Fin 5 → K := fun a => 2 * eval (atClock a.val) y - z
    let s := if omitTail then -(t i) else t i
    let r : Fin 4 → K := fun a => (t (i.succAbove a))^2
    let H := ∑ k : Fin 5, ((315 / (2 * k.val + 1) : ℕ) : K) *
      centeredQuarticCoeff r k * z^(2 * k.val)
    qEval (fractions weightDen (weightNum j)) y =
      (s / (2 * (D : K))) * (qEval lambdaSeed y + H / (80640 * (D : K)^8)) := by
  dsimp only
  let j := if omitTail then 9 - i.val else i.val
  let z := eval zd y
  let t : Fin 5 → K := fun a => 2 * eval (atClock a.val) y - z
  let s := if omitTail then -(t i) else t i
  let r : Fin 4 → K := fun a => (t (i.succAbove a))^2
  let H := ∑ k : Fin 5, ((315 / (2 * k.val + 1) : ℕ) : K) *
    centeredQuarticCoeff r k * z^(2 * k.val)
  let M := eval (momentNum (nodalNum j)) y
  let l := qEval lambdaSeed y
  have hd : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
  have hl : (Dlambda : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
  have hdval : eval ld y = (Dlambda : K) * l :=
    eval_clearDen Dlambda lambdaSeed y (denominator_dvd lambdaSeed)
  have hslope : 2 * eval (atClock j) y - eval zd y = s := by
    cases omitTail
    · rfl
    · change 2 * eval (atClock (9 - i.val)) y - eval zd y =
        -(2 * eval (atClock i.val) y - eval zd y)
      rw [eval_atClock_reflected y i]
      ring
  have hm0 : (2 : K)^9 * M = 8 * s * H := eval_momentNum_reflected root i omitTail
  have h8 : (8 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (8 : ℕ) ≠ 0)
  have h64 : (64 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (64 : ℕ) ≠ 0)
  have hm : M = s * H / 64 := (eq_div_iff h64).2 (mul_left_cancel₀ h8 (by
    calc
      (8 : K) * (M * 64) = (2 : K)^9 * M := by ring
      _ = 8 * s * H := hm0
      _ = 8 * (s * H) := mul_assoc _ _ _))
  have hc (n : ℕ) : ((Int.ofNat n : ℤ) : K) = (n : K) := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have hv : eval (weightNum j) y =
      (spotDen : K) * M + (wDen : K) * (s * ((Dlambda : K) * l)) := by
    change eval (weightNum j) y =
      (spotDen : K) * eval (momentNum (nodalNum j)) y +
        (wDen : K) * (s * ((Dlambda : K) * l))
    rw [weightNum, eval_add, eval_scale (Int.ofNat spotDen),
      eval_scale (Int.ofNat wDen), zMul, eval_mulZ root, eval_sub, eval_scale (2 : ℤ),
      hc spotDen, hc wDen, show ((2 : ℤ) : K) = 2 from hc 2, hslope, hdval]
  have hw : (wDen : K) = 2520 * (D : K)^9 := by
    simp only [wDen, diffDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hspot : (spotDen : K) = 2 * (D : K) * (Dlambda : K) := by
    simp only [spotDen, Nat.cast_mul, Nat.cast_ofNat]
  have cancel (d u v a B : K) (d0 : d ≠ 0) (u0 : u ≠ 0) :
      ((2 * d * u) * (a * B / 64) + (2520 * d^9) * (a * (u * v))) /
          ((2520 * d^9) * (2 * d * u)) =
        (a / (2 * d)) * (v + B / (80640 * d^8)) := by
    field_simp [d0, u0]
    ring
  calc
    _ = ((2 * (D : K) * (Dlambda : K)) * (s * H / 64) +
          (2520 * (D : K)^9) * (s * ((Dlambda : K) * l))) /
          ((2520 * (D : K)^9) * (2 * (D : K) * (Dlambda : K))) := by
      change qEval (fractions weightDen (weightNum j)) y = _
      rw [eval_fractions, hv, hm, weightDen, Nat.cast_mul wDen spotDen, hw, hspot]
    _ = _ := cancel (D : K) (Dlambda : K) l s H hd hl

#print axioms eval_weightNum_fraction_reflected

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard
