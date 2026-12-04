module

public import RKCert.ReviewedNative.SDIRK8ValuationClockUniversal
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The symmetric clock polynomial used in the valuation proof vanishes
on the actual original chart, before any passage to a residue field. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open GradedPathHeight ShiftedWords SymmetricSource KroneckerSource

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem original_valuation_clock (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) (F : Frame A b g) :
    tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) coefficients=0 := by
  obtain ⟨z,guard⟩:=original_integral o w lo ng hd walk F
  have eq:=full_clock_identity g (F.t/g) (F.u/g)
  rw [z,integralGuard_field] at eq
  have scale : (10070523904:K)*(ratioGuard g (F.t/g) (F.u/g))^3≠0:=
    mul_ne_zero (by norm_num) (pow_ne_zero _ guard)
  exact (mul_eq_zero.mp eq.symm).resolve_left scale

end RKResearch.Certified.Graded.DepthNine.RegularClock
