module

public import RKCert.ReviewedNative.PaidPositiveDefectObstruction
public import RKCert.ReviewedNative.GradedPrefix
public import RKCert.ReviewedNative.FiniteGaussianNodalLift
public import RKCert.ReviewedNative.UnitBetaSquareMass
import RKCert.ReviewedNative.OrderedNodalGain
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A live stage of a nonnegative silent row is an exact donor after
normalizing by its clock. No triangularity or clock distinctness is used. -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι]

variable {K : Type*} [Field K] {d : ℕ}

/-- The order conditions pay all unit-mass polynomials without grouping
equal clocks or imposing weight signs. -/
theorem exactRule_mass_of_order [CharZero K] {B : Matrix ι ι K} {w : ι → K}
    (ho : HasOrder (d+1) B w) :
    ExactRule mass Finset.univ (nodes B) w d := by
  intro P hP
  rw [mass_apply, formalPrimitive_eq_native]
  simpa only [probe, row_apply, dotProduct, evalNodes_apply, pow_zero, one_mul, mul_one] using
    (probe_evalNodes ho P 0 (by omega)).symm

variable [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {i : ι}

/-- The signs required for exactness are those of the probing row,
not the donor weights themselves. The clocks may be repeated. -/
theorem donor_exactRule_of_silent {w : ι → K}
    (silent : zeroSpace A ((d+1)+(d+1)) ≤ (row w).ker)
    (hw : ∀ j, 0 ≤ w j) (live : w i ≠ 0) (nz : nodes A i ≠ 0) :
    ExactRule mass Finset.univ (fun j => nodes A j / nodes A i)
      (fun j => A i j / nodes A i) d := by
  have clean (v : ι → K) (hv : v ∈ zeroSpace A (d+1)) : v i = 0 :=
    (mul_eq_zero.mp (defect_weighted_zero_of_silent silent hw hv i)).resolve_left live
  have order := scaled_row_hasOrder_of_clean (A := A) (i := i) (inv_mul_cancel₀ nz) clean
  have law := exactRule_mass_of_order order
  have scale (v : ι → K) : (nodes A i)⁻¹ • v = fun j => v j / nodes A i := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have clock : nodes ((nodes A i)⁻¹ • A) = fun j => nodes A j / nodes A i :=
    (Matrix.smul_mulVec (nodes A i)⁻¹ A 1).trans (scale (nodes A))
  rw [clock, scale] at law
  exact law

/-- Degree d at depth k costs exactly 2d+3+k in the rooted order test. -/
theorem paid_donor_exactRule [DecidableEq ι] {b : ι → K} {k p : ℕ}
    (ho : HasOrder p A b) (pay : 2*d+3+k ≤ p)
    (hw : ∀ j, 0 ≤ (b ᵥ* A^k) j) (live : (b ᵥ* A^k) i ≠ 0) (nz : nodes A i ≠ 0) :
    ExactRule mass Finset.univ (fun j => nodes A j / nodes A i)
      (fun j => A i j / nodes A i) d :=
  donor_exactRule_of_silent
    (vecMul_pow_zeroSpace (j := (d+1)+(d+1)) (k := k) ho (by omega)) hw live nz

end RKResearch.Certified.Graded
