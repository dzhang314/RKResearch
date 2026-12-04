module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCurve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A rank-one fourth-cofactor vector gives the original
symmetric curve equation, including the zero-vector case. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open RegularClock RegularClock.KroneckerSource

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The physical rank-one cofactor identity pays the original
clock tensor. No cofactor itself is required to be nonzero. -/
theorem actual_archive_tensor_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (guard : ratioGuard g (F.t/g) (F.u/g)≠0) :
    tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) SymmetricSource.coefficients=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let q:=archivePrimitiveCofactors g u v
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  have fit:=actual_scaled_archive_cofactors F o lo ng hd (ratioGuard g u v)⁻¹
  change q 1=a*q 0 ∧ q 2=d*q 0 ∧ q 3=(a*d)*q 0 at fit
  obtain ⟨h1,h2,h3⟩:=fit
  have n : q 0*q 3-q 1*q 2=0 := by
    rw [h1,h2,h3]
    ring
  have zero : archiveClockCurve g u v=0 := by
    change (q 0*q 3-q 1*q 2)/ratioGuard g u v=0
    rw [n,zero_div]
  rw [archive_clock_curve_tensor g u v ng guard] at zero
  exact (mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
