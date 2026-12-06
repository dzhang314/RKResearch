module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualRatioGuard
public import RKCert.ReviewedNative.SDIRK8OriginalIntegralClockZero
public import RKCert.ReviewedNative.SDIRK8ValuationClockUniversal
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The original clean-opening clock tensor vanishes without
building or dividing the archive's individual cofactor coordinates.
Only the already earned primitive ratio guard is canceled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open RegularClock RegularClock.KroneckerSource DelayedRatio

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The clean physical clock equation does not require either
source-only ordinary defects or a nonclean opposite opening. -/
theorem actual_clean_archive_tensor_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) :
    tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) SymmetricSource.coefficients=0 := by
  have live:=actual_clean_ratio_guard_ne F o lo ng hd clean
  have zero:=original_integral_zero F o lo ng hd
  have fit:=SymmetricSource.full_clock_identity g (F.t/g) (F.u/g)
  rw [integralGuard_field] at fit
  exact (mul_eq_zero.mp (fit.symm.trans zero)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ live))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
