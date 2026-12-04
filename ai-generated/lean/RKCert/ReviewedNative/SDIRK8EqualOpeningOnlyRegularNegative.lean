module

public import RKCert.ReviewedNative.SDIRK8RegularOtherScaleExclusion
public import RKCert.ReviewedNative.SDIRK8PositiveEqualOpeningExclusion
public import RKCert.ReviewedNative.SDIRK8RepeatedCarrierWholeComplete

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords RegularClock.FrontClock.Split337
open Accelerator

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The only surviving equal-opening chart is the regular negative one.
No fitted data or signed scale needs to be supplied. -/
theorem actual_equal_opening_only_regular_negative (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g) :
    carrier g (F.t/g)≠0 ∧ ∃ f : Fit F, f.lam=-1 := by
  have off : carrier g (F.t/g)≠0 :=
    fun h => actual_repeated_carrier_excluded F o lo ng hd dirty shared h
  obtain ⟨f⟩ := has_fit F o lo ng hd dirty
  have neg : f.lam=-1 := by
    by_contra other
    by_cases pos : f.lam=1
    · exact actual_positive_equal_opening_excluded F o lo ng hd dirty shared f pos
    · exact actual_regular_other_scale_excluded F o lo ng hd dirty shared off f pos other
  exact ⟨off,f,neg⟩

/-- The remaining original chart must meet these three literal scalar
equations. This is not yet a proof of their incompatibility. -/
theorem actual_equal_opening_remaining_profile (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g) :
    carrier g (F.t/g)≠0 ∧ tensorRead g (F.t/g) evenData=0 ∧
      regularValue g (F.t/g)=0 ∧ negativeTrace g (F.t/g)=0 := by
  obtain ⟨off,f,negative⟩ := actual_equal_opening_only_regular_negative F o lo ng hd dirty shared
  exact ⟨off,actual_regular_negative_profile F o lo ng hd dirty shared off f negative⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
