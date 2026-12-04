module

public import RKCert.ReviewedNative.SDIRK8ValuationLegendreSize22

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Packed
open IntegerPolyRootReplay.Kronecker

set_option maxRecDepth 4096 in
theorem integer22 : value (base:ℤ) ((base:ℤ)^59) lhs22=value (base:ℤ) ((base:ℤ)^59) rhs22 := by decide

theorem gate22 : check 59 base lhs22 rhs22=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true strides22,decide_eq_true magnitude22⟩,
    decide_eq_true integer22⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Packed
