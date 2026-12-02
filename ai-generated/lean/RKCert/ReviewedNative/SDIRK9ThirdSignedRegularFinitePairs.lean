module

public import Init

/-! Finite residue and multidegree checks only. The RK and valued-field proofs are written. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedRegularFinitePairs
theorem phase65537_0 : (47884*58654 % 65537 : Nat) = 1 := by decide
theorem phase65537_1 : (12604*6900 % 65537 : Nat) = 1 := by decide
theorem phase65537_2 : (1124*59648 % 65537 : Nat) = 1 := by decide
theorem phase65537_3 : (52933*58637 % 65537 : Nat) = 1 := by decide
theorem phase65537_4 : (9339*36365 % 65537 : Nat) = 1 := by decide
theorem phase786433_0 : (85484*15888 % 786433 : Nat) = 1 := by decide
theorem phase786433_1 : (607265*244404 % 786433 : Nat) = 1 := by decide
theorem phase786433_2 : (489714*93645 % 786433 : Nat) = 1 := by decide
theorem phase786433_3 : (179168*542029 % 786433 : Nat) = 1 := by decide
theorem phase786433_4 : (604561*350983 % 786433 : Nat) = 1 := by decide
theorem cap : (12*210+9*60-780 : Nat) = 2280 := by decide
theorem census : (464+3*24 : Nat) = 536 ∧ 404+60=464 := by decide
end RKCert.Portable.SDIRK9ThirdSignedRegularFinitePairs
end
