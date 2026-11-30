module
public import SDIRKSevenAAHensel3Actual
public import SDIRKSevenAAHensel3Compiled

public section
namespace RKResearch.Certified.MixedResidue.AAFour
open Polynomial

theorem aa_sum_three_pow_dvd : ((X:ℤ[X])-3)^10 ∣ aaJointResultant :=
  aa_sum_three_pow_dvd_of_replay hensel3CompiledReceipt

#print axioms aa_sum_three_pow_dvd

end RKResearch.Certified.MixedResidue.AAFour
end
