module
public import SDIRKSevenAAStripExact

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour
open Polynomial

/-- Nominal drop from the integral monic cancellation, not a congruence. -/
theorem aaJointStrip_degree : aaJointStrip.natDegree=61 := by
  let m0 : ((X:ℤ[X])^40).Monic := monic_X_pow 40
  let m1 : (((X:ℤ[X])-1)^6).Monic := (monic_X_sub_C (1:ℤ)).pow 6
  let m3 : (((X:ℤ[X])-3)^10).Monic := (monic_X_sub_C (3:ℤ)).pow 10
  let m4 : (((X:ℤ[X])-4)^5).Monic := (monic_X_sub_C (4:ℤ)).pow 5
  rw [aaJointStrip,((m0.mul m1).mul m3).natDegree_mul m4,(m0.mul m1).natDegree_mul m3,m0.natDegree_mul m1]
  have a : ((X:ℤ[X])-1).natDegree=1 := natDegree_X_sub_C (1:ℤ)
  have b : ((X:ℤ[X])-3).natDegree=1 := natDegree_X_sub_C (3:ℤ)
  have c : ((X:ℤ[X])-4).natDegree=1 := natDegree_X_sub_C (4:ℤ)
  simp [natDegree_pow,a,b,c]

theorem aaJointQuotient_degree_le : aaJointQuotient.natDegree≤1757 := by
  rw [aaJointQuotient,natDegree_divByMonic _ aaJointStrip_monic,aaJointStrip_degree]
  have h := aaJointResultant_degree_le
  omega

#print axioms aaJointQuotient_degree_le
end RKResearch.Certified.MixedResidue.AAFour
end
