module

public import DonorResidualPhysical

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar Donor Cards Finset
open scoped Matrix
set_option maxRecDepth 12500
set_option maxHeartbeats 50000

theorem adjoint_dot_add (a b f : Fin 17→ℝ) :
    (a+b) ⬝ᵥ f=(a ⬝ᵥ f)+(b ⬝ᵥ f) := by
  simp only [dotProduct,Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem adjoint_dot_sub (a b f : Fin 17→ℝ) :
    (a-b) ⬝ᵥ f=(a ⬝ᵥ f)-(b ⬝ᵥ f) := by
  simp only [dotProduct,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
theorem adjoint_dot_scale (a f : Fin 17→ℝ) (d : ℝ) :
    (d • a) ⬝ᵥ f=d*(a ⬝ᵥ f) := by
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem leftStrictRows (i : Nat) (hi:i<3) : leftAdj i=Donor.q i := by
  funext j
  simp only [leftAdj,adjRaw,Donor.q,oldRead,ite_eq_left hi]
theorem leftThetaRow : leftAdj 3=theta := by
  funext j
  simp only [leftAdj,adjRaw,oldRead,theta,thRaw,Donor.q,Nat.reduceLT,Nat.reduceEqDiff,ite_true,ite_false]
theorem leftQFourth : leftAdj 4=Donor.q 3 := by
  funext j
  simp only [leftAdj,adjRaw,oldRead,theta,thRaw,Donor.q,Nat.reduceLT,Nat.reduceEqDiff,ite_true,ite_false]

theorem rightStrictRows (i : Nat) (hi:i<3) :
    rightAdj i=Donor.q (i+1)-(Donor.q (i+1) 13) • theta := by
  funext j
  simp only [rightAdj,ite_eq_left hi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
theorem rightThetaRow : rightAdj 3=(cbRaw 0) • lambda+(cbRaw 1) • sigma := by
  funext j
  simp only [rightAdj,Nat.reduceLT,Nat.reduceEqDiff,ite_true,ite_false,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
theorem rightQFourth :
    rightAdj 4=Donor.q 4-(Donor.q 4 13) • theta+(cbRaw 2) • lambda+(cbRaw 3) • sigma := by
  funext j
  simp only [rightAdj,Nat.reduceLT,Nat.reduceEqDiff,ite_true,ite_false,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]


#print axioms rightQFourth
end ERKPhysical.BetaTables
