
module

public import BetaCloneFrame
public import DonorFront

@[expose] public section

namespace ERKPhysical.BetaTables
open NativeScalar ClockMesh HeadBasis Cards Donor Polynomial Finset
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 140000

theorem signedPairDifference (m : Nat) (hm:1≤m) (hm5:m≤5) :
    qβ 0 m 12-qβ 0 m 13= -(leakAddrβ m)/v 6 := by
  have hu := qβ_coord_named 0 m hm (by simpa using hm5) 12 (by decide)
  have hv := qβ_coord_named 0 m hm (by simpa using hm5) 13 (by decide)
  rw [hu,hv]
  change ((1/2)*poolAddrβ 0 m 7+(-1)*(leakAddrβ m/(2*v 6)))-
    ((1/2)*poolAddrβ 0 m 7+1*(leakAddrβ m/(2*v 6)))= -(leakAddrβ m)/v 6
  field_simp [gap_nonzero]; ring

theorem pairTapOnly (m : Nat) (hm:1≤m) (hm3:m≤3) :
    (qβ 0 m ᵥ* A) 12=A 13 12*qβ 0 m 13 := by
  rw [Matrix.vecMul_apply]
  change (∑ j:Fin 17,qβ 0 m j*A j 12)=_
  rw [Finset.sum_eq_single 13]
  · ring
  · intro j _ h
    by_cases small : j.val≤12
    · have hz : A j 12=0 := strict (by exact small)
      rw [hz,mul_zero]
    · have late : 14 ≤ j.val := by
        have hn : j.val≠13 := fun e=>h (Fin.ext e)
        omega
      rw [qβ_late 0 m j (by simpa using late),zero_mul]
  · simp

/-- The literal U column of the three actual donor adjoints, with
the original V coordinate retained separately at the repeated clock. -/
theorem repeatedPairAdjoint (m : Nat) (hm:1≤m) (hm3:m≤3) :
    A 13 12*qβ 0 m 13= -(leakAddrβ (m+1))/v 6 := by
  let z := m-1
  have z3 : z<3 := by unfold z; omega
  have E := congrFun (literalAllAdjoints z (by omega)) (12:Fin 17)
  rw [leftStrictRows z z3,rightStrictRows z z3] at E
  have h0 : qβ 0 m=q z := qβ_old m
  have h1 : qβ 0 (m+1)=q (z+1) := by
    rw [qβ_old,show m+1-1=z+1 by unfold z; omega]
  rw [←h0,←h1,pairTapOnly m hm hm3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,theta_U,mul_one] at E
  rw [E,signedPairDifference (m+1) (by omega) (by omega)]

#print axioms repeatedPairAdjoint
end ERKPhysical.BetaTables

