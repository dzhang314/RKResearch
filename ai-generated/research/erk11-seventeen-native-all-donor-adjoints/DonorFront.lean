module

public import SigmaFinish
public import ThetaBeta
public import DonorPrefixClosure
public import DonorAdvance
public import DonorFrontVector

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar FinalQuadratic HeadBasis Donor Cards Polynomial Finset
open ERKEndpoint ERKEndpoint.Reviewed
open RKResearch
open scoped Matrix
set_option maxRecDepth 12500
set_option maxHeartbeats 50000

theorem frontPaidRow (i : Nat) (hi:i<5) (t : Tree) (ht:t.order≤5) :
    remainder i ⬝ᵥ allProfile t=0 := by
  let n : ℝ := (t.order:ℝ)
  have hn : n≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.order_pos)
  have g : remainder i=(leftAdj i ᵥ* A)-rightAdj i := by funext j; rfl
  rw [g,adjoint_dot_sub]
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hn
  change (t.order:ℝ)*((leftAdj i ᵥ* A)⬝ᵥallProfile t)=
    (t.order:ℝ)*(rightAdj i⬝ᵥallProfile t)
  rw [←weightedTreeAdvance]
  let z : Tree := .graft .leaf t
  have zsize : z.order=1+t.order := rfl
  have hz : z.order≤6 := by omega
  by_cases h3 : i<3
  · rw [leftStrictRows i h3,rightStrictRows i h3,adjoint_dot_sub,adjoint_dot_scale,theta_rooted6 t (by omega),
      mul_zero,sub_zero]
    change Donor.q i ⬝ᵥ allProfile z=(t.order:ℝ)*(Donor.q (i+1) ⬝ᵥ allProfile t)
    rw [nativeQbase i (by omega) z hz,nativeQbase (i+1) (by omega) t (by omega),zsize]
    exact (modelUnary (i+1) t.order t.order_pos).symm
  · have e : i=3∨i=4 := by omega
    rcases e with rfl|rfl
    · rw [leftThetaRow,rightThetaRow,adjoint_dot_add,adjoint_dot_scale,adjoint_dot_scale,
        lambda_rooted6 t (by omega),sigma_rooted6 t (by omega),mul_zero,mul_zero,add_zero,mul_zero]
      exact theta_rooted6 z hz
    · rw [leftQFourth,rightQFourth,adjoint_dot_add,adjoint_dot_add,adjoint_dot_sub,adjoint_dot_scale,adjoint_dot_scale,adjoint_dot_scale,
        theta_rooted6 t (by omega),lambda_rooted6 t (by omega),sigma_rooted6 t (by omega),
        mul_zero,mul_zero,mul_zero,sub_zero,add_zero,add_zero]
      change Donor.q 3 ⬝ᵥ allProfile z=(t.order:ℝ)*(Donor.q 4 ⬝ᵥ allProfile t)
      rw [nativeQbase 3 (by decide) z hz,nativeQbase 4 (by decide) t (by omega),zsize]
      exact (modelUnary 4 t.order t.order_pos).symm

/-- Every literal native donor identity including its actual first eight
coordinates; no hypothesis about any rooted condition is left. -/
theorem literalAllAdjoints (i : Nat) (hi:i<5) :
    leftAdj i ᵥ* A=rightAdj i := by
  apply adjoint_from_rooted_prefix i hi
  intro t ht
  let s := fromRK t
  have hs : toRK s=t := to_from t
  have hsize : s.order=(t.order:ℕ) := by rw [←ord,hs]
  have h := frontPaidRow i hi s (by omega)
  rw [allProfile,hs] at h
  exact h

#print axioms literalAllAdjoints
end ERKPhysical.BetaTables

