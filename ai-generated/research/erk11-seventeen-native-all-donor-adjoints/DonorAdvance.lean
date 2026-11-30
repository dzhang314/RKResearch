module

public import BetaPhysicalPay

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar FinalQuadratic HeadBasis Donor Cards Polynomial Finset
open ERKEndpoint ERKEndpoint.Reviewed
open RKResearch
open scoped Matrix
set_option maxRecDepth 12500
set_option maxHeartbeats 50000

theorem nativeQbase (i : Nat) (hi:i<5) (t : Tree) (ht:t.order≤6) :
    Donor.q i ⬝ᵥ allProfile t=scalarModel (i+1) t.order := by
  have h : qβ 0 (i+1)=Donor.q i := by rw [qβ_old,show i+1-1=i by omega]
  rw [←h]
  exact qβ_rooted6 0 (i+1) (by omega) (by change i+1≤5;omega) t ht

theorem normalizedUnary (t : Tree) :
    allProfile (.graft .leaf t)=fun i=>incoming A i (toRK t) := by
  funext i
  rw [allProfile,←profile_eq]
  simp [Tree.profile]

theorem treeAdvancePhysical (i : Fin 17) (t : Tree) :
    incoming A i (toRK t)=(t.order:ℝ)*(A *ᵥ allProfile t) i := by
  simp only [incoming,allProfile,ERKEndpoint.Reviewed.norm,Matrix.mulVec_apply_eq_sum,
    FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,ord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weightedTreeAdvance (w : Fin 17→ℝ) (t : Tree) :
    w ⬝ᵥ allProfile (.graft .leaf t)=(t.order:ℝ)*((w ᵥ* A) ⬝ᵥ allProfile t) := by
  rw [normalizedUnary,←Matrix.dotProduct_mulVec]
  simp only [dotProduct,treeAdvancePhysical,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring


#print axioms weightedTreeAdvance
end ERKPhysical.BetaTables
