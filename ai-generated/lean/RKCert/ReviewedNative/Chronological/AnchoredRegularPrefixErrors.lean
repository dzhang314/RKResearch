module

public import RKCert.ReviewedNative.Chronological.AnchoredRationalBlockEquation
public import RKCert.ReviewedNative.Chronological.RationalTransferRestriction

public section

/-! # Exact matrix restriction and error reconstruction at physical cuts -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K : Type*} [Field K]

/-- Equal physical visibility dimensions force an injective earlier
restriction on the actual prefix errors. -/
theorem prefix_errors_disjoint_of_equal_finrank {n a b : ℕ}
    (W : Submodule K (Fin n → K)) (ab : a≤b)
    (rank : finrank K (prefixErrors W a)=finrank K (prefixErrors W b)) :
    Disjoint (prefixErrors W b) (physicalPrefixRestriction ab).ker := by
  let r := physicalPrefixRestriction (K := K) (n := n) ab
  have eq : (prefixErrors W b).map r=prefixErrors W a := by
    apply le_antisymm
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  have sum := (r.domRestrict (prefixErrors W b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,eq,rank] at sum
  have dim0 : finrank K (r.domRestrict (prefixErrors W b)).ker=0 :=
    Nat.add_left_cancel (sum.trans (Nat.add_zero (finrank K (prefixErrors W b))).symm)
  apply Submodule.disjoint_def.mpr
  intro w hw hwk
  let z : prefixErrors W b := ⟨w,hw⟩
  have kz : z∈(r.domRestrict (prefixErrors W b)).ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hwk)
  rw [Submodule.finrank_eq_zero.mp dim0] at kz
  exact congrArg Subtype.val ((Submodule.mem_bot _).mp kz)

/-- An actual rational prefix error reconstructs its entire
intervening block from the earlier prefix after constant scalar extension. -/
theorem physicalPrefix_rational_error_matrix_split
    {n a b : ℕ} {κ κ' β : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (a0 : 0<a)
    (LA : ((PhysicalPrefix n a → K) ⧸ prefixErrors W a) ≃ₗ[K] (κ → K))
    (LB : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ' → K))
    (E : (PhysicalPrefix n a → K) →ₗ[K] (PhysicalPrefix n b → K))
    (exactOn : ∀ v∈prefixErrors W b, E (physicalPrefixRestriction ab v)=v)
    (err : Matrix (PhysicalPrefix n b) β (RatFunc K)) :
    let τ := algebraMap K (RatFunc K)
    let QA := (LA.toLinearMap.comp (prefixErrors W a).mkQ).toMatrix'
    let QB := (LB.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
    let h := physicalPrefixInclusion (n := n) ab
    let f := physicalIntervalInclusion (n := n) (c := b) a0
    let F := E.toMatrix'.submatrix f id
    QB.map τ*err=0 →
      QA.map τ*err.submatrix h id=0 ∧ err.submatrix f id=F.map τ*err.submatrix h id := by
  classical
  intro τ QA QB h f F zero
  let R := (physicalPrefixRestriction (K := K) (n := n) ab).toMatrix'
  let Q := ((LA.toLinearMap.comp (prefixQuotientRestriction W ab)).comp LB.symm.toLinearMap).toMatrix'
  have eq : QA*R=Q*QB := (prefixReads_restrict_matrix M tri x W ab LB LA).1
  constructor
  · rw [← physicalPrefixRestriction_map_mul τ ab,← Matrix.mul_assoc,← Matrix.map_mul,eq,
      Matrix.map_mul,Matrix.mul_assoc,zero,Matrix.mul_zero]
  · ext i j
    let v := fun l => err l j
    have hz : rationalRead QB v=0 := by
      funext k
      exact congrArg (fun A : Matrix κ' β (RatFunc K) => A k j) zero
    have lift := physicalPrefix_rational_error_reconstruct W ab LB E exactOn v hz
    rw [physicalPrefixRestriction_rationalRead] at lift
    exact (congrFun lift (f i)).symm

/-- The quotient/pencil restriction and transfer restriction give
the same shift matrix on the literal smaller physical prefix. -/
theorem physicalPrefix_rational_matrix_transfer_restrict
    {n b c : ℕ} {κ κ' β : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] [Fintype β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b≤c)
    (LB : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ' → K))
    (LC : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K)) :
    let τ := algebraMap K (RatFunc K)
    let Q := (LC.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (LC.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (LC.toLinearMap.comp (prefixClock x W c)).toMatrix'
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    let QB := (LB.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
    let DB := (LB.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
    let TB := (LB.toLinearMap.comp (prefixClock x W b)).toMatrix'
    let UB := U.submatrix (physicalPrefixInclusion bc) id
    TB.map τ*UB=(RatFunc.X : RatFunc K) • (DB.map τ*UB) ∧
      QB.map τ*UB.map (parameterShift (1:K))*G=TB.map τ*UB := by
  intro τ Q D T pencil transfer QB DB TB UB
  let R := (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'
  let a := ((LB.toLinearMap.comp (prefixQuotientRestriction W bc)).comp LC.symm.toLinearMap).toMatrix'
  obtain ⟨q,d,t⟩ : QB*R=a*Q ∧ DB*R=a*D ∧ TB*R=a*T :=
    prefixReads_restrict_matrix M tri x W bc LC LB
  have eq := rationalTransfer_restrict Q T D QB TB DB R a q t d (1:K)
    (RatFunc.X : RatFunc K) U G pencil transfer
  change TB.map τ*(R.map τ*U)=(RatFunc.X : RatFunc K) • (DB.map τ*(R.map τ*U)) ∧
    QB.map τ*(R.map τ*U).map (parameterShift (1:K))*G=TB.map τ*(R.map τ*U) at eq
  rw [physicalPrefixRestriction_map_mul τ bc] at eq
  exact eq

end RKResearch.Certified.Graded.Chronological
