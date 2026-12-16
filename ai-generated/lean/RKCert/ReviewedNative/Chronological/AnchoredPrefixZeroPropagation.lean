module

public import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
public import RKCert.ReviewedNative.Chronological.RationalPrefixAxisZero
import Lean.Elab.Tactic.Omega

public section

/-! # A zero moving prefix stays zero until error visibility increases -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K : Type*} [Field K]

/-- A new literal physical row cannot carry a nonzero normalized
moving state when the previous state is zero and no new error is
visible. This is independent of its clock or diagonal value. -/
theorem physicalPrefix_one_step_zero_of_equal_error_rank
    {n a : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (a0 : 0<a) (last : a+1≤n)
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (W : Submodule K (Fin n → K))
    (Cl : ((PhysicalPrefix n (a+1) → K) ⧸ prefixErrors W (a+1)) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n (a+1)) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (unit : IsUnit G)
    (same : finrank K (prefixErrors W a)=finrank K (prefixErrors W (a+1))) :
    let τ := algebraMap K (RatFunc K)
    let Q := (Cl.toLinearMap.comp (prefixErrors W (a+1)).mkQ).toMatrix'
    let D := (Cl.toLinearMap.comp (prefixPrimitive M W (a+1))).toMatrix'
    let T := (Cl.toLinearMap.comp (prefixClock x W (a+1))).toMatrix'
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    U.submatrix (physicalPrefixInclusion (Nat.le_succ a)) id=0 →
    U=0 := by
  classical
  intro τ Q D T pen tr zero
  let I := PhysicalPrefix n (a+1)
  let p : I := ⟨⟨a,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) last⟩,a0,Nat.lt_succ_self _⟩
  let R := physicalPrefixRestriction (K := K) (n := n) (Nat.le_succ a)
  let e : I → K := Pi.single p 1
  have prev (i : I) (off : i≠p) : i.val.val<a := by
    have ne : i.val.val≠a := fun h => off (Subtype.ext (Fin.ext h))
    have lt := i.property.2
    omega
  have head (i : PhysicalPrefix n a) : physicalPrefixInclusion (Nat.le_succ a) i≠p := by
    intro eq
    have z := congrArg (fun j : I => j.val.val) eq
    change i.val.val=a at z
    exact (Nat.ne_of_lt i.property.2) z
  have noerr : Q.mulVecLin e≠0 := by
    intro z
    have eW : e∈prefixErrors W (a+1) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply Cl.injective
      rw [map_zero]
      exact (LinearMap.toMatrix'_mulVec (Cl.toLinearMap.comp (prefixErrors W (a+1)).mkQ) e).symm.trans z
    have ev : e∈R.ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      change (Pi.single p (1:K) : I → K) (physicalPrefixInclusion (Nat.le_succ a) i)=0
      rw [Pi.single_eq_of_ne (head i)]
    have hz := Submodule.disjoint_def.mp
      (prefix_errors_disjoint_of_equal_finrank W (Nat.le_succ a) same) e eW ev
    have bad : (Pi.single p (1:K) : I → K) p=0 := congrFun hz p
    rw [Pi.single_eq_same] at bad
    exact one_ne_zero bad
  have only (i : I) (off : i≠p) (j : β) : U i j=0 :=
    congrArg (fun M : Matrix (PhysicalPrefix n a) β (RatFunc K) =>
      M ⟨i.val,i.property.1,prev i off⟩ j) zero
  exact rationalTransfer_axis_zero_of_detected T D Q U G p unit noerr only pen tr

/-- With the same rational transfer, a zero physical prefix
stays zero through any interval of equal visible error dimensions.
Only the existing one-row detector and exact chart restrictions
are used at each physical step. -/
theorem physicalPrefix_zero_through_equal_error_ranks
    {n a b c : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (ab : a≤b) (bc : b≤c) (a0 : 0<a) (last : b≤n)
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K))
    (Cl : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K)) (unit : IsUnit G)
    (ranks : ∀ t, a≤t → t≤b → finrank K (prefixErrors W t)=finrank K (prefixErrors W a)) :
    let τ := algebraMap K (RatFunc K)
    let Q := (Cl.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (Cl.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (Cl.toLinearMap.comp (prefixClock x W c)).toMatrix'
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    U.submatrix (physicalPrefixInclusion (ab.trans bc)) id=0 →
    U.submatrix (physicalPrefixInclusion bc) id=0 := by
  classical
  intro τ Q D T pen tr zero
  have proceed (t : ℕ) (fromA : a≤t) (tb : t≤b) :
      U.submatrix (physicalPrefixInclusion (tb.trans bc)) id=0 := by
    induction t using Nat.strong_induction_on
    rename_i t sub
    by_cases eq : t=a
    · subst t
      exact zero
    · have t0 : t≠0 := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t0
      have ak : a≤k := by omega
      have kb : k≤b := by omega
      have k0 : 0<k := a0.trans_le ak
      have stepCut : k+1≤c := tb.trans bc
      let V := U.submatrix (physicalPrefixInclusion stepCut) id
      let Ct := (Module.finBasis K ((PhysicalPrefix n (k+1) → K) ⧸ prefixErrors W (k+1))).equivFun
      let Dt := (Ct.toLinearMap.comp (prefixPrimitive M W (k+1))).toMatrix'
      let Tt := (Ct.toLinearMap.comp (prefixClock x W (k+1))).toMatrix'
      have eq := physicalPrefix_rational_matrix_transfer_restrict M tri x W stepCut Ct Cl U G pen tr
      have earlier := sub k (Nat.lt_succ_self k) ak kb
      have before : V.submatrix (physicalPrefixInclusion (Nat.le_succ k)) id=0 := earlier
      have kp : ∀ j, (fun i => V i j)∈rationalPencilKernel Tt Dt 0 :=
        (rationalPencil_columns_iff_matrix Tt Dt 0 V).mpr (by simpa only [map_zero,add_zero] using eq.1)
      exact physicalPrefix_one_step_zero_of_equal_error_rank k0 (tb.trans last) M x W Ct V G unit
        ((ranks k ak kb).trans (ranks (k+1) fromA tb).symm) kp eq.2 before
  exact proceed b ab le_rfl

end RKResearch.Certified.Graded.Chronological
