module

public import RKCert.ReviewedNative.Chronological.PrefixProjectionDescent
import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/-! # The quotient line in literal pivot-deletion coordinates -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K I : Type*} [Field K]

/-- Deleting the chosen nonzero error pivot identifies its span
quotient with its actual uninterpreted kept coordinates. -/
theorem deleteAlong_quotient_coordinates (w : I → K) (p : I) (nz : w p≠0) :
    let V := K ∙ w
    ∃ E : ((I → K) ⧸ V) ≃ₗ[K] ({i : I // i≠p} → K),
      ∀ v, E (V.mkQ v)=deleteAlong w p v := by
  intro V
  let π := deleteAlong w p
  let ι := insertWithout (K := K) p
  obtain ⟨split,lost,_⟩ := deleteAlong_split w p nz
  change π.comp ι=LinearMap.id at split
  change π.ker=V at lost
  let F := V.liftQ π lost.ge
  have cmp (v : I → K) : F (V.mkQ v)=π v := rfl
  have inj : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot V π lost.ge lost.le)
  have onto : Function.Surjective F := fun v =>
    ⟨V.mkQ (ι v),(cmp _).trans (LinearMap.congr_fun split v)⟩
  exact ⟨LinearEquiv.ofBijective F ⟨inj,onto⟩,cmp⟩

/-- The kept-coordinate clock is the original diagonal restricted
to kept rows; zero insertion deletes its pivot contribution exactly. -/
theorem deleteAlong_diagonal_insert (w x : I → K) (p : I) :
    ((deleteAlong w p).comp (LinearMap.mulLeft K x)).comp (insertWithout p)=
      LinearMap.mulLeft K (fun j : {i : I // i≠p} => x j.val) := by
  apply LinearMap.ext
  intro v
  funext j
  change deleteAlong w p (x*insertWithout p v) j=x j.val*v j
  rw [deleteAlong_apply,Pi.mul_apply,Pi.mul_apply,insertWithout_kept,
    insertWithout_pivot,mul_zero,zero_mul,sub_zero]

/-- The actual descended full arrows are full and clock-commuting
in the literal pivot-deletion chart, not just in an arbitrary basis
of the quotient. -/
theorem deleteAlong_full_quotient_arrows [Fintype I]
    (w x : I → K) (p : I) (nz : w p≠0) (D : (I → K) →ₗ[K] (I → K)) (r : ℕ) :
    let V := K ∙ w
    ∀ (Dq Xq : ((I → K) ⧸ V) →ₗ[K] ((I → K) ⧸ V)),
    (∀ v, Dq (V.mkQ v)=V.mkQ (D v)) →
    (∀ v, Xq (V.mkQ v)=V.mkQ (x*v)) →
    Dq.ker=LinearMap.range Dq →
    finrank K Dq.ker=r →
    (∀ z, Dq (Xq z)=Xq (Dq z)) →
    let π := deleteAlong w p
    let ι := insertWithout (K := K) p
    let D' := (π.comp D).comp ι
    let X' := LinearMap.mulLeft K (fun j : {i : I // i≠p} => x j.val)
    D'.ker=LinearMap.range D' ∧ finrank K D'.ker=r ∧
      ∀ z, D' (X' z)=X' (D' z) := by
  classical
  intro V Dq Xq dLaw xLaw full dim commute π ι D' X'
  obtain ⟨E,read⟩ := deleteAlong_quotient_coordinates w p nz
  have split : π.comp ι=LinearMap.id := (deleteAlong_split w p nz).1
  have sect (v : {i : I // i≠p} → K) : V.mkQ (ι v)=E.symm v := by
    apply E.injective
    rw [E.apply_symm_apply,read]
    exact LinearMap.congr_fun split v
  have dE (v : {i : I // i≠p} → K) : D' v=E (Dq (E.symm v)) := by
    change π (D (ι v))=_
    rw [← sect,dLaw,read]
  have xE (v : {i : I // i≠p} → K) : X' v=E (Xq (E.symm v)) := by
    rw [← sect,xLaw,read]
    exact (LinearMap.congr_fun (deleteAlong_diagonal_insert w x p) v).symm
  have ker : D'.ker=Dq.ker.map E.toLinearMap := by
    apply le_antisymm
    · intro v hv
      refine ⟨E.symm v,LinearMap.mem_ker.mpr ?_,E.apply_symm_apply v⟩
      apply E.injective
      rw [← dE,map_zero,LinearMap.mem_ker.mp hv]
    · rintro _ ⟨v,hv,rfl⟩
      apply LinearMap.mem_ker.mpr
      change D' (E v)=0
      rw [dE,E.symm_apply_apply,LinearMap.mem_ker.mp hv,map_zero]
  have ran : LinearMap.range D'= (LinearMap.range Dq).map E.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨Dq (E.symm v),LinearMap.mem_range_self _ _,(dE v).symm⟩
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      refine ⟨E v,?_⟩
      change D' (E v)=E (Dq v)
      rw [dE,E.symm_apply_apply]
  refine ⟨by rw [ker,ran,full],by rw [ker,E.finrank_map_eq,dim],fun v => ?_⟩
  rw [dE,xE,E.symm_apply_apply,xE,dE,E.symm_apply_apply,commute]

/-- After scalar extension, deletion literally subtracts the old
pivot row times the corresponding error-coordinate ratio. -/
theorem deleteAlong_map_mul_apply {β F : Type*}
    [Fintype I] [DecidableEq I] [Field F]
    (w : I → K) (p : I) (τ : K →+* F) (U : Matrix I β F)
    (i : {i : I // i≠p}) (j : β) :
    (((deleteAlong w p).toMatrix').map τ*U) i j=
      U i.val j-τ (w i.val/w p)*U p j := by
  classical
  change (∑ k, τ (deleteAlong w p (Pi.single k 1) i)*U k j)=_
  have eq (k : I) : τ (deleteAlong w p (Pi.single k 1) i)=
      τ ((Pi.single k (1:K) : I → K) i.val)-
        τ ((Pi.single k (1:K) : I → K) p)*τ (w i.val/w p) := by
    rw [deleteAlong_apply,map_sub,map_mul]
  have read (t : I) : (∑ k, τ ((Pi.single k (1:K) : I → K) t)*U k j)=U t j := by
    rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same,map_one,one_mul]
    · intro k _ off
      rw [Pi.single_eq_of_ne off.symm,map_zero,zero_mul]
    · simp
  simp only [eq,sub_mul,Finset.sum_sub_distrib]
  have factored : (∑ k, τ ((Pi.single k (1:K) : I → K) p)*τ (w i.val/w p)*U k j)=
      τ (w i.val/w p)*(∑ k, τ ((Pi.single k (1:K) : I → K) p)*U k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [← mul_assoc,mul_comm (τ (w i.val/w p))])
  rw [factored,read,read]

end RKResearch.Certified.Graded.Chronological
