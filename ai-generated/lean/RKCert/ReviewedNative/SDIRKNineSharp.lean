module

public import RKCert.ReviewedNative.SDIRK9ThirteenRealWitness
public import RKCert.ReviewedNative.NonsingularDIRKQuadraticFloor

public section

/-! The same reviewed rooted-tree predicate is used for the explicit
thirteen-row witness and the unconditional lower bound for competing
real strict SDIRK methods, with no positivity restriction on their weights. -/
namespace RKResearch.Certified

/-- Order ten would require fifteen stages even without a common diagonal,
provided that no individual diagonal entry is zero. -/
theorem nonsingular_thirteen_not_order_ten {K : Type*} [Field K]
    {A : Matrix (Fin 13) (Fin 13) K} {b : Fin 13→K} (ht : A.IsLowerTriangular)
    (hd : ∀ i,A i i≠0) : ¬ HasOrder 10 A b := by
  intro h
  have no : 15≤13 := h.nonsingular_quadratic_stage_floor_field ht hd (by decide)
  exact (by decide : ¬15≤13) no

theorem strictSDIRK_order_nine_exact_real :
    ∃ (A : Matrix (Fin 13) (Fin 13) ℝ) (b : Fin 13→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ 0<γ ∧ HasOrder 9 A b ∧ ¬HasOrder 10 A b := by
  obtain ⟨q,z,u,v,_,_,pos,_,diag,above,order⟩ := SDIRK9Graded.exists_archived_real_order_nine
  have tri : (SDIRK9Graded.archivedA q z u v).IsLowerTriangular := fun i j h=>above i j h
  exact ⟨SDIRK9Graded.archivedA q z u v,SDIRK9Graded.archivedB q z u v,(7*q+2)⁻¹,
    tri,diag,pos,order,nonsingular_thirteen_not_order_ten tri (fun i e=>pos.ne' ((diag i).symm.trans e))⟩

theorem strictSDIRK_order_nine_isLeast_real :
    IsLeast {s : ℕ | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ γ≠0 ∧ HasOrder 9 A b} 13 := by
  obtain ⟨A,b,g,ht,hd,hg,ho,_⟩ := strictSDIRK_order_nine_exact_real
  refine ⟨⟨A,b,g,ht,hd,hg.ne',ho⟩,?_⟩
  rintro s ⟨T,w,γ,hT,hdiag,hn,order⟩
  exact order.nonsingular_quadratic_stage_floor_field hT (fun i e=>hn ((hdiag i).symm.trans e)) (by decide)

end RKResearch.Certified
