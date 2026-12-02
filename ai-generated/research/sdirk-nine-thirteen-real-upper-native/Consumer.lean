module

public import RKCert.ReviewedNative.SDIRK9ThirteenRealWitness

public section
open RKResearch

/-- A user of the real upper bound does not need the independent
stage-count lower bound as a hypothesis or an imported module. -/
example : ∃ (A : Matrix (Fin 13) (Fin 13) ℝ) (b : Fin 13→ℝ) (g : ℝ),
    (∀ (i j : Fin 13),i<j→A i j=0) ∧ (∀ i,A i i=g) ∧ 0<g ∧ HasOrder 9 A b := by
  obtain ⟨q,z,u,v,_,_,pos,_,diag,tri,ho⟩:=Certified.SDIRK9Graded.exists_archived_real_order_nine
  exact ⟨_,_,_,tri,diag,pos,ho⟩

#print axioms RKResearch.Certified.SDIRK9Graded.exists_archived_real_order_nine
