module
public import ERKNativeFinitePolynomialMultiplier

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Two anchored quintics coinciding on five distinct
nonzero actual clock values are the same polynomial. -/
theorem anchored_quintics_equal_of_five_model_reads
    (M : Finset K) (five : M.card=5) (x0 : ∀ x ∈ M,x≠0)
    {f g : K[X]} (fd : f.natDegree ≤ 5) (gd : g.natDegree ≤ 5)
    (f0 : f.eval 0=0) (g0 : g.eval 0=0)
    (same : ∀ x ∈ M,f.eval x=g.eval x) : f=g := by
  have no : (0:K) ∉ M := fun hx=>x0 0 hx rfl
  have hex : (insert (0:K) M).card=6 := by
    rw [Finset.card_insert_of_notMem no,five]
  apply equal_poly_of_natDegree_lt_finite_grid (insert 0 M)
    (fd.trans_lt (by rw [hex]; decide)) (gd.trans_lt (by rw [hex]; decide))
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|xm
  · rw [f0,g0]
  · exact same x xm

#print axioms anchored_quintics_equal_of_five_model_reads
end
end RKResearch.Certified.Graded.ERK12
end
