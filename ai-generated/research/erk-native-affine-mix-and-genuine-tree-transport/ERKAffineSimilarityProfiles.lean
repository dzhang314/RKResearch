module

public import RKAffineCoordinateMix

@[expose] public section

/-! # Exact genuine-tree transport and the next root-split defect -/
namespace RKResearch.Certified.Graded
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]
variable {A B : Matrix ι ι K} {a d : ι} {μ : K}

/-- An affine change that intertwines the actual stage matrix preserves
every true rooted numerical profile through twice the matched tree size.
At each root product at least one factor is still anchor-equal. -/
theorem affine_similarity_tree_transport
    (intertwines : ∀ v : ι→K,
      mat B (affineCoordinateMix a d μ v)=affineCoordinateMix a d μ (mat A v))
    (q : ℕ) (matched : ∀ t : FiniteRootedTree,
      (t.order : ℕ)≤q → Φ t A a=Φ t A d)
    (t : FiniteRootedTree) (ht : (t.order : ℕ)≤2*q) :
    Φ t B=affineCoordinateMix a d μ (Φ t A) := by
  induction t with
  | leaf =>
    change (1 : ι → K)=affineCoordinateMix a d μ (1 : ι → K)
    exact (affineCoordinateMix_one a d μ).symm
  | butcherProduct left right hl hr =>
    have m : (left.order : ℕ)+(right.order : ℕ)≤2*q := by
      simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
    have L := hl (by omega)
    have R := hr (by omega)
    change Φ left B * mat B (Φ right B)=affineCoordinateMix a d μ (Φ left A*mat A (Φ right A))
    rw [L,R,intertwines]
    apply affineCoordinateMix_mul_of_match
    by_cases small : (left.order : ℕ)≤q
    · exact Or.inl (matched left small)
    · have budget : ((.leaf ◂ right : FiniteRootedTree).order : ℕ)≤q := by
        simp only [FiniteRootedTree.order,PNat.add_coe,PNat.one_coe]
        omega
      have eq := matched (.leaf ◂ right) budget
      exact Or.inr (by simpa only [Φ,one_mul,mat_apply] using eq)

/-- At the single next tree size the children already transform
exactly. Therefore any residual is the literal one-coordinate
product defect of the original two root-split factors. -/
theorem affine_similarity_next_tree_defect
    (intertwines : ∀ v : ι→K,
      mat B (affineCoordinateMix a d μ v)=affineCoordinateMix a d μ (mat A v))
    (q : ℕ) (matched : ∀ t : FiniteRootedTree,
      (t.order : ℕ)≤q → Φ t A a=Φ t A d)
    (left right : FiniteRootedTree)
    (ht : ((left ◂ right).order : ℕ)≤2*q+1) :
    Φ (left ◂ right) B-affineCoordinateMix a d μ (Φ (left ◂ right) A)=
      (μ*(μ-1)*(Φ left A d-Φ left A a)*
        (mat A (Φ right A) d-mat A (Φ right A) a)) • coordinate (K:=K) d := by
  have m : (left.order : ℕ)+(right.order : ℕ)≤2*q+1 := by
    simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
  have bL := left.order.pos
  have bR := right.order.pos
  have L := affine_similarity_tree_transport intertwines q matched left (by omega)
  have R := affine_similarity_tree_transport intertwines q matched right (by omega)
  change Φ left B * mat B (Φ right B)-affineCoordinateMix a d μ (Φ left A*mat A (Φ right A))=_
  rw [L,R,intertwines]
  exact affineCoordinateMix_mul_defect a d μ _ _

#print axioms affine_similarity_tree_transport
#print axioms affine_similarity_next_tree_defect

end
end RKResearch.Certified.Graded
