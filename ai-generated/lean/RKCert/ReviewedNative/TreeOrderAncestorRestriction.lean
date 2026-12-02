module

public import RKResearch.OrderConditions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Discard stages that cannot affect any selected stage or any individual
output. No order cutoff, nilpotence, graph acyclicity, or nonnegative
coefficient condition is needed for the restriction identity. -/
namespace RKResearch.Certified.TreeOrderAncestorRestriction
open FiniteRootedTree
open scoped Matrix BigOperators

variable {I R : Type*} [Fintype I] [CommSemiring R]

/-- Every coefficient from an omitted column into a retained row vanishes. -/
def Closed (A : Matrix I I R) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∉ J, A i j = 0

/-- Omitted stages need have zero *individual* weight, not just zero mass
pooled at an abscissa. -/
def Covers (b : I → R) (J : Finset I) : Prop := ∀ i ∉ J, b i=0

private theorem sum_supported (J : Finset I) (v : I → R)
    (hv : ∀ i ∉ J, v i=0) : (∑ i : J, v i.val)=∑ i, v i := by
  classical
  rw [Finset.sum_coe_sort J v]
  exact Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => hv i hi)

theorem action (J : Finset I) (A : Matrix I I R) (closed : Closed A J) (v : I → R) :
    (A *ᵥ v) ∘ (Subtype.val : J → I)=A.submatrix (Subtype.val : J→I) (Subtype.val : J→I) *ᵥ (v∘Subtype.val) := by
  funext i
  change (∑ j,A i.val j*v j)=∑ j : J,A i.val j.val*v j.val
  exact (sum_supported J (fun j=>A i.val j*v j)
    (fun j hj=>by rw [closed i.val i.property j hj,zero_mul])).symm

/-- This holds at every retained coordinate for each genuine rooted tree. -/
theorem stage (J : Finset I) (A : Matrix I I R) (closed : Closed A J) (t : FiniteRootedTree) :
    Φ t A ∘ (Subtype.val : J → I)=Φ t (A.submatrix Subtype.val Subtype.val) := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (Φ t A ∘ Subtype.val)*((A *ᵥ Φ u A)∘Subtype.val)=_
    rw [ht,action J A closed,hu]
    rfl

/-- The two complete elementary-weight series (not only a finite set of
order conditions) agree under predecessor closure and individual support. -/
theorem output (J : Finset I) (A : Matrix I I R) (b : I → R) (closed : Closed A J)
    (cover : Covers b J) (t : FiniteRootedTree) :
    (b ∘ (Subtype.val : J → I)) ⬝ᵥ Φ t (A.submatrix Subtype.val Subtype.val)=b ⬝ᵥ Φ t A := by
  rw [← stage J A closed]
  exact sum_supported J (fun i=>b i*Φ t A i) (fun i hi=>by rw [cover i hi,zero_mul])

theorem order_iff (J : Finset I) (A : Matrix I I R) (b : I → R) (closed : Closed A J)
    (cover : Covers b J) (p : ℕ) :
    HasOrder p (A.submatrix (Subtype.val : J → I) Subtype.val) (b∘Subtype.val) ↔ HasOrder p A b := by
  constructor
  · intro h t ht
    rw [← output J A b closed cover t]
    exact h t ht
  · intro h t ht
    rw [output J A b closed cover t]
    exact h t ht

end RKResearch.Certified.TreeOrderAncestorRestriction
