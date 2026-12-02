module

public import RKResearch.OrderConditions

@[expose] public section

/-! A change of stage labels does not alter any original rooted-tree test. -/
namespace RKResearch.Certified.TreeOrderEquiv
open FiniteRootedTree
open scoped Matrix BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J] [CommSemiring R]

theorem stage (e : I≃J) (A : Matrix J J R) (t : FiniteRootedTree) :
    Φ t A ∘ e=Φ t (A.submatrix e e) := by
  have action (v : J→R) : (A *ᵥ v) ∘ e=A.submatrix e e *ᵥ (v∘e) := by
    funext i
    change (∑ j,A (e i) j*v j)=∑ j,A (e i) (e j)*v (e j)
    exact (Equiv.sum_comp e (fun j=>A (e i) j*v j)).symm
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (Φ t A ∘ e)*((A *ᵥ Φ u A)∘e)=_
    rw [ht,action,hu]
    rfl

theorem order_iff (e : I≃J) (A : Matrix J J R) (b : J→R) (n : Nat) :
    HasOrder n (A.submatrix e e) (b∘e) ↔ HasOrder n A b := by
  have q (t : FiniteRootedTree) : (b∘e) ⬝ᵥ Φ t (A.submatrix e e)=b ⬝ᵥ Φ t A := by
    rw [←stage e A]
    exact Equiv.sum_comp e (fun j=>b j*Φ t A j)
  constructor
  · intro h t ht
    rw [←q]
    exact h t ht
  · intro h t ht
    rw [q]
    exact h t ht

end RKResearch.Certified.TreeOrderEquiv
