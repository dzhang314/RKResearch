module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
open scoped BigOperators Classical

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Distinct numerical labels are charged separately: observed
model constants, roots of one nonzero head, and the actual numeric
origin. The head root count allows all roots, including overlaps. -/
theorem finite_observation_root_capacity (clock : ι → K) (inj : Function.Injective clock)
    (d : ι → ℕ) (observed : Finset K) (P : K[X]) (nz : P≠0) {r : ℕ}
    (degree : P.natDegree≤r)
    (cap : ∀ i : ι,d i ≤ (if clock i∈observed then 1 else 0)+
      (if P.eval (clock i)=0 then 1 else 0)+(if clock i=0 then 1 else 0)) :
    (∑ i : ι,d i)≤observed.card+r+1 := by
  classical
  let O : Finset ι := Finset.univ.filter (fun i=>clock i∈observed)
  let Q : Finset ι := Finset.univ.filter (fun i=>P.eval (clock i)=0)
  let N : Finset ι := Finset.univ.filter (fun i=>clock i=0)
  have o : O.card≤observed.card := by
    have inc : O.image clock⊆observed := by
      intro a h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    simpa only [Finset.card_image_of_injective O inj] using Finset.card_le_card inc
  have q : Q.card≤r := by
    have inc : Q.image clock⊆P.roots.toFinset := by
      intro a h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (Finset.mem_filter.mp hi).2)
    have n := Finset.card_le_card inc
    rw [Finset.card_image_of_injective Q inj] at n
    exact n.trans (((Multiset.toFinset_card_le P.roots).trans (card_roots' P)).trans degree)
  have orig : N.card≤1 := Finset.card_le_one.mpr (fun i hi j hj=>
    inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have oSum : (∑ i : ι,if clock i∈observed then (1:ℕ) else 0)=O.card := by
    rw [←Finset.sum_filter]
    simp [O]
  have qSum : (∑ i : ι,if P.eval (clock i)=0 then (1:ℕ) else 0)=Q.card := by
    rw [←Finset.sum_filter]
    simp [Q]
  have nSum : (∑ i : ι,if clock i=0 then (1:ℕ) else 0)=N.card := by
    rw [←Finset.sum_filter]
    simp [N]
  calc
    _ ≤ ∑ i : ι,((if clock i∈observed then 1 else 0)+
      (if P.eval (clock i)=0 then 1 else 0)+(if clock i=0 then 1 else 0)) :=
        Finset.sum_le_sum (fun i _=>cap i)
    _ = O.card+Q.card+N.card := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,oSum,qSum,nSum]
    _ ≤ _ := by omega

#print axioms finite_observation_root_capacity

end RKResearch.Certified.Graded
end
