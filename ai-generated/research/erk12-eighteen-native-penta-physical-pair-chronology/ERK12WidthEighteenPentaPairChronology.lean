module
public import ERK12WidthEighteenPrefixLocalTwoSlots
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive
open scoped Matrix Classical
noncomputable section

/-- A measurement of every selected nonzero-type model uses its
actual earlier and actual later physical row. No new index order. -/
structure SharpPentaPhysicalPairs {K : Type*} [Field K]
    (A : Matrix (Fin 18) (Fin 18) K) (cut : Fin 18) (M : Finset K) where
  opening : K → Fin 18
  completion : K → Fin 18
  earlier : ∀ a∈M, opening a < completion a
  measured : ∀ a∈M, completion a < cut
  openingClock : ∀ a∈M, nodes A (opening a)=a
  completionClock : ∀ a∈M, nodes A (completion a)=a
  only : ∀ a∈M,∀ i : Fin 18,i < cut → nodes A i=a → i=opening a ∨ i=completion a

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {cut : Fin 18} {M : Finset K}

/-- Literal two-row fibre selector, sorted in the original stage
order, with a separate proof of exact fibre coverage. -/
theorem sharp_penta_pairs_of_two_rows
    (two : ∀ a∈M,(sharpOriginalClockSlice A cut a).card=2) :
    Nonempty (SharpPentaPhysicalPairs A cut M) := by
  have pairs (a : ↥M) :
      ∃ i j : Fin 18,
        i < j ∧ i∈sharpOriginalClockSlice A cut (a:K) ∧ j∈sharpOriginalClockSlice A cut (a:K) ∧
        ∀ k∈sharpOriginalClockSlice A cut (a:K),k=i ∨ k=j := by
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (two (a:K) a.property)
    rcases lt_or_gt_of_ne ne with ij|ji
    · refine ⟨i,j,ij,?_,?_,?_⟩
      · rw [eq]; simp
      · rw [eq]; simp
      · intro k hk
        rwa [eq,Finset.mem_insert,Finset.mem_singleton] at hk
    · refine ⟨j,i,ji,?_,?_,?_⟩
      · rw [eq]; simp
      · rw [eq]; simp
      · intro k hk
        rw [eq,Finset.mem_insert,Finset.mem_singleton] at hk
        exact hk.symm
  choose v w hw using pairs
  let op : K → Fin 18 := fun a=>if e:a∈M then v ⟨a,e⟩ else 0
  let cl : K → Fin 18 := fun a=>if e:a∈M then w ⟨a,e⟩ else 0
  have hit (a : K) (h : a∈M) :
      op a < cl a ∧ op a∈sharpOriginalClockSlice A cut a ∧ cl a∈sharpOriginalClockSlice A cut a ∧
        ∀ i∈sharpOriginalClockSlice A cut a,i=op a ∨ i=cl a := by
    simpa only [op,cl,dite_eq_left h] using hw ⟨a,h⟩
  have access {i : Fin 18} {a : K} :
      i∈sharpOriginalClockSlice A cut a ↔ i < cut ∧ nodes A i=a := by
    simp [sharpOriginalClockSlice]
  exact ⟨⟨op,cl,fun a ha=>(hit a ha).1,
    fun a ha=>(access.mp (hit a ha).2.2.1).1,
    fun a ha=>(access.mp (hit a ha).2.1).2,
    fun a ha=>(access.mp (hit a ha).2.2.1).2,
    fun a ha i early atA=>(hit a ha).2.2.2 i (access.mpr ⟨early,atA⟩)⟩⟩

theorem sharp_penta_first_two_pair_completions
    (F : SharpPentaPhysicalPairs A cut M) (many : 2≤M.card) :
    ∃ a∈M,∃ b∈M,a≠b ∧ F.completion a < F.completion b ∧
      (∀ x∈M,F.completion a ≤ F.completion x) ∧
      (∀ x∈M,x≠a → F.completion b ≤ F.completion x) := by
  have nonempty : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,aM,minA⟩ := Finset.exists_min_image M F.completion nonempty
  have left : (M.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem aM]
    omega
  obtain ⟨b,bM,minB⟩ := Finset.exists_min_image (M.erase a) F.completion left
  obtain ⟨ne,bM⟩ := Finset.mem_erase.mp bM
  have separate : F.completion a≠F.completion b := by
    intro eq
    apply ne
    rw [←F.completionClock b bM,←F.completionClock a aM,eq]
  exact ⟨a,aM,b,bM,ne.symm,lt_of_le_of_ne (minA b bM) separate,minA,
    fun x xm xa=>minB x (Finset.mem_erase.mpr ⟨xa,xm⟩)⟩

#print axioms sharp_penta_pairs_of_two_rows
#print axioms sharp_penta_first_two_pair_completions

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
