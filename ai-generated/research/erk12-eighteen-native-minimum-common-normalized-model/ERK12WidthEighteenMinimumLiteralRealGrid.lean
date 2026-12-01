module
public import ERK12WidthEighteenLobattoRealRootBoxes

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial LobattoIntervals CardinalPair
open scoped Classical
noncomputable section

/-- The actual fixed model can use the five independently checked
real boxes; no order on physical tableau stages is inferred. -/
theorem minimum_real_lobatto_model_finset :
    ∃ M : Finset ℝ,M.card=5 ∧ (∀ a : ℝ,a∈M ↔ originalLobattoClockD a=0) ∧
      ∀ a∈M,0<a ∧ a<1 := by
  obtain ⟨z,mono,boxes,roots⟩ := real_lobatto_five_exact_boxes
  refine ⟨Finset.univ.image z,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
  · intro a
    rw [roots]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
  · intro a member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    exact lobatto_interior_bounds i (boxes i).1 (boxes i).2

#print axioms minimum_real_lobatto_model_finset

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
