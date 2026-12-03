module

public import RKCert.ReviewedNative.SDIRK8ThreeLegalMarks

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open GradedPathHeight ShiftedWords CubicReads Accelerated
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- This predicate only concerns the original five scalar tall moments
of the accelerated prefix. No hypothetical opposite end is selected. -/
def obstruction (g t : K) := Obstructs g (origins g (seed g t []))

theorem forward_loss_conditions (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t : K) {m : Fin 9}
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j))
    (lost : D.Col 4 (high A g t)) : obstruction g t := by
  obtain ⟨q,cover⟩:=choose_block leftSite left_inj m
  apply three_legal (q:=q) (c:=fun j=>nodes A (F.spine.node (leftSite j))) ng
  intro f hf
  rw [←read_scan]
  exact forward_zeros F o t D other lost f (fun j mark=>cover j (by intro e;subst j;rw [hf] at mark;contradiction))

theorem rear_loss_conditions (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t : K) {m : Fin 9}
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j))
    (lost : D.Row 4 (low A b g t)) : obstruction g t := by
  obtain ⟨q,cover⟩:=choose_block rightSite right_inj m
  apply three_legal (q:=q) (c:=fun j=>1-nodes A (F.spine.node (rightSite j))) ng
  intro f hf
  rw [←read_scan]
  exact rear_zeros F o t D other lost f (fun j mark=>cover j (by intro e;subst j;rw [hf] at mark;contradiction))

end RKResearch.Certified.Graded.DepthEight.LostHead
