module

public import RKCert.ReviewedNative.SDIRK8LostPrimitiveL
public import RKCert.ReviewedNative.SDIRK8LostPrimitiveS
public import RKCert.ReviewedNative.SDIRK8LostPrimitiveR
public import RKCert.ReviewedNative.SDIRK8LostScalarImpossible

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open GradedPathHeight ShiftedWords Accelerated
variable {K : Type*} [Field K] [CharZero K]

theorem no_obstruction (g t : K) (ng : g≠0) : ¬obstruction g t := by
  intro h
  obtain ⟨l,s,r⟩:=exact_tests g t ng h
  change W5 g (t/g)=0 at l
  rw [primitiveL] at l
  rw [primitiveS] at s
  rw [primitiveR] at r
  exact scalar_impossible g (t/g) ng ((mul_eq_zero.mp l).resolve_left (by norm_num))
    ((mul_eq_zero.mp s).resolve_left (by norm_num)) ((mul_eq_zero.mp r).resolve_left (by norm_num))

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Over the actual original rows, every trial shift is obstructed
from loss at either boundary of every allowable height cover. -/
theorem every_cover (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0)
    (D : Profile (edgeMatrix A g) b 8) (t : K) :
    (¬D.Col 4 (high A g t)) ∧ (¬D.Row 4 (low A b g t)) := by
  obtain ⟨m,_,_,other⟩:=F.fibres D
  exact ⟨fun h=>no_obstruction g t ng (forward_loss_conditions F o ng t D other h),
    fun h=>no_obstruction g t ng (rear_loss_conditions F o ng t D other h)⟩

theorem original_both_ends (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀j,¬Steps (edgeMatrix A g) b 9 j) :
    ∀ (D : Profile (edgeMatrix A g) b 8) (t : K),
      (¬D.Col 4 (high A g t)) ∧ (¬D.Row 4 (low A b g t)) := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact every_cover F o ng

end RKResearch.Certified.Graded.DepthEight.LostHead
