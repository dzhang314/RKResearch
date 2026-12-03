module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalStrictSlope
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalStrictSlope
public import RKCert.ReviewedNative.SDIRK8SingleVerticalAffineClock
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSpectrum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Identify and recover the actual fourth abscissa in the nonvertical end's orientation.
The two descriptions of that local abscissa use different physical coordinates. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_single_vertical_fourth (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (walk : ∃ j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.t=g → FourthAbscissa dataOne g (F.u/g) (1-nodes A (F.spine.node 6))) ∧
      (F.u=g → FourthAbscissa dataOne g (F.t/g) (nodes A (F.spine.node 3))) ∧
      (F.t=2*g → FourthAbscissa dataTwo g (F.u/g) (1-nodes A (F.spine.node 6))) ∧
      (F.u=2*g → FourthAbscissa dataTwo g (F.t/g) (nodes A (F.spine.node 3))) := by
  obtain ⟨F,e,fp,rp⟩:=original_one_sided_pencils o w lo ng hd walk
  obtain ⟨J,_,q1,q2,q3,q4⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i = F.spine.node i := Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t := by unfold Frame.t; rw [same]
  have ju : J.u=F.u := by unfold Frame.u; rw [same]
  rw [jt,ju] at q1 q2 q3 q4
  have fz (h : F.t=g ∨ F.t=2*g) :
      gateAt .strict true g F.t F.u (1-(1-nodes A (F.spine.node 6)))=0 := by
    rw [sub_sub_cancel]
    exact (fp h).strict
  have det_transpose (m : Two K) : detTwo (fun i j => m j i)=detTwo m := by unfold detTwo; ring
  have rz (h : F.u=g ∨ F.u=2*g) :
      gateAt .strict false g F.t F.u (nodes A (F.spine.node 3))=0 :=
    (det_transpose _).trans (rp h).strict
  refine ⟨F,e,?_,?_,?_,?_⟩
  · intro h
    apply from_original_strict dataOne true g F.t F.u (F.u/g) _
    · intro z
      simpa only [h,div_mul_cancel₀ _ ng] using tableOneFront g (F.u/g) z
    · exact fz (Or.inl h)
    · exact StrictOne.strict_slope_nonzero g _ (q1 h).1 (q1 h).2
  · intro h
    apply from_original_strict dataOne false g F.t F.u (F.t/g) _
    · intro z
      simpa only [h,div_mul_cancel₀ _ ng] using tableOneRear g (F.t/g) z
    · exact rz (Or.inl h)
    · exact StrictOne.strict_slope_nonzero g _ (q2 h).1 (q2 h).2
  · intro h
    apply from_original_strict dataTwo true g F.t F.u (F.u/g) _
    · intro z
      simpa only [h,div_mul_cancel₀ _ ng] using tableTwoFront g (F.u/g) z
    · exact fz (Or.inr h)
    · exact StrictTwo.strict_slope_nonzero g _ (q3 h).1 (q3 h).2
  · intro h
    apply from_original_strict dataTwo false g F.t F.u (F.t/g) _
    · intro z
      simpa only [h,div_mul_cancel₀ _ ng] using tableTwoRear g (F.t/g) z
    · exact rz (Or.inr h)
    · exact StrictTwo.strict_slope_nonzero g _ (q4 h).1 (q4 h).2

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
