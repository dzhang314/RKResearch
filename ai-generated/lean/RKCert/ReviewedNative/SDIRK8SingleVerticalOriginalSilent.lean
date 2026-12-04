module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalResultant
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoSilentNodalResultant
public import RKCert.ReviewedNative.SDIRK8SilentOpeningDefects
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFourth

@[expose] public section

/-! At least one of the first three ordinary output weights is nonzero on a
forward singly vertical full path. Consequently the original weighted
stage-order-two defect itself is nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
open GradedPathHeight ShiftedWords CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_vertical_detected (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ ((F.t=g ∨ F.t=2*g) →
      (b (F.spine.node 0)≠0 ∨ b (F.spine.node 1)≠0 ∨ b (F.spine.node 2)≠0) ∧ b*D2 A≠0):=by
  obtain ⟨F,e,cal,_⟩:=original_ordered_middle_clocks o w lo ng hd walk
  obtain ⟨J,_,j1,_,j2,_⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  have sj (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t:=by unfold Frame.t;rw [sj]
  have ju : J.u=F.u:=by unfold Frame.u;rw [sj]
  rw [jt,ju] at j1 j2
  obtain ⟨Q,_,q1,_,q2,_⟩:=actual_single_vertical_fourth o w lo ng hd walk
  have sq (i : Fin 10) : Q.spine.node i=F.spine.node i:=Fin.ext ((Q.index i).trans (F.index i).symm)
  have qt : Q.t=F.t:=by unfold Frame.t;rw [sq]
  have qu : Q.u=F.u:=by unfold Frame.u;rw [sq]
  rw [qt,qu,sq] at q1 q2
  obtain ⟨V,_,v1,v2,_,_⟩:=Frame.physical_fourth_verticals o w lo ng hd walk
  have sv (i : Fin 10) : V.spine.node i=F.spine.node i:=Fin.ext ((V.index i).trans (F.index i).symm)
  have vt : V.t=F.t:=by unfold Frame.t;rw [sv]
  rw [vt,sv] at v1 v2
  refine ⟨F,e,?_⟩
  intro side
  have active : ¬OpeningSilent F:=by
    intro sil
    rcases side with h|h
    · have val:=nodal_support F o lo ng hd e dataOne (2*g) (v1 h) (by intro k j;cases k <;> cases j <;> rfl)
        (fun a=>by simpa only [h,div_mul_cancel₀ _ ng] using tableOneFront g (F.u/g) a) (cal (Or.inl h)) sil
      exact SilentOne.nodal_nonzero _ _ _ (j1 h).1 (j1 h).2 (q1 h) val
    · have val:=nodal_support F o lo ng hd e dataTwo g (v2 h) (by intro k j;cases k <;> cases j <;> rfl)
        (fun a=>by simpa only [h,div_mul_cancel₀ _ ng] using tableTwoFront g (F.u/g) a) (cal (Or.inr h)) sil
      exact SilentTwo.nodal_nonzero _ _ _ (j2 h).1 (j2 h).2 (q2 h) val
  refine ⟨?_,detected F o lo ng hd e side active⟩
  by_cases h0 : b (F.spine.node 0)=0
  · by_cases h1 : b (F.spine.node 1)=0
    · exact Or.inr (Or.inr (fun h2=>active ⟨h0,h1,h2⟩))
    · exact Or.inr (Or.inl h1)
  · exact Or.inl h0

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
