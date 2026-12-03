module

public import RKCert.ReviewedNative.SDIRK8AllAttainableMiddleWords
public import RKCert.ReviewedNative.SDIRK8MiddleCubicRealization
public import RKCert.ReviewedNative.SDIRK8MiddleCubicRootSet

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open ShiftedWords GradedPathHeight QuadraticKernel Accelerated
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem Frame.MiddleReads.cubic {F : Frame A b g} {m : Fin 9} (read : F.MiddleReads m) (ng : g≠0) :
    rawCubic g (F.leftShift/g) (F.rightShift/g)=0 := by
  have unmarked:=read.zeros false false false (by simp [Permitted])
  change trace g F.leftShift F.rightShift (strictThree g)=0 at unmarked
  have z:=scalar_model g (F.leftShift/g) (F.rightShift/g)
  rw [mul_div_cancel₀ _ ng,mul_div_cancel₀ _ ng,unmarked,mul_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero 6 ng)

/-- Both orientations have the same explicit cubic. No physical root or
leading coefficient is selected in advance, including on singular fibres. -/
theorem Frame.opposite_ratios (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀i,A i i=g) (m : Fin 9) (mid : 3≤m.val ∧ m.val≤5)
    (attainable : F.incoming≤m.val ∧ m.val+F.outgoing≤8) :
    F.rightShift/g∈candidates g (F.leftShift/g) ∧ F.leftShift/g∈candidates g (F.rightShift/g) := by
  have z:=(F.every_middle o lo nz hd m mid.1 mid.2 attainable.1 attainable.2).cubic nz
  exact ⟨(mem_candidates nz _ _).mpr z,(mem_candidates nz _ _).mpr ((interchange _ _ _).trans z)⟩

theorem opposite_head_fibre_bound (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,(∀x,(candidates g x).card≤3) ∧
      ((6≤F.incoming ∧ F.outgoing=1) ∨ (6≤F.outgoing ∧ F.incoming=1) ∨
        (F.rightShift/g∈candidates g (F.leftShift/g) ∧ F.leftShift/g∈candidates g (F.rightShift/g))) := by
  obtain ⟨F,_,base⟩:=two_ended_middle_or_terminal o w lo g nz hd no
  refine ⟨F,candidates_card g,?_⟩
  rcases base with s|s|⟨m,ml,mh,front,rear,_⟩
  · exact Or.inl s
  · exact Or.inr (Or.inl s)
  · exact Or.inr (Or.inr (F.opposite_ratios o lo nz hd m ⟨ml,mh⟩ ⟨front,rear⟩))

end RKResearch.Certified.Graded.DepthEight
