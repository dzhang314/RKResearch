module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Good
public import RKCert.ReviewedNative.SDIRK8MarkSecE4Good
public import RKCert.ReviewedNative.SDIRK8MarkSecEGuard
public import RKCert.ReviewedNative.SDIRK8MarkSecC3Good
public import RKCert.ReviewedNative.SDIRK8MarkSecC4Good
public import RKCert.ReviewedNative.SDIRK8MarkSecCGuard
public import RKCert.ReviewedNative.SDIRK8MarkSecL3Good
public import RKCert.ReviewedNative.SDIRK8MarkSecL4Good
public import RKCert.ReviewedNative.SDIRK8MarkSecLGuard

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open Polynomial ShiftedWords GradedPathHeight CenteredRead MarkedCell QuadraticKernel
variable {K : Type*} [Field K] [CharZero K]

/-- At least one of the two original fixed sections has a full cubic
and nonzero Bézout target. No assumption on an actual opening ratio. -/
theorem section_three_or_four (j : Placement) (g : K) (ng : g≠0) :
    (projection j g).eval 3≠0 ∨ (projection j g).eval 4≠0 := by
  cases j with
  | early=>exact (liveE g ng).imp (goodE3 g) (goodE4 g)
  | central=>exact (liveC g ng).imp (goodC3 g) (goodC4 g)
  | late=>exact (liveL g ng).imp (goodL3 g) (goodL4 g)

theorem projection_nonzero (j : Placement) (g : K) (ng : g≠0) : projection j g≠0 := by
  intro z
  have w:=section_three_or_four j g ng
  simp only [z,eval_zero,ne_self_iff_false,or_self] at w

noncomputable def firstChoices (j : Placement) (g : K) : Finset K := by
  classical exact (projection j g).roots.toFinset

omit [CharZero K] in
theorem firstChoices_card (j : Placement) (g : K) : (firstChoices j g).card≤54 := by
  classical
  exact (Polynomial.card_le_degree_of_subset_roots (p:=projection j g)
    (Z:=(projection j g).roots.toFinset) (fun _ v=>Multiset.mem_toFinset.mp v)).trans (projection_degree j g)

theorem firstChoices_mem {j : Placement} {g x y : K} (ng : g≠0)
    (h : value dataNNN g x y=0) (k : marked j g x y=0) : x∈firstChoices j g := by
  classical
  rw [firstChoices,Multiset.mem_toFinset,Polynomial.mem_roots (projection_nonzero j g ng),Polynomial.IsRoot]
  exact zero_at_original h k

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- For every attained middle layout of an original tableau the input
ratio lies in the genuine nonzero projection and its opposite in the
previously certified nonzero cubic. Bounds on individual root sets are
not a claim of a multiplicity-weighted count of pairs. -/
theorem physical_nonzero_projection (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g, ∀j : Placement,F.incoming≤j.level.val → j.level.val+F.outgoing≤8 →
      projection j g≠0 ∧ (firstChoices j g).card≤54 ∧ F.leftShift/g∈firstChoices j g ∧
      (candidates g (F.leftShift/g)).card≤3 ∧ F.rightShift/g∈candidates g (F.leftShift/g) := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  refine ⟨F,fun j l r=>?_⟩
  have h:=attained_polynomials F o lo ng hd j l r
  have cap : 3≤j.level.val ∧ j.level.val≤5:=by cases j <;> decide
  exact ⟨projection_nonzero j g ng,firstChoices_card j g,firstChoices_mem ng h.1 h.2,
    candidates_card _ _,(F.opposite_ratios o lo ng hd j.level cap ⟨l,r⟩).1⟩

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
