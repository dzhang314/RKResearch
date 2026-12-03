module

public import RKCert.ReviewedNative.SDIRK8NineActualPooling
public import RKCert.ReviewedNative.NineCardinalMassOffsets

@[expose] public section

/-! True pooled orientations from the original rooted-tree and graph hypotheses.
The signed conclusion uses a detected ordinary quadratic. The eighth moment is
not paid, and the two physical rows with equal abscissa are not equated. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open MarkedQuadrature GradedPathHeight ShiftedWords RearRead CubicReads
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_pooled_marks (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → ∃a : Fin 9,RepeatPhase g F.t a ∧
        FourReads F.spine.node (D2 A) 1 g F.t ∧
        PoolAt a (b ∘ F.spine.node) (nodes A ∘ F.spine.node) (D2 A ∘ F.spine.node)) ∧
      (F.rearHead (F.spine.node 6)=0 → b*D2 A≠0 → ∃(q : Fin s→K)(a : Fin 9),
        b*q=signedSecond A b ∧ RepeatPhase g F.u a ∧ FourReads F.rearSites (b*q) b g F.u ∧
        PoolAt a (b ∘ F.rearSites) ((1-nodes A) ∘ F.rearSites) (q ∘ F.rearSites)) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.front_pooled_marks o lo ng hd h,F.rear_pooled_marks o lo ng hd h⟩

end RKResearch.Certified.Graded.DepthNine.Frame
