module

public import RKCert.ReviewedNative.SDIRK8NineTripleArithmetic
public import RKCert.ReviewedNative.SDIRK8NineMissingShiftRatios

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords FrontRead RearRead CubicReads DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

namespace ThreeClocks
def OriginalGrid (g t a b c : K) : Prop := c=2*b-a ∧ ((t=g ∧ a=2*g) ∨ (t=2*g ∧ a=g))
end ThreeClocks

namespace Frame
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem lost_front_grid (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    ThreeClocks.OriginalGrid g F.t (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (nodes A (F.spine.node 6)) := by
  obtain ⟨live,read⟩:=F.front_delayed_clocks o ng h lost
  exact ThreeClocks.oriented_progression read live (F.delayed_front o h lost).1 (F.front_missing_shift o lo ng hd h lost)

theorem lost_rear_grid (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    ThreeClocks.OriginalGrid g F.u (1-nodes A (F.spine.node 5)) (1-nodes A (F.spine.node 4)) (1-nodes A (F.spine.node 3)) := by
  obtain ⟨live,read⟩:=F.missing_rear_oriented o ng h lost
  exact ThreeClocks.oriented_progression read live ((flip_m g F.t F.u).trans (F.delayed_rear o h lost).1)
    (F.rear_missing_shift o lo ng hd h lost)

theorem actual_opposite_grids (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → ThreeClocks.OriginalGrid g F.t (nodes A (F.spine.node 4))
        (nodes A (F.spine.node 5)) (nodes A (F.spine.node 6))) ∧
      (F.rearHead (F.spine.node 6)=0 → ThreeClocks.OriginalGrid g F.u (1-nodes A (F.spine.node 5))
        (1-nodes A (F.spine.node 4)) (1-nodes A (F.spine.node 3))) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.lost_front_grid o lo ng hd h,F.lost_rear_grid o lo ng hd h⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
