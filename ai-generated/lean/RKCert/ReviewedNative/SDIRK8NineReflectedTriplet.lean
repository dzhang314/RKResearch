module

public import RKCert.ReviewedNative.SDIRK8NineTripletClockRead
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords ShiftedWords.Mirror DepthEight.Accelerated DepthEight.CenteredRead DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

/-- Reverse the three physical singleton insertions, exchanging the
true end shifts and replacing every actual clock by its complement. -/
theorem ThreeClocks.Reads.reflected {g t u x y z : K} (h : ThreeClocks.Reads g t u x y z) :
    ThreeClocks.Reads g u t (1-z) (1-y) (1-x) := by
  have rev (w : List (Letter K)) (zero : trace g t u (reverse w)=0) : trace g u t w=0 := by
    rw [trace_reversed g u t w,zero,mul_zero]
  have comp (a : K) : 1-(1-a)=a:=by ring
  apply ThreeClocks.of_centered
  · apply rev
    change trace g t u [.hop g,.hop g,.mark (1-(1-z))]=0
    rw [comp]
    exact (delete_trace_mark g t u [.hop g,.hop g] [] z).trans (sub_eq_zero.mpr h.last)
  · apply rev
    change trace g t u [.hop g,.mark (1-(1-y)),.hop g]=0
    rw [comp]
    exact (delete_trace_mark g t u [.hop g] [.hop g] y).trans (sub_eq_zero.mpr h.middle)
  · apply rev
    change trace g t u [.mark (1-(1-x)),.hop g,.hop g]=0
    rw [comp]
    exact (delete_trace_mark g t u [] [.hop g,.hop g] x).trans (sub_eq_zero.mpr h.first)

namespace Frame
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem missing_rear_oriented (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (h : F.Ends)
    (lost : F.rearHead (F.spine.node 6)=0) :
    rawD g F.u F.t≠0 ∧ ThreeClocks.Reads g F.u F.t
      (1-nodes A (F.spine.node 5)) (1-nodes A (F.spine.node 4)) (1-nodes A (F.spine.node 3)) := by
  obtain ⟨live,reads⟩:=F.rear_delayed_clocks o ng h lost
  exact ⟨fun z=>live ((flip_d g F.t F.u).symm.trans z),reads.reflected⟩

theorem physical_missing_triplets (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → rawD g F.t F.u≠0 ∧ ThreeClocks.Reads g F.t F.u
        (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (nodes A (F.spine.node 6))) ∧
      (F.rearHead (F.spine.node 6)=0 → rawD g F.u F.t≠0 ∧ ThreeClocks.Reads g F.u F.t
        (1-nodes A (F.spine.node 5)) (1-nodes A (F.spine.node 4)) (1-nodes A (F.spine.node 3))) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.front_delayed_clocks o ng h,F.missing_rear_oriented o ng h⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
