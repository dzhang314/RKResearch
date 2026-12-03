module

public import RKCert.ReviewedNative.SDIRK8NineOriginalOpeningLaws
public import RKCert.ReviewedNative.SDIRK8NineMissingFourthClocks

@[expose] public section

/-! A genuinely absent forward or signed accelerated head on a true
nine-edge tableau forces that end's opening shift to equal the common
diagonal or twice that diagonal. This is a conditional restriction,
not individual nonvanishing and not a nine-edge exclusion. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads DelayedRatio
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

namespace Frame
theorem front_missing_shift (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    F.t=g ∨ F.t=2*g := by
  let T:=F.frontChain
  have laws:=F.original_front_laws o lo ng hd h
  have start:=T.window.zero (1:Fin s→K)
  rw [first_hop] at start
  have z2 : F.frontHead (F.spine.node 2)=0:=by
    by_contra live
    have earlier:=h.front _ (F.alone 2).1 live
    rw [(F.alone 2).2.1] at earlier
    exact (by decide : ¬3≤(2:ℕ)) earlier
  refine raw_window_ratio T.window ng h.live_front (show (1:Fin s→K) (F.spine.node 0)≠0 from one_ne_zero)
    (F.spine.edge 0) (F.spine.edge 1) (F.spine.edge 2) start ?_ ?_ ?_ laws.seed laws.cube laws.line ?_ ?_
  · change nodes A (F.spine.node 1)-g*1=F.t
    rw [mul_one]
    rfl
  · change nodes A (F.spine.node 2)-g*1=2*F.t
    rw [mul_one]
    exact h.front_clock
  · change nodes A (F.spine.node 3)-g*1=3*F.t
    rw [mul_one]
    exact F.front_missing_clock o lo ng hd h lost
  · rw [genuine_front_head]
    exact z2
  · rw [genuine_front_head]
    exact lost

theorem rear_missing_shift (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    F.u=g ∨ F.u=2*g := by
  let T:=F.rearChain
  have laws:=F.original_rear_laws o lo ng hd
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have close : rearShift A g (F.spine.node 9)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  have z2 : F.rearHead (F.spine.node 7)=0:=by
    by_contra live
    have earlier:=(h.rear _ live).2
    rw [(F.alone 7).2.1] at earlier
    exact (by decide : ¬(7:ℕ)≤6) earlier
  apply raw_window_ratio T.window ng h.live_rear F.spine.terminal (F.spine.edge 8) (F.spine.edge 7)
    (F.spine.edge 6) close (show rearShift A g (F.rearSites 1)=F.u from rfl) h.rear_clock
    (F.rear_missing_clock o lo ng hd h lost) laws.seed laws.cube laws.line
  · rw [genuine_rear_head]
    exact z2
  · rw [genuine_rear_head]
    exact lost
end Frame

theorem original_missing_shifts (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → F.t=g ∨ F.t=2*g) ∧
      (F.rearHead (F.spine.node 6)=0 → F.u=g ∨ F.u=2*g) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.front_missing_shift o lo ng hd h,F.rear_missing_shift o lo ng hd h⟩

end RKResearch.Certified.Graded.DepthNine
