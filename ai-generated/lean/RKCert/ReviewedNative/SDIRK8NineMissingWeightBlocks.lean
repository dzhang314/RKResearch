module

public import RKCert.ReviewedNative.SDIRK8NineMissingShiftRatios
public import RKCert.ReviewedNative.SDIRK8MissingHeadWeightedBlock

@[expose] public section

/-! Genuine first-four and last-four tap equations for a hypothetical
missed head. Neither a signed normalization nor individual weight
nonvanishing is assumed; the latter is proved in the terminal block. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads DelayedRatio
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

namespace Frame
theorem front_missing_balanced (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    Balanced F.frontChain.window (1:Fin s→K) F.t := by
  let T:=F.frontChain
  have laws:=F.original_front_laws o lo ng hd h
  have start:=T.window.zero (1:Fin s→K)
  rw [first_hop] at start
  have z2 : F.frontHead (F.spine.node 2)=0:=by
    by_contra live
    have earlier:=h.front _ (F.alone 2).1 live
    rw [(F.alone 2).2.1] at earlier
    exact (by decide : ¬3≤(2:ℕ)) earlier
  refine window_balanced T.window ng h.live_front (F.front_missing_shift o lo ng hd h lost)
    start ?_ ?_ ?_ laws.seed laws.cube ?_ ?_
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

theorem rear_missing_balanced (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    Balanced F.rearChain.window b F.u := by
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
  apply window_balanced T.window ng h.live_rear (F.rear_missing_shift o lo ng hd h lost)
    close (show rearShift A g (F.rearSites 1)=F.u from rfl) h.rear_clock
    (F.rear_missing_clock o lo ng hd h lost) laws.seed laws.cube
  · rw [genuine_rear_head]
    exact z2
  · rw [genuine_rear_head]
    exact lost

/-- Here the physical edge matrix is not conjugated. -/
def CompleteFront (F : Frame A b g) : Prop :=
  let p:=F.spine.node
  let N:=edgeMatrix A g
  N (p 1) (p 0)=F.t ∧ N (p 2) (p 0)=F.t ∧ N (p 2) (p 1)=F.t ∧
  N (p 3) (p 0)=F.t ∧ N (p 3) (p 1)=F.t ∧ N (p 3) (p 2)=F.t

/-- This is expressed directly on original descending indices, with
no inverse weights and no permutation of the actual tableau. -/
def CompleteRear (F : Frame A b g) : Prop :=
  let p:=F.spine.node
  let N:=edgeMatrix A g
  b (p 9)≠0 ∧ b (p 8)≠0 ∧ b (p 7)≠0 ∧ b (p 6)≠0 ∧
  b (p 9)*N (p 9) (p 8)=F.u*b (p 8) ∧
  b (p 9)*N (p 9) (p 7)=F.u*b (p 7) ∧ b (p 8)*N (p 8) (p 7)=F.u*b (p 7) ∧
  b (p 9)*N (p 9) (p 6)=F.u*b (p 6) ∧ b (p 8)*N (p 8) (p 6)=F.u*b (p 6) ∧
  b (p 7)*N (p 7) (p 6)=F.u*b (p 6)

theorem front_missing_block (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    F.CompleteFront := by
  have eq:=F.front_missing_balanced o lo ng hd h lost
  simpa only [CompleteFront,Balanced,CausalFour.Chain.window,frontChain,Pi.one_apply,mul_one] using eq

theorem rear_missing_block (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    F.CompleteRear := by
  have eq:=F.rear_missing_balanced o lo ng hd h lost
  have v:=balanced_live F.rearChain.window eq F.spine.terminal (F.spine.edge 8) (F.spine.edge 7) (F.spine.edge 6)
  obtain ⟨e10,e20,e21,e30,e31,e32⟩:=eq
  exact ⟨F.spine.terminal,v.1,v.2.1,v.2.2,(mul_comm _ _).trans e10,(mul_comm _ _).trans e20,
    (mul_comm _ _).trans e21,(mul_comm _ _).trans e30,(mul_comm _ _).trans e31,(mul_comm _ _).trans e32⟩

end Frame

theorem original_missing_blocks (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → F.CompleteFront) ∧
      (F.rearHead (F.spine.node 6)=0 → F.CompleteRear) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.front_missing_block o lo ng hd h,F.rear_missing_block o lo ng hd h⟩

end RKResearch.Certified.Graded.DepthNine
