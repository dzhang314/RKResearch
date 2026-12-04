module

public import RKCert.ReviewedNative.SDIRK8FourthTapOriginalRows
public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalFourthTapResultant
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalFourthTapResultant
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFourth
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalTaps

@[expose] public section

/-! Unguarded reconstruction of the nonvertical fourth row of the
original chain on the two singly-vertical loci. If this is the reverse
signed row, the actual output weight at path position six is nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords CubicReads RearRead DelayedRatio DelayedRatio.FourthTaps
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_fourth_taps (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (k : feed (F.t/g)≠0)
    (gate : clockGate g (F.t/g) (nodes A (F.spine.node 3))≠0) :
    FourthReads F.frontChain.window (1:Fin s→K) g F.t (shift A g (F.spine.node 3)) := by
  have zero:=F.frontChain.window.zero (1:Fin s→K)
  rw [FrontRead.first_hop] at zero
  apply read_fourth F.frontChain.window ng e.live_front (F.spine.edge 2) zero
    (by change nodes A _-g*1=F.t;rw [mul_one];rfl)
    (by change nodes A _-g*1=2*F.t;rw [mul_one];exact e.front_clock)
    (F.original_front_laws o lo ng hd e) (front_taps F o lo ng hd e k)
  have eq : shift A g (F.spine.node 3)+g=nodes A (F.spine.node 3):=by
    change nodes A _-g*1+g=_
    ring
  rwa [eq]

theorem rear_fourth_taps (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (k : feed (F.u/g)≠0)
    (gate : clockGate g (F.u/g) (1-nodes A (F.spine.node 6))≠0) :
    FourthReads F.rearChain.window b g F.u (rearShift A g (F.spine.node 6)) := by
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have zero : rearShift A g (F.spine.node 9)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  apply read_fourth F.rearChain.window ng e.live_rear (F.spine.edge 6) zero rfl e.rear_clock
    (F.original_rear_laws o lo ng hd) (rear_taps F o lo ng hd e k)
  change clockGate g (F.u/g) ((1-g-nodes A (F.spine.node 6))+g)≠0
  rw [show (1-g-nodes A (F.spine.node 6))+g=1-nodes A (F.spine.node 6) by ring]
  exact gate

theorem actual_single_vertical_fourth_taps (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      ((F.t=g ∨ F.t=2*g) → b (F.spine.node 6)≠0 ∧
        FourthReads F.rearChain.window b g F.u (rearShift A g (F.spine.node 6))) ∧
      ((F.u=g ∨ F.u=2*g) →
        FourthReads F.frontChain.window (1:Fin s→K) g F.t (shift A g (F.spine.node 3))) := by
  obtain ⟨F,e,f₁,r₁,f₂,r₂⟩:=actual_single_vertical_fourth o w lo ng hd walk
  obtain ⟨J,_,a,b0,c,d⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t:=by unfold Frame.t;rw [same]
  have ju : J.u=F.u:=by unfold Frame.u;rw [same]
  rw [jt,ju] at a b0 c d
  refine ⟨F,e,?_,?_⟩
  · rintro (q|q)
    · have z:=rear_fourth_taps F o lo ng hd e (FeedOne.feed_nonzero _ _ (a q).1 (a q).2)
        (TapGateOne.model_gate_nonzero _ _ _ (a q).1 (a q).2 (f₁ q))
      exact ⟨z.1,z⟩
    · have z:=rear_fourth_taps F o lo ng hd e (FeedTwo.feed_nonzero _ _ (c q).1 (c q).2)
        (TapGateTwo.model_gate_nonzero _ _ _ (c q).1 (c q).2 (f₂ q))
      exact ⟨z.1,z⟩
  · rintro (q|q)
    · exact front_fourth_taps F o lo ng hd e (FeedOne.feed_nonzero _ _ (b0 q).1 (b0 q).2)
        (TapGateOne.model_gate_nonzero _ _ _ (b0 q).1 (b0 q).2 (r₁ q))
    · exact front_fourth_taps F o lo ng hd e (FeedTwo.feed_nonzero _ _ (d q).1 (d q).2)
        (TapGateTwo.model_gate_nonzero _ _ _ (d q).1 (d q).2 (r₂ q))

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
