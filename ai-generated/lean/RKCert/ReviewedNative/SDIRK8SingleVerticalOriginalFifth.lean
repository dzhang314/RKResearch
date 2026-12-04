module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalFifthTapResultant
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalFifthTapResultant
public import RKCert.ReviewedNative.SDIRK8FifthTapPhysicalCoordinates
public import RKCert.ReviewedNative.SDIRK8FifthTapOperatorLiveness
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFourthTaps

@[expose] public section

/-! At the fifth local stage the two original moment equations are nonsingular
in both orientations. This proves the fifth consecutive original output weight
nonzero when the nonvertical end is the signed end. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open GradedPathHeight ShiftedWords CubicReads RearRead DelayedRatio FrontRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def RearRegular (F : Frame A b g) (d : CellData) : Prop :=
  let a:=1-nodes A (F.spine.node 6)
  let x:=1-nodes A (F.spine.node 5)
  Physical d g (F.u/g) a x (F.rearHead (F.spine.node 5)) (reverseStep A g F.rearHead (F.spine.node 5)) ∧
    gateValue d g (F.u/g) a x≠0 ∧ b (F.spine.node 5)≠0

def FrontRegular (F : Frame A b g) (d : CellData) : Prop :=
  let a:=nodes A (F.spine.node 3)
  let x:=nodes A (F.spine.node 4)
  Physical d g (F.t/g) a x (F.frontHead (F.spine.node 4)) (FrontRead.hop A g F.frontHead (F.spine.node 4)) ∧
    gateValue d g (F.t/g) a x≠0

theorem rear_from_gate (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (d : CellData)
    (p : Physical d g (F.u/g) (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5))
      (F.rearHead (F.spine.node 5)) (reverseStep A g F.rearHead (F.spine.node 5)))
    (gate : gateValue d g (F.u/g) (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5))≠0) :
    RearRegular F d := by
  let i:=F.spine.node 5
  let a:=1-nodes A (F.spine.node 6)
  let x:=1-nodes A i
  let v:=F.u/g
  let w:=modelTable d g v 0 .hop false false
  let r:= -(modelTable d g v a .hop true false)
  have ex : rearShift A g i+g=x:=by unfold rearShift x;ring
  refine ⟨p,gate,?_⟩
  apply FifthTaps.operator_live (a:=a) (r:=r) (w:=w) i ng (F.original_rear_laws o lo ng hd)
  · rw [ex,F.genuine_rear_head]
    exact p.2.1
  · rw [F.genuine_rear_head]
    exact p.2.2
  · rw [ex]
    exact gate

theorem actual_single_vertical_fifth (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ (F.t=g → RearRegular F dataOne) ∧ (F.u=g → FrontRegular F dataOne) ∧
      (F.t=2*g → RearRegular F dataTwo) ∧ (F.u=2*g → FrontRegular F dataTwo) := by
  obtain ⟨F,e,fc,rc⟩:=original_ordered_middle_clocks o w lo ng hd walk
  obtain ⟨J,_,a,b0,c,d⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t:=by unfold Frame.t;rw [same]
  have ju : J.u=F.u:=by unfold Frame.u;rw [same]
  rw [jt,ju] at a b0 c d
  obtain ⟨Q,_,f₁,r₁,f₂,r₂⟩:=actual_single_vertical_fourth o w lo ng hd walk
  have sam (i : Fin 10) : Q.spine.node i=F.spine.node i:=Fin.ext ((Q.index i).trans (F.index i).symm)
  have qt : Q.t=F.t:=by unfold Frame.t;rw [sam]
  have qu : Q.u=F.u:=by unfold Frame.u;rw [sam]
  rw [qt,qu,sam] at f₁ r₁ f₂ r₂
  refine ⟨F,e,?_,?_,?_,?_⟩
  · intro h
    have p:=front_placement F o e dataOne (F.u/g) (by intro k j;cases k <;> cases j <;> rfl)
      (fun z=>by simpa only [h,div_mul_cancel₀ _ ng] using tableOneFront g (F.u/g) z) (fc (Or.inl h))
    exact rear_from_gate F o lo ng hd dataOne p
      (TapFifthOne.model_gate_nonzero _ _ _ _ (a h).1 (a h).2 (f₁ h) p.1)
  · intro h
    have p:=rear_placement F o e dataOne (F.t/g) (by intro k j;cases k <;> cases j <;> rfl)
      (fun z=>by simpa only [h,div_mul_cancel₀ _ ng] using tableOneRear g (F.t/g) z) (rc (Or.inl h))
    exact ⟨p,TapFifthOne.model_gate_nonzero _ _ _ _ (b0 h).1 (b0 h).2 (r₁ h) p.1⟩
  · intro h
    have p:=front_placement F o e dataTwo (F.u/g) (by intro k j;cases k <;> cases j <;> rfl)
      (fun z=>by simpa only [h,div_mul_cancel₀ _ ng] using tableTwoFront g (F.u/g) z) (fc (Or.inr h))
    exact rear_from_gate F o lo ng hd dataTwo p
      (TapFifthTwo.model_gate_nonzero _ _ _ _ (c h).1 (c h).2 (f₂ h) p.1)
  · intro h
    have p:=rear_placement F o e dataTwo (F.t/g) (by intro k j;cases k <;> cases j <;> rfl)
      (fun z=>by simpa only [h,div_mul_cancel₀ _ ng] using tableTwoRear g (F.t/g) z) (rc (Or.inr h))
    exact ⟨p,TapFifthTwo.model_gate_nonzero _ _ _ _ (d h).1 (d h).2 (r₂ h) p.1⟩

theorem five_original_weights (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ ((F.t=g ∨ F.t=2*g) →
      b (F.spine.node 5)≠0 ∧ b (F.spine.node 6)≠0 ∧ b (F.spine.node 7)≠0 ∧
      b (F.spine.node 8)≠0 ∧ b (F.spine.node 9)≠0) := by
  obtain ⟨F,e,a,_,c,_⟩:=actual_single_vertical_fifth o w lo ng hd walk
  obtain ⟨J,_,j,_⟩:=actual_single_vertical_fourth_taps o w lo ng hd walk
  obtain ⟨Q,_,q⟩:=actual_single_vertical_taps o w lo ng hd walk
  have sj (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have sq (i : Fin 10) : Q.spine.node i=F.spine.node i:=Fin.ext ((Q.index i).trans (F.index i).symm)
  have jt : J.t=F.t:=by unfold Frame.t;rw [sj]
  have qt : Q.t=F.t:=by unfold Frame.t;rw [sq]
  refine ⟨F,e,?_⟩
  intro side
  have sideJ : J.t=g ∨ J.t=2*g:=by rw [jt];exact side
  have sideQ : Q.t=g ∨ Q.t=2*g ∨ Q.u=g ∨ Q.u=2*g:=by
    rw [qt]
    exact side.elim Or.inl (fun z=>Or.inr (Or.inl z))
  have b₆:=(j sideJ).1
  have b₇:=(q sideQ).1
  rw [sj] at b₆
  rw [sq] at b₇
  refine ⟨?_,b₆,b₇,e.live_neighbor,F.spine.terminal⟩
  exact side.elim (fun l=>(a l).2.2) (fun l=>(c l).2.2)

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
