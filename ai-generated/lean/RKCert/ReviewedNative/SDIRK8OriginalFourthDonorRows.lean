module

public import RKCert.ReviewedNative.SDIRK8ThreeDonorDefectInterpolant
public import RKCert.ReviewedNative.SDIRK8OriginalFourthReverseWeight
public import RKCert.ReviewedNative.SDIRK8LegendreForwardDefects

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor
open GradedPathHeight ShiftedWords CubicReads RearRead FrontRead DelayedRatio Opening Interpolation
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Actual forward fourth stage. There is no dirtiness assumption at any
stage, no full-rank hypothesis, and no assumed fourth-stage slope. -/
theorem original_front (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let i:=F.spine.node 3;let x:=shift A g i
    D2 A i*fourthV g F.t (F.t/g) x=fourthU g F.t (F.t/g) x := by
  let e:=F.ends o lo ng hd
  have x₁ : shift A g (F.spine.node 1)=F.t:=by change nodes A _-g*1=F.t;rw [mul_one];rfl
  have x₂ : shift A g (F.spine.node 2)=2*F.t:=by change nodes A _-g*1=2*F.t;rw [mul_one];exact e.front_clock
  have head : rawHead (hop A g) (shift A g) 1 g F.t (F.spine.node 2)=0 := by
    rw [F.genuine_front_head]
    by_contra live
    have earlier:=e.front _ (F.alone 2).1 live
    rw [(F.alone 2).2.1] at earlier
    exact (by decide : ¬3≤(2:ℕ)) earlier
  have eq:=from_head F.frontChain.window (F.original_front_laws o lo ng hd e)
    ng e.live_front (front_shift_zero F) x₁ x₂ head
  rw [Frame.original_front_defect] at eq
  simpa only [Pi.one_apply,one_mul] using eq

/-- Actual reflected fourth stage. This is a *signed* source row, not a second
ordinary tableau. There are no nonzero-defect or nonzero-weight assumptions. -/
theorem original_rear (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let i:=F.spine.node 6;let x:=rearShift A g i
    signedSecond A b i*fourthV g F.u (F.u/g) x=b i*fourthU g F.u (F.u/g) x := by
  let e:=F.ends o lo ng hd
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have x₀ : rearShift A g (F.rearSites 0)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  have x₁ : rearShift A g (F.rearSites 1)=F.u:=rfl
  have head : rawHead (reverseStep A g) (rearShift A g) b g F.u (F.rearSites 2)=0 := by
    rw [F.genuine_rear_head]
    by_contra live
    have earlier:=(e.rear _ live).2
    change F.cover.level (F.spine.node 7)≤6 at earlier
    rw [(F.alone 7).2.1] at earlier
    exact (by decide : ¬(7:ℕ)≤6) earlier
  have eq:=from_head F.rearChain.window (F.original_rear_laws o lo ng hd)
    ng e.live_rear x₀ x₁ e.rear_clock head
  rw [Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)] at eq
  exact eq

/-- Recover the *ordinary* defect in the reflected fourth row only after
the fourth weight was shown nonzero. Still no division by either U or V. -/
theorem original_rear_unweighted (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g)
    (sink : D2 A (F.spine.node 9)≠0) (prior : D2 A (F.spine.node 8)≠0)
    {lam : K} (signed : ∀i,b i*D2 A i=lam*signedSecond A b i) :
    let i:=F.spine.node 6;let x:=rearShift A g i
    D2 A i*fourthV g F.u (F.u/g) x=lam*fourthU g F.u (F.u/g) x := by
  let i:=F.spine.node 6
  let x:=rearShift A g i
  let v:=fourthV g F.u (F.u/g) x
  let u:=fourthU g F.u (F.u/g) x
  have row : signedSecond A b i*v=b i*u:=original_rear F o lo ng hd
  have nw:=original_fourth_reverse_weight F o lo ng hd sink prior
  change D2 A i*v=lam*u
  apply mul_left_cancel₀ nw
  change b i*(D2 A i*v)=b i*(lam*u)
  linear_combination v*signed i+lam*row

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor
