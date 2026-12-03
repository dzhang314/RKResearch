module

public import RKCert.ReviewedNative.SDIRK8OffcentreSecondHop
public import RKCert.ReviewedNative.SDIRK8AttainedDoubleMarkClock

@[expose] public section

/-! The same two-hop denominator is nonzero at *every attained* central
or off-centre placement. Both labels' actual clocks can therefore be
read, even if they coincide. The nine-edge alternative remains separate. -/
namespace RKResearch.Certified.Graded.DepthEight.Offcentre
open GradedPathHeight ShiftedWords Accelerated LostHead CenteredRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

theorem all_middle_denominators (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (j : Placement)
    (lower : F.incoming≤j.level.val) (upper : j.level.val+F.outgoing≤8) :
    (j.window g).denom g F.leftShift F.rightShift≠0 := by
  obtain ⟨D,k,e,_,_,pair,rest⟩:=F.interior_layout o lo ng hd j.level.val lower upper
  have eq : k=j.level:=Fin.ext e
  subst k
  rw [Placement.same_denom]
  cases j with
  | early=>
    have cap:=F.end_controls o lo ng hd (m:=3) (by decide) (by decide) D rest
    exact double_three F o ng D cap (rest 4 (by decide)) (rest 5 (by decide))
  | central=>exact (CentralSecant.central_noncancellation F o lo ng hd D pair.left.2).2.1
  | late=>
    have cap:=F.end_controls o lo ng hd (m:=5) (by decide) (by decide) D rest
    exact double_five F o ng D cap (rest 3 (by decide)) (rest 4 (by decide))

/-- For a fixed original spine these two singleton recoveries are
simultaneous at every placement compatible with both true heights. -/
theorem two_original_clocks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (j : Placement)
    (lower : F.incoming≤j.level.val) (upper : j.level.val+F.outgoing≤8) :
    let W:=j.window g
    let d:=W.denom g F.leftShift F.rightShift
    d≠0 ∧ nodes A (F.spine.node j.first)=W.front g F.leftShift F.rightShift/d ∧
      nodes A (F.spine.node j.last)=W.rear g F.leftShift F.rightShift/d ∧ W.gate g F.leftShift F.rightShift=0 := by
  have nz:=all_middle_denominators F o lo ng hd j lower upper
  have c:=attainable_marks F o lo ng hd j lower upper
  exact ⟨nz,(eq_div_iff nz).2 c.one.symm,(eq_div_iff nz).2 c.two.symm,c.joint⟩

theorem original_all_middle_clocks (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,∀j : Placement,F.incoming≤j.level.val → j.level.val+F.outgoing≤8 →
      (j.window g).denom g F.leftShift F.rightShift≠0 ∧
      nodes A (F.spine.node j.first)=(j.window g).front g F.leftShift F.rightShift/(j.window g).denom g F.leftShift F.rightShift ∧
      nodes A (F.spine.node j.last)=(j.window g).rear g F.leftShift F.rightShift/(j.window g).denom g F.leftShift F.rightShift ∧
      (j.window g).gate g F.leftShift F.rightShift=0 := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,two_original_clocks F o lo ng hd⟩

end RKResearch.Certified.Graded.DepthEight.Offcentre
