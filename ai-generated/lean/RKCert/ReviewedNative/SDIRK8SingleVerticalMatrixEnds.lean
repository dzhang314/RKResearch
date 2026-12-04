module

public import RKCert.ReviewedNative.SDIRK8FifthTapPhysicalMatrix
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open CausalFour GradedPathHeight ShiftedWords FrontRead RearRead CubicReads DelayedRatio DelayedRatio.FourthTaps
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_matrix (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (d : CellData)
    (tap : TapReads F.frontChain.window (1:Fin s→K) g F.t)
    (mid : FourthReads F.frontChain.window (1:Fin s→K) g F.t (shift A g (F.spine.node 3)))
    (p : FrontRegular F d) :
    F.frontChain.prefixMatrix 1=reconstructed d g F.t (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4)):=by
  have zero:=F.frontChain.window.zero (1:Fin s→K)
  rw [FrontRead.first_hop] at zero
  have hs (i : Fin s) : shift A g i=nodes A i-g:=by change nodes A i-g*1=_;rw [mul_one]
  apply physical_matrix d F.frontChain ng e.live_front (1:Fin s→K) (shift A g) (fun _=>one_ne_zero)
    (F.original_front_laws o lo ng hd e) zero (hs _) ((hs _).trans e.front_clock) (hs _) (hs _) _ tap mid _ p.2
  · intro j
    rw [F.genuine_front_head]
    by_contra nz
    have earlier:=e.front _ (F.alone (Fin.castAdd 7 j)).1 nz
    rw [(F.alone (Fin.castAdd 7 j)).2.1] at earlier
    exact (not_le_of_gt j.isLt) earlier
  · rw [F.genuine_front_head]
    exact p.1

theorem rear_matrix (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (d : CellData)
    (live : ∀j,b (firstFive F.rearSites j)≠0) (tap : TapReads F.rearChain.window b g F.u)
    (mid : FourthReads F.rearChain.window b g F.u (rearShift A g (F.spine.node 6)))
    (p : RearRegular F d) :
    F.rearChain.prefixMatrix b=reconstructed d g F.u (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5)):=by
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have zero : rearShift A g (F.rearSites 0)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  have hs (i : Fin s) : rearShift A g i=(1-nodes A i)-g:=by unfold rearShift;ring
  apply physical_matrix d F.rearChain ng e.live_rear b (rearShift A g) live
    (F.original_rear_laws o lo ng hd) zero rfl e.rear_clock (hs _) (hs _) _ tap mid _ p.2.1
  · intro j
    rw [F.genuine_rear_head]
    by_contra nz
    have earlier:=(e.rear _ nz).2
    change F.cover.level (F.spine.node (Frame.back (Fin.castAdd 7 j)))≤6 at earlier
    rw [(F.alone (Frame.back (Fin.castAdd 7 j))).2.1] at earlier
    change 9-j.val≤6 at earlier
    have :=j.isLt
    omega
  · rw [F.genuine_rear_head]
    exact p.1

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
