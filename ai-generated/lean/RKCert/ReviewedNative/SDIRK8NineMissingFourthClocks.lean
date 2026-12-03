module

public import RKCert.ReviewedNative.GradedMissingFourthClock
public import RKCert.ReviewedNative.SDIRK8NineOriginalStrictSections
public import RKCert.ReviewedNative.SDIRK8AcceleratedQuarticMembership
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! On the actual nine-edge chain, a missing head makes the respective
fourth chronological clock exactly three opening increments from g.
There is no sign assumption and no reciprocal individual weight. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads CausalFour
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {g : K} {b : Fin s→K}

theorem front_missing_clock (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    nodes A (F.spine.node 3)-g=3*F.t := by
  let T:=F.frontChain
  have one : (1:Fin s→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have v1:=hop_tree g one
  have v2:=hop_tree g v1
  have start:=F.cover.col_without_site (F.alone 3) h.front lost
  have seen:=(F.delayed_ends_live o ng F.t F.u).1 start
  have off : Before F.spine.node 4 F.frontHead:=by
    intro i lt
    by_contra live
    have low:=start _ (F.alone i).1 live
    rw [(F.alone i).2.1] at low
    change (4 : ℕ) ≤ i.val at low
    change i.val < 4 at lt
    omega
  have rank:=quartic_image_of_ten o F.width.le lo (fun i=>(hd i).trans_ne ng)
  have cut:=delayed_fourth_clock (p:=F.spine.node) T.window (zeroSpace A 4) (volterra A)
    (neg_ne_zero.mpr (pow_ne_zero 2 ng)) (fun i v z=>prefix_pivot T.closed i z) rank.2.2.le
    (show (1:Fin s→K) (F.spine.node 0)≠0 from one_ne_zero) (F.spine.edge 0) (F.spine.edge 1) (F.spine.edge 2)
    (volterra_treeSpace o 2 (by decide) (treeSpace_mono A (by decide : 0≤2) one))
    (volterra_treeSpace o 2 (by decide) (treeSpace_mono A (by decide : 1≤2) v1))
    (volterra_treeSpace o 2 (by decide) v2) (volterra_treeSpace o 2 (by decide) (high_is_two A g F.t))
    ((ordinary_discrepancy A g).symm ▸ FrontRead.fourth_paid o g) off seen
  have eq:=h.front_clock
  change nodes A (F.spine.node 3)-g*1=2*(nodes A (F.spine.node 2)-g*1)-(nodes A (F.spine.node 1)-g*1) at cut
  change nodes A (F.spine.node 3)-g=3*(nodes A (F.spine.node 1)-g)
  change nodes A (F.spine.node 2)-g=2*(nodes A (F.spine.node 1)-g) at eq
  linear_combination cut+2*eq

theorem rear_missing_clock (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    rearShift A g (F.spine.node 6)=3*F.u := by
  let T:=F.rearChain
  have b7 : cleanTest A 7 b:=clean_seed o (by decide)
  have v1:=clean_step g b7
  have v2:=clean_step g v1
  have start:=F.cover.row_without_site (k:=5) (F.alone 6) h.rear lost
  have seen:=(F.delayed_ends_live o ng F.t F.u).2 start
  have off : Before F.rearSites 4 F.rearHead:=by
    intro i lt
    by_contra live
    have up:=(start _ live).2
    change F.cover.level (F.spine.node (back i))≤5 at up
    rw [(F.alone (back i)).2.1] at up
    change 9-i.val≤5 at up
    omega
  have rank:=(rank_eight_silent o F.width.le lo (fun i=>(hd i).trans_ne ng)).2.2.2
  have cut:=delayed_fourth_clock (p:=F.rearSites) T.window (silentRows A 3) (reverseVolterra A)
    (neg_ne_zero.mpr (pow_ne_zero 2 ng)) (fun i v z=>RearRead.volterra_pivot T.closed i z) rank
    F.spine.terminal (F.spine.edge 8) (F.spine.edge 7) (F.spine.edge 6)
    (clean_volterra o (by decide) (cleanTest_mono (by decide : 5≤7) b7))
    (clean_volterra o (by decide) (cleanTest_mono (by decide : 5≤6) v1))
    (clean_volterra o (by decide) v2) (clean_volterra o (by decide) (low_is_clean o g F.u))
    ((signed_discrepancy A b g).symm ▸ RearRead.fourth_paid o g) off seen
  change rearShift A g (F.spine.node 6)=2*rearShift A g (F.spine.node 7)-F.u at cut
  rw [h.rear_clock] at cut
  linear_combination cut

end RKResearch.Certified.Graded.DepthNine.Frame
