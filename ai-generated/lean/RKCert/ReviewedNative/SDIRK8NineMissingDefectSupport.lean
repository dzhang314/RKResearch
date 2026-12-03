module

public import RKCert.ReviewedNative.SDIRK8NineMissingWeightBlocks
public import RKCert.ReviewedNative.SDIRK8BalancedFourDefect
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The ordinary missed head forces four specifically nonzero ordinary
quadratic defects, hence four zero individual weights if their signed
detection vanishes. A missed signed head gives four individually nonzero
signed quadratic defects. These use two different true defect operators. -/
namespace RKResearch.Certified.Graded.DepthNine
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads DelayedRatio
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

namespace Frame
omit [CharZero K] in
theorem original_front_defect (A : Matrix (Fin s) (Fin s) K) (g : K) :
    rawDefect (hop A g) (shift A g) 1 g=D2 A := by
  cases s with
  | zero=>funext i;exact Fin.elim0 i
  | succ n=>
    funext i
    have reading:=shifted_defect A g i
    change g^2*1+2*g*(shift A g i*1)+2*hop A g (hop A g 1) i-shift A g i*(shift A g i*1)=D2 A i
    rw [first_hop]
    change D2 A i=g^2+2*g*shift A g i+2*hop A g (shift A g) i-(shift A g i)^2 at reading
    linear_combination -reading

omit [CharZero K] in
theorem original_rear_defect (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K)
    (seed : reverseStep A g b=reverseMark A g b) :
    rawDefect (reverseStep A g) (rearShift A g) b g=signedSecond A b := by
  let M:=reverseStep A g
  let h:=rearShift A g
  funext i
  have reading:=second_recenter A b g i seed
  change g^2*b i+2*g*(h i*b i)+2*M (M b) i-h i*(h i*b i)=signedSecond A b i
  change M b=h*b at seed
  rw [seed]
  change signedSecond A b i=2*M (h*b) i+(g^2+2*g*h i-(h i)^2)*b i at reading
  linear_combination -reading

theorem front_four_defects (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    FourNonzero (D2 A) (F.spine.node 0) (F.spine.node 1) (F.spine.node 2) (F.spine.node 3) := by
  rw [←original_front_defect A g]
  have start:=F.frontChain.window.zero (1:Fin s→K)
  rw [first_hop] at start
  refine four_defects_live F.frontChain.window ng (F.front_missing_shift o lo ng hd h lost)
    (show (1:Fin s→K) (F.spine.node 0)≠0 from one_ne_zero)
    (F.spine.edge 0) (F.spine.edge 1) (F.spine.edge 2) start ?_ ?_ ?_
    (F.original_front_laws o lo ng hd h).seed (F.front_missing_balanced o lo ng hd h lost)
  · change nodes A (F.spine.node 1)-g*1=F.t
    rw [mul_one]
    rfl
  · change nodes A (F.spine.node 2)-g*1=2*F.t
    rw [mul_one]
    exact h.front_clock
  · change nodes A (F.spine.node 3)-g*1=3*F.t
    rw [mul_one]
    exact F.front_missing_clock o lo ng hd h lost

theorem rear_four_defects (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    FourNonzero (signedSecond A b) (F.spine.node 9) (F.spine.node 8) (F.spine.node 7) (F.spine.node 6) := by
  let T:=F.rearChain
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have close : rearShift A g (F.spine.node 9)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  rw [←original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)]
  exact four_defects_live T.window ng (F.rear_missing_shift o lo ng hd h lost) F.spine.terminal
    (F.spine.edge 8) (F.spine.edge 7) (F.spine.edge 6) close
    (show rearShift A g (F.rearSites 1)=F.u from rfl) h.rear_clock
    (F.rear_missing_clock o lo ng hd h lost) (F.original_rear_laws o lo ng hd).seed
    (F.rear_missing_balanced o lo ng hd h lost)

theorem front_four_silent (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0)
    (undetected : b*D2 A=0) :
    b (F.spine.node 0)=0 ∧ b (F.spine.node 1)=0 ∧ b (F.spine.node 2)=0 ∧ b (F.spine.node 3)=0 := by
  have nz:=F.front_four_defects o lo ng hd h lost
  have force (i : Fin s) (di : D2 A i≠0) : b i=0:=
    (mul_eq_zero.mp (show b i*D2 A i=0 from congrFun undetected i)).resolve_right di
  exact ⟨force _ nz.1,force _ nz.2.1,force _ nz.2.2.1,force _ nz.2.2.2⟩

end Frame

theorem original_missing_defects (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → FourNonzero (D2 A)
        (F.spine.node 0) (F.spine.node 1) (F.spine.node 2) (F.spine.node 3)) ∧
      (F.frontHead (F.spine.node 3)=0 → b*D2 A=0 →
        b (F.spine.node 0)=0 ∧ b (F.spine.node 1)=0 ∧ b (F.spine.node 2)=0 ∧ b (F.spine.node 3)=0) ∧
      (F.rearHead (F.spine.node 6)=0 → FourNonzero (signedSecond A b)
        (F.spine.node 9) (F.spine.node 8) (F.spine.node 7) (F.spine.node 6)) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.front_four_defects o lo ng hd h,F.front_four_silent o lo ng hd h,F.rear_four_defects o lo ng hd h⟩

end RKResearch.Certified.Graded.DepthNine
