module

public import RKCert.ReviewedNative.SDIRK8FifthTapSpectral
public import RKCert.ReviewedNative.SDIRK8TwoHeadTraceReversal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open RKResearch GradedPathHeight GradedPathHeight.Words
open ShiftedWords ShiftedWords.Mirror ShiftedProbes CubicReads FrontRead RearRead
open DepthEight.Accelerated DepthEight.ShortFace Hybrid Hybrid.FifthTap
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- If the distinct original fourth clocks are reflected and the two
actual fifth clocks are midpoints, the middle strict edge and the
nonzero clock displacement cancel before comparing the two readings. -/
theorem opposite_fifth_cross (F : Frame A b g) (o : HasOrder 8 A b) (e : F.Ends)
    (same : F.t=F.u)
    (mirror : nodes A (F.spine.node 3)+nodes A (F.spine.node 6)=1)
    (away : nodes A (F.spine.node 3)≠1/2)
    (l : nodes A (F.spine.node 4)=1/2) (r : nodes A (F.spine.node 5)=1/2) :
    reverseStep A g F.rearHead (F.spine.node 5)*F.frontHead (F.spine.node 4)=
      F.rearHead (F.spine.node 5)*hop A g F.frontHead (F.spine.node 4) := by
  let L := F.spine.node 4
  let R := F.spine.node 5
  let a := nodes A (F.spine.node 3)
  let d := nodes A (F.spine.node 6)
  let N := edgeMatrix A g
  have s₁ := strict_entry F o (regular g a true) (regular g d false)
    (by change 3+1+3≤7; decide) (front_regular F e true) (rear_regular F e false)
  have s₂ := strict_entry F o (regular g a false) (regular g d true)
    (by change 3+1+3≤7; decide) (front_regular F e false) (rear_regular F e true)
  change trace g F.t F.u [.mark a,.hop g,.hop g]=
    adjAct A (.hop g) F.rearHead R*(N R L*act A (.mark a) F.frontHead L) at s₁
  change trace g F.t F.u [.hop g,.hop g,.mark d]=
    adjAct A (.mark d) F.rearHead R*(N R L*act A (.hop g) F.frontHead L) at s₂
  have dEq : 1-a=d := by change a+d=1 at mirror; linear_combination -mirror
  have sig := trace_reversed g F.t F.u [.mark a,.hop g,.hop g]
  simp only [sign,reverse,List.nil_append,List.cons_append,dEq,neg_one_mul] at sig
  have s₀ : trace g F.t F.u [.mark a,.hop g,.hop g]=
      -trace g F.t F.u [.hop g,.hop g,.mark d] := by
    rw [same]
    simpa only [same] using sig
  rw [s₁,s₂,adj_hop,act_mark,act_hop] at s₀
  have hopEq : fw N 1 F.frontHead=hop A g F.frontHead := by simp [N,fw,hop]
  rw [hopEq] at s₀
  change reverseStep A g F.rearHead R*(N R L*((nodes A L-a)*F.frontHead L))=
    -((nodes A R*F.rearHead R-d*F.rearHead R)*(N R L*hop A g F.frontHead L)) at s₀
  change nodes A L=1/2 at l
  change nodes A R=1/2 at r
  rw [l,r,←dEq] at s₀
  have ka : (1/2:K)-a≠0 := sub_ne_zero.mpr away.symm
  have kN : N R L≠0 := F.spine.edge 4
  apply mul_left_cancel₀ (mul_ne_zero kN ka)
  linear_combination s₀

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
