module

public import RKCert.ReviewedNative.SDIRK8DimensionfulLostWindow
public import RKCert.ReviewedNative.SDIRK8NineOriginalStrictSections
public import RKCert.ReviewedNative.SDIRK8SignedSingleResidual
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The dimensionful cubic and defect-line inputs are actual original
order equations on both orientations of a nine-edge frame. The forward
first departure is stage one (zero-based). The reverse source is the
original weight vector; no artificial reverse tableau occurs. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads DelayedRatio
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure OpeningLaws {I : Type*} (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g t : K) : Prop where
  seed : M z=h*z
  cube : (2:K) • M (h*(h*z))=M (M (M z))+h*M (M z)
  line : g^2 • (h*rawDefect M h z g)=rawBeta g t • M (rawDefect M h z g)

theorem original_front_laws (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (ends : F.Ends) :
    OpeningLaws (hop A g) (shift A g) (1:Fin s→K) g F.t := by
  cases s with
  | zero=>have impossible:=F.width;omega
  | succ n=>
    let M:=hop A g
    let h:=shift A g
    have m1 : M (1:Fin (n+1)→K)=h:=first_hop A g
    have all:=physical_identities o F.width.le lo g ng hd
    obtain ⟨y,out,prior,law⟩:=all.1
    have h0:=F.frontChain.window.zero (1:Fin (n+1)→K)
    rw [first_hop] at h0
    change nodes A (F.spine.node 0)-g*1=0 at h0
    have y0 : y.val≠0:=by
      intro z
      have ey : y=F.spine.node 0:=Fin.ext (by rw [F.index];exact z)
      apply out
      rw [ey]
      linear_combination h0
    have y1 : y.val≤1:=by
      by_contra bad
      have lt : F.spine.node 1 < y:=by
        change (F.spine.node 1).val < y.val
        rw [F.index]
        change 1 < y.val
        omega
      exact ends.live_front (sub_eq_zero.mpr (prior _ lt))
    have ey : y=F.spine.node 1:=Fin.ext (by rw [F.index];change y.val=1;omega)
    rw [ey] at law
    have cb : firstQuadratic g (nodes A (F.spine.node 1))=rawBeta g F.t:=by
      unfold firstQuadratic rawBeta t
      ring
    rw [cb] at law
    have dd : rawDefect M h 1 g=D2 A:=by
      funext i
      have reading:=shifted_defect A g i
      change g^2*1+2*g*(h i*1)+2*M (M 1) i-h i*(h i*1)=D2 A i
      rw [m1]
      change D2 A i=g^2+2*g*h i+2*M h i-(h i)^2 at reading
      linear_combination -reading
    constructor
    · simpa only [mul_one] using m1
    · rw [mul_one,m1,←pow_two]
      exact recenter A g all.2
    · rw [dd]
      have eq : h*D2 A=diag (nodes A) (D2 A)-g • D2 A:=by
        funext i
        change (nodes A i-g*1)*D2 A i=nodes A i*D2 A i-g*D2 A i
        ring
      rw [eq]
      simpa only [M,hop,edge_apply] using law

theorem original_rear_laws (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    OpeningLaws (reverseStep A g) (rearShift A g) b g F.u := by
  let M:=reverseStep A g
  let h:=rearShift A g
  have first:=actual_first_signed o F.width.le lo g ng hd
  have seed : M b=h*b:=first
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have near:=before_top_only (k:=8) o F.width.le lo ng hd F.cover every (F.alone 9) (F.alone 8).2.1
  have dd : rawDefect M h b g=signedSecond A b:=by
    funext i
    have reading:=second_recenter A b g i first
    change g^2*b i+2*g*(h i*b i)+2*M (M b) i-h i*(h i*b i)=signedSecond A b i
    rw [seed]
    change signedSecond A b i=2*M (h*b) i+(g^2+2*g*h i-(h i)^2)*b i at reading
    linear_combination -reading
  constructor
  · exact seed
  · funext i
    have law:=congrFun (actual_signed_cubic o F.width.le lo g ng hd) i
    change 2*M (h*(h*b)) i-M (M (h*b)) i-h i*M (h*b) i=0 at law
    change 2*M (h*(h*b)) i=M (M (M b)) i+h i*M (M b) i
    rw [seed]
    linear_combination law
  · rw [dd]
    exact actual_signed_beta o F.width.le lo g ng hd sink near

omit [CharZero K] in
theorem genuine_front_head (F : Frame A b g) :
    rawHead (hop A g) (shift A g) 1 g F.t=F.frontHead := by
  funext i
  change rawSlope g F.t*((nodes A i-g*1-F.t*1)*(hop A g 1) i)-
    rawFeed g F.t*hop A g (hop A g 1) i=
    DepthEight.Accelerated.slope g F.t*((nodes A i-(g+F.t))*(hop A g 1) i)-
      feedCoefficient g F.t*hop A g (hop A g 1) i
  unfold rawSlope DepthEight.Accelerated.slope rawFeed rawBeta feedCoefficient
  ring

omit [CharZero K] in
theorem genuine_rear_head (F : Frame A b g) :
    rawHead (reverseStep A g) (rearShift A g) b g F.u=F.rearHead := by
  funext i
  change rawSlope g F.u*((1-g-nodes A i-F.u*1)*(reverseStep A g b) i)-
    rawFeed g F.u*reverseStep A g (reverseStep A g b) i=
    DepthEight.Accelerated.slope g F.u*((reverseStep A g b) i*((1-nodes A i)-(g+F.u)))-
      feedCoefficient g F.u*reverseStep A g (reverseStep A g b) i
  unfold rawSlope DepthEight.Accelerated.slope rawFeed rawBeta feedCoefficient
  ring

end RKResearch.Certified.Graded.DepthNine.Frame
