module
public import SDIRKSevenVisibleGhostSplit
public import RKCert.ReviewedNative.SDIRKSixNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Actual normalized strict advance of the quadratic seed; its values
are used in the paid cubic square, not reconstructed by a degree guess. -/
def singularFrontAdvance (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8→K :=
  let B := SDIRKSix.scaleTable γ⁻¹ A
  SDIRKSix.tapMap B 1 (SDIRKSix.seed B)

structure SingularFrontAdvanceReads (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  second : singularFrontAdvance γ A 1=frontFirstGap γ A
  thirdZ : FrontZeroPhase γ A → singularFrontAdvance γ A 2=2-frontFirstGap γ A
  thirdA : FrontArithmeticPhase γ A → singularFrontAdvance γ A 2=(frontFirstGap γ A+2)/2
  second_ne : singularFrontAdvance γ A 1≠0
  third_ne : singularFrontAdvance γ A 2≠0

/-- No assumption about which of the first two positive-address slots
has nonzero output weight. Both paid numerical reads are true stage
entries and nonzero for either actual front phase. -/
theorem actual_singular_front_advance (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (k : arithmeticKappa (frontFirstGap γ A)=0) :
    SingularFrontAdvanceReads γ A := by
  let z := γ⁻¹
  let B := SDIRKSix.scaleTable z A
  let g := SDIRKSix.seed B
  let u := frontFirstGap γ A
  let p := singularFrontAdvance γ A
  have hn : u≠0 := (actual_front_local_reads ho ha hd hγ).first_ne
  have tr : B.IsLowerTriangular := by
    intro i j h
    change z*A i j=0
    rw [@ha i j h,mul_zero]
  have dd (i) : B i i=1 := by
    change z*A i i=1
    rw [hd,inv_mul_cancel₀ hγ]
  have rd := actual_front_local_reads ho ha hd hγ
  have g0 : g 0=1 := by
    change frontQuad γ A 0=1
    exact rd.seed0
  have g1 : g 1=0 := by
    change frontQuad γ A 1=0
    rw [rd.seed1,k]
  have h1 : p 1=u := by
    change mat B g 1-1*g 1=u
    rw [SDIRKSeven.head₁ tr dd,g0,g1]
    change z*A 1 0*1+1*0-1*0=u
    rw [rd.firstTap]
    change z*(γ*u)*1+1*0-1*0=u
    rw [←mul_assoc,inv_mul_cancel₀ hγ]
    ring
  have h2 : p 2=frontThirdGap γ A-frontNearTap γ A := by
    change mat B g 2-1*g 2=_
    rw [front_head₂ tr dd,g0,g1]
    change z*A 2 0*1+z*A 2 1*0+1*g 2-1*g 2=_
    rw [rd.outerTap]
    change z*(γ*(frontThirdGap γ A-frontNearTap γ A))*1+z*A 2 1*0+1*g 2-1*g 2=_
    rw [←mul_assoc,inv_mul_cancel₀ hγ]
    ring
  have HZ (q : FrontZeroPhase γ A) : p 2=2-u := by rw [h2,q.tapZero,q.third,sub_zero]
  have HA (q : FrontArithmeticPhase γ A) : p 2=(u+2)/2 := by
    have d : arithmeticD u=4*u := by
      have f : arithmeticKappa u=0 := k
      unfold arithmeticD arithmeticKappa at *
      linear_combination (u-2)*f
    have e := q.read.tapLaw
    change arithmeticD u*frontNearTap γ A=2*u*(3*u-2) at e
    rw [d] at e
    have t : u*(2*frontNearTap γ A-(3*u-2))=0 := by linear_combination (1/2:K)*e
    have l := (mul_eq_zero.mp t).resolve_left hn
    rw [h2,q.third]
    linear_combination (-1/2:K)*l
  refine ⟨h1,HZ,HA,fun e=>hn (h1.symm.trans e),?_⟩
  change p 2≠0
  rcases actual_front_phase ho ha hd hγ with f|f
  · rw [HZ f]
    exact sub_ne_zero.mpr (Ne.symm f.first_ne_two)
  · rw [HA f]
    apply div_ne_zero _ (by norm_num)
    intro p
    have w : u=-(2:K) := by linear_combination p
    change arithmeticKappa u=0 at k
    rw [w] at k
    norm_num [arithmeticKappa] at k

#print axioms actual_singular_front_advance
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
