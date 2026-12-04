module

public import RKCert.ReviewedNative.SDIRK8SilentNodalPhysical
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalTaps
public import RKCert.ReviewedNative.SDIRK8NineMissingDefectSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! On either forward vertical locus the first three literal stage-order-two
defects cannot vanish. No absence-of-output hypothesis is needed for this. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
open ShiftedWords CubicReads DelayedRatio FrontRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem opening_defects (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (side : F.t=g ∨ F.t=2*g) :
    D2 A (F.spine.node 0)=g^2 ∧
      (F.t=g → D2 A (F.spine.node 1)=2*g^2 ∧ D2 A (F.spine.node 2)=3*g^2) ∧
      (F.t=2*g → D2 A (F.spine.node 1)=g^2 ∧ D2 A (F.spine.node 2)=g^2):=by
  let P:=F.frontChain.window
  have kp : feed (F.t/g)≠0:=by
    rcases side with h|h
    · rw [h,div_self ng];norm_num [feed,beta]
    · rw [h,mul_div_cancel_right₀ _ ng];norm_num [feed,beta]
  have op:=front_taps F o lo ng hd e kp
  have aa:=op.2.2.2.2.2.2.1
  change P.a21*1/1=2*F.t*slope (F.t/g)/feed (F.t/g) at aa
  simp only [mul_one,div_one] at aa
  have a21 : P.a21=F.t:=by
    rcases side with h|h
    · rw [h,div_self ng] at aa
      rw [h];norm_num [slope,feed,beta] at aa;linear_combination aa
    · rw [h,mul_div_cancel_right₀ _ ng] at aa
      rw [h];norm_num [slope,feed,beta] at aa;linear_combination aa
  have h₀:=P.zero (1:Fin s→K)
  rw [first_hop] at h₀
  have h₁ : shift A g (F.spine.node 1)=F.t:=by change nodes A _-g*1=F.t;rw [mul_one];rfl
  have h₂ : shift A g (F.spine.node 2)=2*F.t:=by change nodes A _-g*1=2*F.t;rw [mul_one];exact e.front_clock
  have ev (i : Fin s) : D2 A i=g^2+2*g*shift A g i+2*hop A g (shift A g) i-(shift A g i)^2:=by
    have r:=congrFun (Frame.original_front_defect A g) i
    change g^2*1+2*g*(shift A g i*1)+2*hop A g (hop A g 1) i-shift A g i*(shift A g i*1)=D2 A i at r
    rw [first_hop] at r
    linear_combination -r
  have d0:=ev (F.spine.node 0)
  have d1:=ev (F.spine.node 1)
  have d2:=ev (F.spine.node 2)
  rw [P.zero,h₀] at d0
  rw [P.one,h₀,h₁] at d1
  rw [P.two,h₀,h₁,h₂,a21] at d2
  refine ⟨by linear_combination d0,?_,?_⟩ <;> intro h <;> rw [h] at d1 d2 <;>
    exact ⟨by linear_combination d1,by linear_combination d2⟩

theorem detected (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (side : F.t=g ∨ F.t=2*g)
    (active : ¬OpeningSilent F) : b*D2 A≠0:=by
  intro zero
  have ev:=opening_defects F o lo ng hd e side
  have force (i : Fin s) (nz : D2 A i≠0) : b i=0:=
    (mul_eq_zero.mp (show b i*D2 A i=0 from congrFun zero i)).resolve_right nz
  apply active
  refine ⟨force _ (ev.1 ▸ pow_ne_zero 2 ng),?_,?_⟩
  · apply force
    rcases side with h|h
    · rw [(ev.2.1 h).1];exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ng)
    · rw [(ev.2.2 h).1];exact pow_ne_zero 2 ng
  · apply force
    rcases side with h|h
    · rw [(ev.2.1 h).2];exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ng)
    · rw [(ev.2.2 h).2];exact pow_ne_zero 2 ng

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
