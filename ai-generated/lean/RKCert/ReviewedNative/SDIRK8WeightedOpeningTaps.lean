module

public import RKCert.ReviewedNative.SDIRK8NineOriginalOpeningLaws
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The first two strictly lower rows of either original chain. In the
reverse orientation the input is the signed output vector, not a
normalized all-ones vector. Its third weight is proved nonzero before
we divide by it. -/
namespace RKResearch.Certified.Graded.DelayedRatio
open CausalFour
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def TapReads (P : Window M i₀ i₁ i₂ i₃) (z : I→K) (g t : K) : Prop :=
  let v:=t/g
  let a:=2*t*slope v/feed v
  z i₁≠0 ∧ z i₂≠0 ∧ feed v≠0 ∧ slope v≠0 ∧ a≠0 ∧
    P.a10*z i₀/z i₁=t ∧ P.a21*z i₁/z i₂=a ∧ P.a20*z i₀/z i₂=2*t-a

theorem weighted_opening (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {g t : K}
    (ng : g≠0) (nt : t≠0) (one : h i₁=t) (two : h i₂=2*t)
    (seed : M z=h*z) (head : rawHead M h z g t i₂=0) :
    feed (t/g)*(P.a21*z i₁)=2*t*slope (t/g)*z i₂ := by
  let v:=t/g
  have vt : v*g=t:=div_mul_cancel₀ _ ng
  have f : rawFeed g t=g^3*feed v:=by rw [←vt]; unfold rawFeed rawBeta feed beta;ring
  have s : rawSlope g t=g^3*slope v:=by rw [←vt];unfold rawSlope slope;ring
  have ys : M (M z) i₂=P.a21*(t*z i₁):=by
    rw [P.two,P.zero,mul_zero,zero_add,seed,Pi.mul_apply,one]
  have ys' : M z i₂=2*t*z i₂:=by rw [seed,Pi.mul_apply,two]
  change rawSlope g t*((h i₂-t*1)*M z i₂)-rawFeed g t*M (M z) i₂=0 at head
  rw [two,ys',ys,f,s] at head
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 ng) nt)
  change g^3*t*(feed v*(P.a21*z i₁))=g^3*t*(2*t*slope v*z i₂)
  linear_combination -head

theorem opening_taps (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {g t : K}
    (ng : g≠0) (nt : t≠0) (a21 : P.a21≠0) (live1 : z i₁≠0) (one : h i₁=t) (two : h i₂=2*t)
    (seed : M z=h*z) (head : rawHead M h z g t i₂=0) (k : feed (t/g)≠0) : TapReads P z g t := by
  have law:=weighted_opening P ng nt one two seed head
  have n : 2*t*slope (t/g)*z i₂≠0:=law ▸ mul_ne_zero k (mul_ne_zero a21 live1)
  have live2 : z i₂≠0:=right_ne_zero_of_mul n
  have sl : slope (t/g)≠0:=right_ne_zero_of_mul (left_ne_zero_of_mul n)
  have w1:=congrFun seed i₁
  rw [P.one,Pi.mul_apply,one] at w1
  have w2:=congrFun seed i₂
  rw [P.two,Pi.mul_apply,two] at w2
  have aa : P.a21*z i₁/z i₂=2*t*slope (t/g)/feed (t/g):=by
    apply (div_eq_div_iff live2 k).2
    linear_combination law
  refine ⟨live1,live2,k,sl,aa ▸ div_ne_zero (mul_ne_zero a21 live1) live2,
    (div_eq_iff live1).2 w1,aa,?_⟩
  rw [←aa,eq_sub_iff_add_eq,←add_div,(div_eq_iff live2)]
  exact w2

end RKResearch.Certified.Graded.DelayedRatio
