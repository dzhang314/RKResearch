module

public import RKCert.ReviewedNative.SDIRK8DimensionfulLostWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Once the genuine missing-head ratio is known, all six local taps
have the same weighted value in each row. The proof uses no interior
weight division. It thus simultaneously proves the next two signed
weights live, rather than assuming them in a weighted change of basis. -/
namespace RKResearch.Certified.Graded.DelayedRatio
open CausalFour
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def Balanced (P : Window M i₀ i₁ i₂ i₃) (z : I→K) (t : K) : Prop :=
  P.a10*z i₀=t*z i₁ ∧ P.a20*z i₀=t*z i₂ ∧ P.a21*z i₁=t*z i₂ ∧
  P.a30*z i₀=t*z i₃ ∧ P.a31*z i₁=t*z i₃ ∧ P.a32*z i₂=t*z i₃

omit [CharZero K] in
theorem balanced_live (P : Window M i₀ i₁ i₂ i₃) {z : I→K} {t : K}
    (B : Balanced P z t) (nz : z i₀≠0) (a : P.a10≠0) (c : P.a21≠0) (k : P.a32≠0) :
    z i₁≠0 ∧ z i₂≠0 ∧ z i₃≠0 := by
  have go {a x y : K} (e : a*x=t*y) (na : a≠0) (nx : x≠0) : y≠0:=by
    intro zero
    rw [zero,mul_zero] at e
    exact mul_ne_zero na nx e
  have one:=go B.1 a nz
  have two:=go B.2.2.1 c one
  exact ⟨one,two,go B.2.2.2.2.2 k two⟩

theorem window_balanced (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {t g : K}
    (ng : g≠0) (nt : t≠0) (ratio : t=g ∨ t=2*g)
    (zero : h i₀=0) (one : h i₁=t) (two : h i₂=2*t) (three : h i₃=3*t)
    (seed : M z=h*z) (cub : (2:K) • M (h*(h*z))=M (M (M z))+h*M (M z))
    (at2 : rawHead M h z g t i₂=0) (at3 : rawHead M h z g t i₃=0) : Balanced P z t := by
  have common : rawFeed g t=2*rawSlope g t ∧ rawSlope g t≠0:=by
    rcases ratio with e|e
    · rw [e]
      have f : rawSlope g g=g^3:=by unfold rawSlope;ring
      exact ⟨by unfold rawFeed rawBeta rawSlope;ring,f.trans_ne (pow_ne_zero 3 ng)⟩
    · rw [e]
      have f : rawSlope g (2*g)=4*g^3:=by unfold rawSlope;ring
      exact ⟨by unfold rawFeed rawBeta rawSlope;ring,f.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero 3 ng))⟩
  let Y:=M (M z)
  let L:=M (h*(h*z))
  have n2 : 2*rawSlope g t≠0:=mul_ne_zero (by norm_num) common.2
  have head_at (i : I) (e : rawHead M h z g t i=0) :
      rawSlope g t*((h i-t)*(h i*z i))-(2*rawSlope g t)*Y i=0:=by
    change rawSlope g t*((h i-t*1)*M z i)-rawFeed g t*Y i=0 at e
    rwa [seed,Pi.mul_apply,mul_one,common.1] at e
  have h2:=head_at i₂ at2
  have h3:=head_at i₃ at3
  rw [two] at h2
  rw [three] at h3
  have yy2 : Y i₂=t^2*z i₂:=by apply mul_left_cancel₀ n2;linear_combination -h2
  have yy3 : Y i₃=3*t^2*z i₃:=by apply mul_left_cancel₀ n2;linear_combination -h3
  have a1:=congrFun seed i₁
  have a2:=congrFun seed i₂
  have a3:=congrFun seed i₃
  simp only [P.one,P.two,P.three,Pi.mul_apply,one,two,three] at a1 a2 a3
  have e2 : P.a21*z i₁=t*z i₂:=by
    have yr : Y i₂=P.a21*(t*z i₁):=by
      change M (M z) i₂=_
      rw [P.two,P.zero,P.one,mul_zero,zero_add,a1]
    apply mul_left_cancel₀ nt
    linear_combination yy2-yr
  have r2 : P.a20*z i₀=t*z i₂:=by linear_combination a2-e2
  have yr3 : Y i₃=t*(P.a31*z i₁)+2*t*(P.a32*z i₂):=by
    change M (M z) i₃=_
    rw [seed,P.three]
    simp only [Pi.mul_apply,zero,one,two]
    ring
  have lr3 : L i₃=t^2*(P.a31*z i₁)+4*t^2*(P.a32*z i₂):=by
    change M (h*(h*z)) i₃=_
    rw [P.three]
    simp only [Pi.mul_apply,zero,one,two]
    ring
  have ny : M Y i₃=P.a32*Y i₂:=by
    rw [P.three]
    change P.a30*M (M z) i₀+P.a31*M (M z) i₁+_=_
    rw [P.zero,P.one,P.zero,mul_zero,mul_zero,mul_zero,zero_add,zero_add]
  have rr:=congrFun cub i₃
  change 2*L i₃=M Y i₃+h i₃*Y i₃ at rr
  rw [ny,three] at rr
  have e3 : P.a32*z i₂=t*z i₃:=by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K)≠0) (pow_ne_zero 2 nt))
    linear_combination rr - 2*lr3 + 2*t*yr3 + P.a32*yy2 + t*yy3
  have r31 : P.a31*z i₁=t*z i₃:=by
    apply mul_left_cancel₀ nt
    linear_combination yy3-yr3-2*t*e3
  have r30 : P.a30*z i₀=t*z i₃:=by linear_combination a3-r31-e3
  exact ⟨a1,r2,e2,r30,r31,e3⟩

end RKResearch.Certified.Graded.DelayedRatio
