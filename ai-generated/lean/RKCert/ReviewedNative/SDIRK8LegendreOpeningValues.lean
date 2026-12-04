module

public import RKCert.ReviewedNative.SDIRK8WeightedOpeningTaps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first three actual quadratic defects in a strictly advancing orientation.
Only the strictly lower operator acts. No output weight is inverted in these
identities, and the two denominators are treated separately. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Opening
open CausalFour DelayedRatio
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def cubic (v : K) : K := 4*v^3-12*v^2+3*v+2

omit [CharZero K] in
theorem numerator (v : K) : feed v*(1+4*v-4*v^2)+4*v^2*slope v= -beta v*cubic v := by
  unfold feed slope beta cubic
  ring

omit [CharZero K] in
theorem raw_at (g : K) (h z : I→K) (i : I) :
    DelayedRatio.rawDefect M h z g i=(g^2+2*g*h i-(h i)^2)*z i+2*M (M z) i := by
  change g^2*z i+2*g*(h i*z i)+2*M (M z) i-h i*(h i*z i)=_
  ring

/-- A nonzero signed proportionality prevents a missing third reverse weight:
if it vanished, the signed quadratic defect there would be twice the product
of the two strict opening coefficients and the terminal weight. -/
theorem third_weight (P : Window M i₀ i₁ i₂ i₃) (g : K) (h z : I→K)
    {lam d : K} (hl : lam≠0) (first : z i₀≠0) (a : P.a10≠0) (b : P.a21≠0)
    (transfer : z i₂*d=lam*rawDefect M h z g i₂) : z i₂≠0 := by
  intro lost
  have yy : M (M z) i₂=P.a21*(P.a10*z i₀) := by
    rw [P.two,P.zero,P.one,mul_zero,zero_add]
  rw [lost,zero_mul] at transfer
  have dead := (mul_eq_zero.mp transfer.symm).resolve_left hl
  rw [raw_at,lost,mul_zero,zero_add,yy] at dead
  exact (mul_ne_zero (by norm_num) (mul_ne_zero b (mul_ne_zero a first))) dead

theorem feed_live {v t x a : K} (ht : t≠0) (hx : x≠0)
    (eq : feed v*a=2*t*slope v*x) : feed v≠0 := by
  intro bad
  rw [bad,zero_mul] at eq
  have hs : slope v=0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hx)).resolve_left
    (mul_ne_zero (by norm_num) ht)
  have h : v=2/3 := by
    apply (eq_div_iff (by norm_num : (3:K)≠0)).2
    unfold slope at hs
    linear_combination hs
  rw [h] at bad
  norm_num [feed,beta] at bad

omit [CharZero K] in
theorem three (P : Window M i₀ i₁ i₂ i₃) (g v : K) (h z : I→K)
    (h₀ : h i₀=0) (h₁ : h i₁=g*v) (h₂ : h i₂=2*(g*v))
    (seed : M z=h*z) (law : feed v*(P.a21*z i₁)=2*(g*v)*slope v*z i₂) :
    rawDefect M h z g i₀=g^2*z i₀ ∧ rawDefect M h z g i₁=g^2*beta v*z i₁ ∧
      feed v*rawDefect M h z g i₂=g^2*(-beta v*cubic v)*z i₂ := by
  have y₁ : M (M z) i₁=0 := by rw [P.one,P.zero,mul_zero]
  have y₂ : M (M z) i₂=P.a21*((g*v)*z i₁) := by
    rw [P.two,P.zero,mul_zero,zero_add,seed,Pi.mul_apply,h₁]
  constructor
  · rw [raw_at,h₀,P.zero]; ring
  constructor
  · rw [raw_at,h₁,y₁]; unfold beta;ring
  · rw [raw_at,h₂,y₂,←numerator]
    linear_combination 2*(g*v)*law

end RKResearch.Certified.Graded.DepthNine.Legendre.Opening
