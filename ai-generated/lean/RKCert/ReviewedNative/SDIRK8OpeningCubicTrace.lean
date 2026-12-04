module

public import RKCert.ReviewedNative.SDIRK8NineOriginalOpeningLaws
public import RKCert.ReviewedNative.SDIRK8LegendreOpeningValues
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Opening
open CausalFour DelayedRatio
variable {I K : Type*} [Field K]
variable {M : (I→K)→ₗ[K](I→K)} {h w : I→K} {g t : K}

/-- The cubic opening law expresses the third strict matrix power at *any*
site in terms of the clock, source weight, and quadratic defect. This is
the identity before division by the physical defect-line coefficient. -/
theorem cubic_trace (o : Frame.OpeningLaws M h w g t) (i : I) :
    let β:=rawBeta g t
    let x:=h i
    6*β*M (M (M w)) i=
      (4*g^2*x-β*(4*g-x))*rawDefect M h w g i+
      β*((4*g-x)*(g^2+2*g*x-x^2)-4*g^2*x)*w i := by
  let z:=rawDefect M h w g
  let Y:=M (M w)
  let L:=M (h*(h*w))
  have d : z i=(g^2+2*g*h i-(h i)^2)*w i+2*Y i:=raw_at g h w i
  have c:=congrFun o.cube i
  change 2*L i=M Y i+h i*Y i at c
  have l:=congrFun o.line i
  change g^2*(h i*z i)=rawBeta g t*M (g^2 • w+(2*g) • (h*w)+(2:K) • Y-h*(h*w)) i at l
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul] at l
  have y : M (h*w)=Y:=by rw [←o.seed]
  change g^2*(h i*z i)=rawBeta g t*(g^2*M w i+2*g*M (h*w) i+2*M Y i-L i) at l
  rw [y,o.seed,Pi.mul_apply] at l
  change 6*rawBeta g t*M Y i=
    (4*g^2*h i-rawBeta g t*(4*g-h i))*z i+
    rawBeta g t*((4*g-h i)*(g^2+2*g*h i-(h i)^2)-4*g^2*h i)*w i
  linear_combination -4*l+2*rawBeta g t*c+rawBeta g t*(4*g-h i)*d

/-- At the fourth node of a genuine strict opening window, the third power
has exactly one contributing path. No intermediate source weights occur. -/
theorem fourth_path {i₀ i₁ i₂ i₃ : I} (P : Window M i₀ i₁ i₂ i₃) (w : I→K) :
    M (M (M w)) i₃=P.a32*(P.a21*(P.a10*w i₀)) := by
  have zero : M (M w) i₀=0:=P.zero _
  have one : M (M w) i₁=0:=by rw [P.one,P.zero,mul_zero]
  have two : M (M w) i₂=P.a21*(P.a10*w i₀):=by rw [P.two,P.zero,P.one,mul_zero,zero_add]
  rw [P.three,zero,one,two,mul_zero,mul_zero,add_zero,zero_add]

/-- Only the initial source, three edges, defect-line coefficient and
proportionality must be nonzero. The intervening source weights need not
be supplied, and the fourth clock may coincide with a preceding clock. -/
theorem fourth_weight [CharZero K] {i₀ i₁ i₂ i₃ : I} (P : Window M i₀ i₁ i₂ i₃)
    (o : Frame.OpeningLaws M h w g t) {lam d : K} (scale : rawBeta g t≠0) (hl : lam≠0)
    (first : w i₀≠0) (a : P.a10≠0) (b : P.a21≠0) (c : P.a32≠0)
    (transfer : w i₃*d=lam*rawDefect M h w g i₃) : w i₃≠0 := by
  intro lost
  rw [lost,zero_mul] at transfer
  have dead:=(mul_eq_zero.mp transfer.symm).resolve_left hl
  have eq:=cubic_trace o i₃
  dsimp only at eq
  rw [lost,dead,mul_zero,mul_zero,add_zero,fourth_path P] at eq
  exact (mul_ne_zero (mul_ne_zero (by norm_num) scale)
    (mul_ne_zero c (mul_ne_zero b (mul_ne_zero a first)))) eq

end RKResearch.Certified.Graded.DepthNine.Legendre.Opening
