module

public import RKCert.ReviewedNative.SDIRK8DimensionfulLostEquations
public import RKCert.ReviewedNative.GradedCausalFourReads
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Read the original four dimensionful equations from a literal
strict window. No operator is scaled and no individual weight is
inverted. The read at the third site is multiplied by the actual next
tap, rather than normalized by a presumed nonzero intermediate mass. -/
namespace RKResearch.Certified.Graded.DelayedRatio
open CausalFour
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def rawDefect (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g : K) : I→K :=
  g^2 • z+(2*g) • (h*z)+(2:K) • M (M z)-h*(h*z)

def rawHead (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (g t : K) : I→K :=
  rawSlope g t • ((h-t • (1:I→K))*M z)-rawFeed g t • M (M z)

theorem raw_window_ratio (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {t g : K} (ng : g≠0) (nt : t≠0)
    (live : z i₀≠0) (a : P.a10≠0) (c : P.a21≠0) (k : P.a32≠0)
    (zero : h i₀=0) (one : h i₁=t) (two : h i₂=2*t) (three : h i₃=3*t)
    (seed : M z=h*z) (cub : (2:K) • M (h*(h*z))=M (M (M z))+h*M (M z))
    (line : g^2 • (h*rawDefect M h z g)=rawBeta g t • M (rawDefect M h z g))
    (at2 : rawHead M h z g t i₂=0) (at3 : rawHead M h z g t i₃=0) : t=g ∨ t=2*g := by
  let Y:=M (M z)
  let L:=M (h*(h*z))
  have yy0 : Y i₀=0:=P.zero _
  have yy1 : Y i₁=0:=by change M (M z) i₁=0;rw [P.one,P.zero,mul_zero]
  have yy2 : Y i₂=P.a21*P.a10*z i₀:=by
    change M (M z) i₂=_
    rw [P.two,P.zero,P.one]
    ring
  have e : P.a32*Y i₂≠0:=by rw [yy2];exact mul_ne_zero k (mul_ne_zero (mul_ne_zero c a) live)
  have l0 : L i₃=t*Y i₃+2*t^2*(P.a32*z i₂):=by
    change M (h*(h*z)) i₃=t*M (M z) i₃+_
    rw [seed,P.three,P.three]
    simp only [Pi.mul_apply,zero,one,two]
    ring
  have step3 : M Y i₃=P.a32*Y i₂:=by rw [P.three,yy0,yy1,mul_zero,mul_zero,add_zero,zero_add]
  have cubic:=congrFun cub i₃
  change 2*L i₃=M Y i₃+h i₃*Y i₃ at cubic
  rw [step3,three] at cubic
  have def3:=congrFun line i₃
  change g^2*(h i₃*(g^2*z i₃+2*g*(h i₃*z i₃)+2*Y i₃-h i₃*(h i₃*z i₃)))=
    rawBeta g t*M (g^2 • z+(2*g) • (h*z)+(2:K) • Y-h*(h*z)) i₃ at def3
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul] at def3
  have ny : M (h*z)=Y:=by rw [←seed]
  change g^2*(h i₃*(g^2*z i₃+2*g*(h i₃*z i₃)+2*Y i₃-h i₃*(h i₃*z i₃)))=
    rawBeta g t*(g^2*M z i₃+2*g*M (h*z) i₃+2*M Y i₃-L i₃) at def3
  rw [ny,seed,Pi.mul_apply,three,step3] at def3
  have at_head (i : I) (eq : rawHead M h z g t i=0) :
      rawFeed g t*Y i=rawSlope g t*(h i-t)*(h i*z i):=by
    change rawSlope g t*((h i-t*1)*M z i)-rawFeed g t*Y i=0 at eq
    rw [seed,Pi.mul_apply,mul_one] at eq
    linear_combination -eq
  have t2:=at_head i₂ at2
  have t3:=at_head i₃ at3
  rw [two] at t2
  rw [three] at t3
  apply raw_four_equations (a:=P.a32*z i₂) (y:=Y i₃) (z:=z i₃) ng nt e
  · linear_combination P.a32*t2
  · linear_combination t3
  · linear_combination 2*l0-cubic
  · simp only [rawBeta] at def3 ⊢
    linear_combination (g^2+2*g*t-t^2)*cubic-2*def3

end RKResearch.Certified.Graded.DelayedRatio
