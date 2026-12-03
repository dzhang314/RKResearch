module

public import RKCert.ReviewedNative.GradedCausalFourReads
public import RKCert.ReviewedNative.SDIRK8DelayedRatioScalar
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Read the four local rooted equations without normalizing any
stage weight. The starting vector may be the original signed b. -/
namespace RKResearch.Certified.Graded.DelayedRatio
open CausalFour
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def defect (M : (I→K)→ₗ[K](I→K)) (h z : I→K) : I→K :=
  z+(2:K) • (h*z)+(2:K) • M (M z)-h*(h*z)

def head (M : (I→K)→ₗ[K](I→K)) (h z : I→K) (u : K) : I→K :=
  slope u • ((h-u • (1:I→K))*M z)-feed u • M (M z)

theorem window_ratio (P : Window M i₀ i₁ i₂ i₃) {h z : I→K} {u : K} (hu : u≠0)
    (live : z i₀≠0) (a : P.a10≠0) (c : P.a21≠0) (k : P.a32≠0)
    (zero : h i₀=0) (one : h i₁=u) (two : h i₂=2*u) (three : h i₃=3*u)
    (seed : M z=h*z) (cub : (2:K) • M (h*(h*z))=M (M (M z))+h*M (M z))
    (line : h*defect M h z=beta u • M (defect M h z))
    (at2 : head M h z u i₂=0) (at3 : head M h z u i₃=0) : u=1 ∨ u=2 := by
  let Y:=M (M z)
  let L:=M (h*(h*z))
  have yy0 : Y i₀=0:=P.zero _
  have yy1 : Y i₁=0:=by change M (M z) i₁=0;rw [P.one,P.zero,mul_zero]
  have yy2 : Y i₂=P.a21*P.a10*z i₀:=by
    change M (M z) i₂=_
    rw [P.two,P.zero,P.one]
    ring
  have e : P.a32*Y i₂≠0:=by rw [yy2];exact mul_ne_zero k (mul_ne_zero (mul_ne_zero c a) live)
  have l0 : L i₃=u*Y i₃+2*u^2*(P.a32*z i₂):=by
    change M (h*(h*z)) i₃=u*M (M z) i₃+_
    rw [seed,P.three,P.three]
    simp only [Pi.mul_apply,zero,one,two]
    ring
  have step3 : M Y i₃=P.a32*Y i₂:=by rw [P.three,yy0,yy1,mul_zero,mul_zero,add_zero,zero_add]
  have cubic:=congrFun cub i₃
  change 2*L i₃=M Y i₃+h i₃*Y i₃ at cubic
  rw [step3,three] at cubic
  have def3 :=congrFun line i₃
  change h i₃*(z i₃+2*(h i₃*z i₃)+2*Y i₃-h i₃*(h i₃*z i₃))=
    beta u*M (z+(2:K) • (h*z)+(2:K) • Y-h*(h*z)) i₃ at def3
  rw [map_sub,map_add,map_add,map_smul,map_smul] at def3
  have ny : M (h*z)=Y:=by rw [←seed]
  change h i₃*(z i₃+2*(h i₃*z i₃)+2*Y i₃-h i₃*(h i₃*z i₃))=
    beta u*(M z i₃+2*M (h*z) i₃+2*M Y i₃-L i₃) at def3
  rw [ny,seed,Pi.mul_apply,three,step3] at def3
  have at_head (i : I) (eq : head M h z u i=0) :
      feed u*Y i=slope u*(h i-u)*(h i*z i):=by
    change slope u*((h i-u*1)*M z i)-feed u*Y i=0 at eq
    rw [seed,Pi.mul_apply,mul_one] at eq
    linear_combination -eq
  have t2:=at_head i₂ at2
  have t3:=at_head i₃ at3
  rw [two] at t2
  rw [three] at t3
  apply four_equations (a:=P.a32*z i₂) (y:=Y i₃) (z:=z i₃) hu e
  · linear_combination P.a32*t2
  · linear_combination t3
  · linear_combination 2*l0-cubic
  · simp only [beta] at def3 ⊢
    linear_combination (1+2*u-u^2)*cubic-2*def3

end RKResearch.Certified.Graded.DelayedRatio
