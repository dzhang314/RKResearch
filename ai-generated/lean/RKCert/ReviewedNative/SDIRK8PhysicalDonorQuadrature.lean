module

public import RKCert.ReviewedNative.SDIRK8OpeningCubicTrace
public import RKCert.ReviewedNative.SDIRK8LegendrePencilInterpolation
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor
open CausalFour DelayedRatio Opening

variable {R : Type*} [CommRing R]

def U (g β x a b c : R) : R :=
  let P:=g^2+2*g*x-x^2
  β*(6*a*x-3*b*P+2*c*((g-x)*P-g^2*x))

def V (g β x e b c : R) : R :=
  6*e*g^2*x-3*β*b-2*c*(g^2*x+β*(x-g))

/-- The factor two is retained over an arbitrary ring. No division by
the defect-line, a coordinate weight, or the fourth slope occurs. -/
theorem eliminate (g β x w z y l t e a b c : R)
    (d : z=(g^2+2*g*x-x^2)*w+2*y)
    (cube : 2*l=t+x*y)
    (trace : 6*β*t=(4*g^2*x-β*(4*g-x))*z+
      β*((4*g-x)*(g^2+2*g*x-x^2)-4*g^2*x)*w)
    (row : e*g^2*x*z=β*(a*x*w+b*y+c*l)) :
    2*z*V g β x e b c=2*w*U g β x a b c := by
  unfold U V
  linear_combination 12*row+6*β*c*cube+c*trace-β*(6*b+3*c*x)*d

variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {h w : I→K} {g t : K} {i₀ i₁ i₂ i₃ : I}

def sampleMap (h w : I→K) (a b c : K) : I→K :=
  a • w+b • (h*w)+c • (h*(h*w))

/-- Interpolation is required only at the three possible donor sites.
The strictly earlier coefficients are the original three taps; any of
them may vanish. -/
theorem fourth (P : Window M i₀ i₁ i₂ i₃) (o : Frame.OpeningLaws M h w g t) (e a b c : K)
    (d₀ : e*rawDefect M h w g i₀=sampleMap h w a b c i₀)
    (d₁ : e*rawDefect M h w g i₁=sampleMap h w a b c i₁)
    (d₂ : e*rawDefect M h w g i₂=sampleMap h w a b c i₂) :
    rawDefect M h w g i₃*V g (rawBeta g t) (h i₃) e b c=
      w i₃*U g (rawBeta g t) (h i₃) a b c := by
  let z:=rawDefect M h w g
  let Y:=M (M w)
  let L:=M (h*(h*w))
  have mapped : e*M z i₃=M (sampleMap h w a b c) i₃ := by
    rw [P.three,P.three,←d₀,←d₁,←d₂]
    dsimp only [z]
    ring
  have y : M (h*w)=Y:=by rw [←o.seed]
  have atSite : M (sampleMap h w a b c) i₃=a*h i₃*w i₃+b*Y i₃+c*L i₃:=by
    unfold sampleMap
    rw [map_add,map_add,map_smul,map_smul,map_smul,y,o.seed]
    change a*(h i₃*w i₃)+b*Y i₃+c*L i₃=_
    ring
  have l:=congrFun o.line i₃
  change g^2*(h i₃*z i₃)=rawBeta g t*M z i₃ at l
  have row : e*g^2*h i₃*z i₃=rawBeta g t*(a*h i₃*w i₃+b*Y i₃+c*L i₃) := by
    rw [←atSite,←mapped]
    linear_combination e*l
  have c3:=congrFun o.cube i₃
  change 2*L i₃=M Y i₃+h i₃*Y i₃ at c3
  have rel:=eliminate g (rawBeta g t) (h i₃) (w i₃) (z i₃) (Y i₃) (L i₃) (M Y i₃) e a b c
    (raw_at g h w i₃) c3 (cubic_trace o i₃) row
  rw [mul_assoc,mul_assoc] at rel
  exact mul_left_cancel₀ (by norm_num : (2:K)≠0) rel

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor
