module

public import RKCert.ReviewedNative.GradedThreeCoordinateKernel
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel
variable {K : Type*} [Field K]

/-- Coefficients of twice the true normalized degree-two accelerator
in the ordinary power basis, from constant term to quadratic. -/
def profile (g x : K) : Triple K :=
  ⟨2*g^2*x^2*(x-1),-2*g*x*(2*x-1)*(x-2),(x-1)^2*(x-2)⟩

def curve (g : K) (p : Triple K) :=
  let x:=p.a
  let y:=g*p.b
  let z:=g^2*p.c
  2*y^2*z-8*x*z^2+6*x*y*z+12*x^2*z+x^2*y

theorem on_curve (g x : K) : curve g (profile g x)=0 := by
  dsimp only [curve,profile]
  ring

theorem curve_dilation (g z : K) (p : Triple K) : curve g (dilation z p)=z^3*curve g p := by
  dsimp only [curve,dilation]
  ring

variable [CharZero K]

theorem profile_live {g : K} (ng : g≠0) (x : K) : Live (profile g x) := by
  by_cases zero : x=0
  · subst x
    apply Or.inr ∘ Or.inr
    norm_num [profile]
  by_cases one : x=1
  · subst x
    apply Or.inr ∘ Or.inl
    norm_num [profile,ng]
  apply Or.inl
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ng)) (pow_ne_zero 2 zero))
    (sub_ne_zero.mpr one)

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
