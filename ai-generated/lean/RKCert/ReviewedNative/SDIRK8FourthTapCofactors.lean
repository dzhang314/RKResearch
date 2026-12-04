module

public import RKCert.ReviewedNative.SDIRK8WeightedOpeningTaps
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Solve the fourth-row equations before normalizing the current
source weight. A nonzero consecutive original edge forces that
weight to survive; both cofactors then determine the actual taps. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FourthTaps
open CausalFour
variable {K : Type*} [Field K]

def firstMinor (t y : K) := 2*t-y
def secondMinor (t y a : K) := 8*t-a-2*y
def firstLine (g v t y : K) := 2*y-beta v*(2*g-t)
def secondLine (g v t y a : K) := 4*y-2*beta v*(2*g-2*t+a)
def divisor (g v t y a : K) :=
  firstMinor t y*secondLine g v t y a-secondMinor t y a*firstLine g v t y
def forcing (g v y : K) := y*(beta v*g^2-g^2-2*g*y+y^2)

def clockGate (g v a : K) : K :=
  (4*(1+beta v)*slope v-2*(4+beta v)*feed v)*(a-g)+
    beta v*(8*g*feed v-4*g*slope v-6*(g*v)*slope v)

/-- The determinant of the normalized system is affine in the fourth abscissa.
No division by the current weight is needed. -/
theorem divisor_gate {g v t y a : K} (vt : v*g=t) (adj : a*feed v=2*t*slope v) :
    feed v*divisor g v t y a=t*clockGate g v (y+g) := by
  unfold divisor firstMinor secondMinor firstLine secondLine clockGate
  rw [←vt] at adj ⊢
  linear_combination (2*(1+beta v)*y-beta v*(2*g+3*(v*g)))*adj

theorem cofactor_solve {u₁ u₂ v₁ v₂ f t y z x₀ x₁ x₂ : K}
    (nt : t≠0) (live : x₂≠0) (det : u₁*v₂-u₂*v₁≠0)
    (sum : x₀+x₁+x₂=y*z) (cub : u₁*x₁+u₂*x₂=0)
    (lin : t*(v₁*x₁+v₂*x₂)=f*z) :
    let d:=t*(u₁*v₂-u₂*v₁)
    let a:=-u₂*f/d
    let b:=u₁*f/d
    z≠0 ∧ x₀/z=y-a-b ∧ x₁/z=a ∧ x₂/z=b := by
  let d:=t*(u₁*v₂-u₂*v₁)
  have nd : d≠0:=mul_ne_zero nt det
  have h₁ : d*x₁=-u₂*f*z:=by
    dsimp [d]
    linear_combination t*v₂*cub-u₂*lin
  have h₂ : d*x₂=u₁*f*z:=by
    dsimp [d]
    linear_combination u₁*lin-t*v₁*cub
  have nz : z≠0:=right_ne_zero_of_mul (h₂ ▸ mul_ne_zero nd live)
  have a : x₁/z= -u₂*f/d:=by
    apply (div_eq_div_iff nz nd).2
    linear_combination h₁
  have b : x₂/z= u₁*f/d:=by
    apply (div_eq_div_iff nz nd).2
    linear_combination h₂
  refine ⟨nz,?_,a,b⟩
  change x₀/z=y-(-u₂*f/d)-u₁*f/d
  rw [←a,←b,eq_sub_iff_add_eq,eq_sub_iff_add_eq,←add_div,←add_div,(div_eq_iff nz)]
  linear_combination sum

end RKResearch.Certified.Graded.DelayedRatio.FourthTaps
