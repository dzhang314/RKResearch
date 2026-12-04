module

public import RKCert.ReviewedNative.SDIRK8LegendreOpeningValues
public import RKCert.ReviewedNative.SDIRK8QuarticLegendrePure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Denominator-cleared quadratic interpolation through the actual original
clock (not a reflected polynomial variable). The same three coefficients of
the unknown quadratic occur for both orientations. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Interpolation
open DelayedRatio Opening MidpointFour
variable {K : Type*} [Field K] [CharZero K]

def thirdNumerator (v : K) := -beta v*cubic v
def common (v : K) := feed v*beta v*thirdNumerator v
def mass (g v : K) := 2*(g*v)^2*common v

def localDefect (v : K) : Fin 3→K := ![1,beta v,thirdNumerator v/feed v]
def defectSamples (v : K) : Fin 3→K := ![common v,common v*beta v,beta v*(thirdNumerator v)^2]
def multipliers (v : K) : Fin 3→K :=
  ![common v,feed v*thirdNumerator v,(feed v)^2*beta v]

def side (rev : Bool) (c : K) : K := if rev then 1-c else c
def point (rev : Bool) (g h : K) (i : Fin 3) := side rev (g+(i.val:K)*h)
def polynomial (a : Fin 3→K) (x : K) := a 0+a 1*x+a 2*x^2

/-- The coefficient triple is twice the squared spacing times the polynomial
interpolant. No within-triple differences are inverted. -/
def quadratic (rev : Bool) (g h : K) (v : Fin 3→K) : Fin 3→K :=
  let a := if rev then 1-g else -g
  let b : K := if rev then -1 else 1
  let q := 4*v 1-3*v 0-v 2
  let r := v 2-2*v 1+v 0
  ![2*v 0*h^2+q*h*a+r*a^2,q*h*b+2*r*a*b,r*b^2]

omit [CharZero K] in
theorem reproduce (rev : Bool) (g h : K) (a : Fin 3→K) (i : Fin 3) :
    quadratic rev g h (fun j=>polynomial a (point rev g h j)) i=2*h^2*a i := by
  fin_cases i <;> cases rev <;> norm_num [quadratic,polynomial,point,side] <;> ring

omit [CharZero K] in
theorem linear (rev : Bool) (g h r t : K) (a b : Fin 3→K) (i : Fin 3) :
    quadratic rev g h (fun j=>r*a j+t*b j) i=
      r*quadratic rev g h a i+t*quadratic rev g h b i := by
  fin_cases i <;> cases rev <;> simp [quadratic] <;> ring

omit [CharZero K] in
theorem scaledSamples {v : K} (live : feed v≠0) (i : Fin 3) :
    multipliers v i*localDefect v i=common v ∧ defectSamples v i=common v*localDefect v i := by
  fin_cases i
  · simp [multipliers,defectSamples,localDefect]
  · change feed v*thirdNumerator v*beta v=feed v*beta v*thirdNumerator v ∧ _=_
    exact ⟨by ring,rfl⟩
  · change (feed v)^2*beta v*(thirdNumerator v/feed v)=feed v*beta v*thirdNumerator v ∧
      beta v*(thirdNumerator v)^2=feed v*beta v*thirdNumerator v*(thirdNumerator v/feed v)
    constructor <;> field_simp [live]

omit [CharZero K] in
theorem gauss_side (rev : Bool) (x : K) : gauss (side rev x)=gauss x := by
  cases rev
  · rfl
  · change gauss (1-x)=gauss x
    unfold gauss;ring

def samples (g v : K) (i : Fin 3) := multipliers v i*gauss (point false g (g*v) i)
def coefP (rev : Bool) (g v : K) := quadratic rev g (g*v) (samples g v)
def coefD (rev : Bool) (g v : K) := quadratic rev g (g*v) (defectSamples v)

omit [CharZero K] in
theorem common_quadratic (rev : Bool) (g v lam B : K) (a : Fin 3→K) (live : feed v≠0)
    (stage : ∀ i,gauss (point rev g (g*v) i)=(lam*localDefect v i)*
      (polynomial a (point rev g (g*v) i)+B*(lam*localDefect v i))) (i : Fin 3) :
    coefP rev g v i=lam*mass g v*a i+lam^2*B*coefD rev g v i := by
  have eq : samples g v = fun j=>(lam*common v)*polynomial a (point rev g (g*v) j)+
      (lam^2*B)*defectSamples v j := by
    funext j
    have reflection : gauss (point rev g (g*v) j)=gauss (point false g (g*v) j) :=
      gauss_side rev _
    have q:=stage j
    rw [reflection] at q
    rw [samples,q,(scaledSamples live j).2,←(scaledSamples live j).1]
    ring
  rw [coefP,eq,linear,reproduce,coefD,mass]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.Interpolation
