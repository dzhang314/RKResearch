module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open IntegerPolyRootReplay ShiftedWords Accelerated CubicReads

/-- Each entry is an integer polynomial in the diagonal. The two
physical ratios occur to degree at most three in either variable. -/
abbrev Cell := ℕ→ℕ→ZP

def panel {K : Type*} [CommRing K] (x : K) (v : ℕ→K) := v 0+x*(v 1+x*(v 2+x*v 3))

def value {K : Type*} [CommRing K] (c : Cell) (g x y : K) :=
  panel y (fun j=>panel x (fun i=>eval (c j i) g))

variable {K : Type*} [Field K]
def fourReads (a e b f i j k l : K) := (-b)*(a*i-e*j)-f*(a*k-e*l)

theorem scaled (d g t u : K) (w : List (Letter K)) :
    d*trace g t u w=fourReads (slope g t) (feedCoefficient g t) (slope g u) (feedCoefficient g u)
    (d*model (frontMark g t++(w++dualMark g u)) 1) (d*model (twiceHop g++(w++dualMark g u)) 1)
    (d*model (frontMark g t++(w++twiceHop g)) 1) (d*model (twiceHop g++(w++twiceHop g)) 1) := by
  unfold trace fourReads
  ring

def clearGate {R : Type*} [CommRing R] (d a b cc ic ci ii : R) :=
  d^2*cc-d*(a*ic+b*ci)+a*b*ii

theorem scale_gate {R : Type*} [CommRing R] (h d a b cc ic ci ii : R) :
    clearGate (h*d) (h*a) (h*b) (h*cc) (h*ic) (h*ci) (h*ii)=h^3*clearGate d a b cc ic ci ii := by
  unfold clearGate
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
