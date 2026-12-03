module

public import RKCert.ReviewedNative.GradedAffineCubicSecants
public import RKCert.ReviewedNative.SDIRK8CentralOriginalSystem
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

def lh (g : K) (i : ℕ) := eval (L i) g
def gx : ZP := [0,1]
theorem gx_value (g : K) : eval gx g=g := by simp [gx,eval]
theorem integer_value (g : K) (n : ℤ) : eval [n] g=(n:K) := by simp [eval]

def cubicForm (f : ℕ→K) (s p : K) := f 0*s^0*p^0+f 1*s^0*p^1+f 2*s^0*p^2+f 3*s^0*p^3+f 4*s^1*p^0+f 5*s^1*p^1+f 6*s^1*p^2+f 7*s^2*p^0+f 8*s^2*p^1+f 9*s^3*p^0

theorem head_value [CharZero K] (g x : K) : headL g x=value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x := by
  dsimp only [headL,hor4,values,lh,value3]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralSecant
