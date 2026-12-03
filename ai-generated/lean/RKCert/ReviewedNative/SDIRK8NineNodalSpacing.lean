module

public import RKCert.ReviewedNative.SDIRK8NineTwoTripleMoments
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ThreeClocks
variable {K : Type*} [CommRing K]

def quadratic (A B C d : K) := A+B*d+C*d^2
def spacingRes (A B C R S T : K) := (A*T-C*R)^2-(A*S-B*R)*(B*T-C*S)

/-- Valid at both zero leading coefficients, and even if all minors vanish. -/
theorem vanished_spacing (A B C R S T d : K) (p : quadratic A B C d=0) (q : quadratic R S T d=0) :
    spacingRes A B C R S T=0 := by
  unfold quadratic at p q
  have f : A*T-C*R= -d*(B*T-C*S):=by linear_combination T*p-C*q
  have h : A*S-B*R=d^2*(B*T-C*S):=by linear_combination S*p-B*q
  unfold spacingRes
  rw [f,h]
  ring

end RKResearch.Certified.Graded.DepthNine.ThreeClocks
