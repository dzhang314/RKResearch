module
public import SDIRKSevenHiddenSimpleActual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def hiddenPhysicalCenterContact (z a : K) (h k : Fin 3→K) : K :=
  let T := causalT z h k
  let M := causalM z h k
  let S₀ := betaCross z h k 0
  let S₁ := betaCross z h k 1
  let S₂ := betaCross z h k 2
  z*(T*S₂-M*S₁)-a*(T*S₁-M*S₀)

/-- The additional causal contact for a literal fourth clock.
It does not divide by the center T, even in a fully hidden cubic. -/
theorem ScalarCrossContacts.hiddenCenter {z a c : K} {h k : Fin 3→K}
    (H : ScalarCrossContacts z a c h k) (hz : z≠0) :
    hiddenPhysicalCenterContact z a h k=0 := by
  have hl : z*hiddenPhysicalCenterContact z a h k=0 := by
    let T := causalT z h k
    let M := causalM z h k
    let S₀ := betaCross z h k 0
    let S₁ := betaCross z h k 1
    let S₂ := betaCross z h k 2
    change z*(z*(T*S₂-M*S₁)-a*(T*S₁-M*S₀))=0
    calc
      _ = T*z^2*S₂-(a*T+z*M)*z*S₁+a*(z*M)*S₀ := by ring
      _ = T*(z^2*S₂-(a+c)*z*S₁+a*c*S₀) := by rw [show z*M=c*T from H.nx]; ring
      _ = 0 := by
        rw [show z^2*S₂-(a+c)*z*S₁+a*c*S₀=0 from H.xx,mul_zero]
  exact (mul_eq_zero.mp hl).resolve_left hz

#print axioms ScalarCrossContacts.hiddenCenter
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
