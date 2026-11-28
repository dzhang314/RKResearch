module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffineCoprimeQuinticGaussDeflation

/-- Exact subtraction of the cofactor value at a genuine ordinary
Gauss clock. This is polynomial and does not invert the cofactor value. -/
theorem gaussDeflate {R : Type*} [CommRing R] (X G r U V B L₃ K : R) :
    let L₄ := (X-G)*K;
    let S := (U+V*X)*L₄+B*L₃;
    let P := B*(U+(2*r-X)*V)*L₃+(r*V+U)^2*L₄;
    P-(U+(2*r-G)*V)*S = -V*(X-G)*(S-V*(X-r)^2*K) := by
  dsimp
  ring

/-- The actual cleared rear comparison is linear in the remaining profile
slope. The divided formula is not used when its coefficient is zero. -/
theorem tailSlope {R : Type*} [CommRing R]
    (x c r k V S₀c S₀x S₁c S₁x : R)
    (h : 2*(x-r)*(S₀c+V*S₁c)=k*(c-r)*(S₀x+V*S₁x)) :
    (2*(x-r)*S₁c-k*(c-r)*S₁x)*V+(2*(x-r)*S₀c-k*(c-r)*S₀x)=0 := by
  linear_combination h

/-- The true cleared profile can be used without dividing its slope in
any residue. Exact slope and degree-loss branches are handled in the source. -/
theorem scaledProfile {R : Type*} [CommRing R]
    (a b V S₀ S₁ : R) (h : a*V+b=0) :
    a*(S₀+V*S₁)=a*S₀-b*S₁ := by
  linear_combination S₁*h

/-- Once the product divided difference has its paid zero integral,
the simple cofactor needs only the adjacent Legendre Bézout constant. -/
theorem simpleCofactor {R : Type*} [CommRing R]
    (U V X B L₄ L₃ W₄ W₃ T Q₀ : R) (h : L₃*W₄-L₄*W₃=Q₀) :
    ((U+V*X)*L₄+B*L₃)*(T^2*W₄)
      -(T^2*L₄)*((U+V*X)*W₄+B*W₃)=B*Q₀*T^2 := by
  rw [← h]
  ring

end RKCert.ReviewedNative.SDIRK8AffineCoprimeQuinticGaussDeflation
