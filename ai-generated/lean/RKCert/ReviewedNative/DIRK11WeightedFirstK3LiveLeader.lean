module

/-! Small denominator-free slope factor and homogeneous D264 projection. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3LiveLeader
open Lean.Grind
variable {R : Type} [CommRing R]

/-- True affine coefficient after also retaining the product r*s.
The relation t·H B(r)=H(r−1) can be used without dividing by any
ordinary cofactor or primitive. -/
theorem slope_factor
    (r t H e m J₀ J₁ V W : R)
    (ht : t*(r*e-m)=H*(r-1))
    (hW : W=e*J₁-m*J₀-(H+2*e)*V) :
    (e-m)*(J₁-2*V)-W+r*(-(e-m)*J₀+W) =
      (r*e-m)*(J₁-J₀-(2+t)*V) := by
  calc
    _=(r*e-m)*(J₁-J₀)-(H*(r-1)+2*(r*e-m))*V := by
      rw [hW]
      clear hW ht
      grind
    _=_ := by
      rw [←ht]
      clear ht hW
      grind

/-- The homogeneous lost-slope necessary cubic is valid even
when its actual V coefficient is zero. -/
theorem homogeneous_loss
    (t V θ c₀ c₁ c₂ c₃ : R)
    (ht : θ=V*t)
    (hf : c₃*t^3+c₂*t^2+c₁*t+c₀=0) :
    c₃*θ^3+c₂*θ^2*V+c₁*θ*V^2+c₀*V^3=0 := by
  calc
    _=V^3*(c₃*t^3+c₂*t^2+c₁*t+c₀) := by
      rw [ht]
      clear ht hf
      grind
    _=0 := by rw [hf]; grind

end RKResearch.DIRK11WeightedFirstK3LiveLeader
#print axioms RKResearch.DIRK11WeightedFirstK3LiveLeader.slope_factor
#print axioms RKResearch.DIRK11WeightedFirstK3LiveLeader.homogeneous_loss
