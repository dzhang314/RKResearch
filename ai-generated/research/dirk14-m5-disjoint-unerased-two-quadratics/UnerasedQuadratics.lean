module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.UnerasedQuadratics

open Lean.Grind
variable {K : Type} [CommRing K]

def quad (a b c t : K) := a*t^2+b*t+c

theorem threeRootQuadratic (a b c x y z rx ry rz : K)
    (hx : quad a b c x=0) (hy : quad a b c y=0) (hz : quad a b c z=0)
    (hxy : rx*(x-y)=1) (hxz : ry*(x-z)=1) (hyz : rz*(y-z)=1) :
    a=0 ∧ b=0 ∧ c=0 := by
  unfold quad at hx hy hz
  have hy' : (x-y)*(a*(x+y)+b)=0 := by grind only
  have hz' : (x-z)*(a*(x+z)+b)=0 := by grind only
  have h1 : a*(x+y)+b=0 := by
    have t := congrArg (fun v : K => rx*v) hy'
    grind only
  have h2 : a*(x+z)+b=0 := by
    have t := congrArg (fun v : K => ry*v) hz'
    grind only
  have ha : (y-z)*a=0 := by grind only
  have h3 := congrArg (fun v : K => rz*v) ha
  constructor
  · grind only
  · constructor <;> grind only

theorem clearedAtOneHead (a b c x h₀ h₁ : K) (h : h₁=x*h₀) :
    a*h₁^2+b*h₁*h₀+c*h₀^2=quad a b c x*h₀^2 := by
  rw [h]
  unfold quad
  grind only

end RKResearch.DIRK14.M5.UnerasedQuadratics

#print axioms RKResearch.DIRK14.M5.UnerasedQuadratics.threeRootQuadratic
#print axioms RKResearch.DIRK14.M5.UnerasedQuadratics.clearedAtOneHead

