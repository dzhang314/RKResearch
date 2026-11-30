module

public import Init

@[expose] public section

namespace RKCert.Research.SDIRKEightAsymmetricRearStarCore

variable {R : Type u} [Lean.Grind.CommRing R]

def alpha (k₀ k₁ k₂ k₃ : R) : R :=
  2*(k₀+k₁+k₂+k₃+1)-k₀-k₁

def scaledPhi (k₀ k₁ k₂ k₃ s z : R) : R :=
  let a := alpha k₀ k₁ k₂ k₃
  k₀+(k₂-a)*s +(k₁+k₃*s)*z +(a+s)*z^2

theorem star_scale_at_pair (k₀ k₁ k₂ k₃ s z : R) (hz : z^2=s) :
    scaledPhi k₀ k₁ k₂ k₃ s z = k₀+k₁*z+k₂*z^2+k₃*z^3+z^4 := by
  rw [← hz]; unfold scaledPhi alpha; grind

theorem star_scale_at_endpoint (k₀ k₁ k₂ k₃ s : R) :
    scaledPhi k₀ k₁ k₂ k₃ s 1 = (2-s)*(k₀+k₁+k₂+k₃+1) := by
  unfold scaledPhi alpha; grind

/-- A formal identity in the squared gap can be evaluated at the
excluded physical radius without asserting such a physical tableau. -/
theorem formal_radius_two (l₀ l₁ j₀ j₁ z₀ z₁ Δ : R)
    (id : ∀ s : R, (2-s)*Δ*(z₀+z₁*s) - 2*(l₀+l₁*s)*(j₀+j₁*s) = 0)
    (twoCancel : ∀ x : R, (2:R)*x=0 → x=0) :
    (l₀+2*l₁)*(j₀+2*j₁) = 0 := by
  apply twoCancel
  have H := id 2
  grind

#print axioms star_scale_at_pair
#print axioms star_scale_at_endpoint
#print axioms formal_radius_two
end RKCert.Research.SDIRKEightAsymmetricRearStarCore
