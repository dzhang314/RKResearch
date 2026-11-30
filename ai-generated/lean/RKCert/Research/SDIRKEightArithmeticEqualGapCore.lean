module

public import Init

@[expose] public section

namespace RKCert.Research.SDIRKEightArithmeticEqualGapCore

variable {R : Type u} [Lean.Grind.CommRing R]

/-- Reflect twice in the paid equal-gap read, without dividing by the
scale parameter or its square minus one. -/
theorem reflect_twice (l j f g t u : R)
    (h1 : g = l*f-j*t+j*l*u) (h2 : f = l*g-j*u+j*l*t) :
    (1-l^2)*(f+j*u)=0 := by
  have h : f = l*(l*f-j*t+j*l*u)-j*u+j*l*t := by
    calc
      f = l*g-j*u+j*l*t := h2
      _ = _ := by rw [h1]
  clear h1 h2
  grind

theorem parity_if_square_one (l j f g t u : R) (hl : l^2 = 1)
    (h1 : g = l*f-j*t+j*l*u) :
    g-(j*l)*u = l*(f-(j*l)*t) := by
  calc
    _ = l*f-j*t := by rw [h1]; grind
    _ = l*f-j*l^2*t := by rw [hl]; grind
    _ = _ := by grind

#print axioms reflect_twice
#print axioms parity_if_square_one
end RKCert.Research.SDIRKEightArithmeticEqualGapCore
