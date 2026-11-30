module

public import Init

@[expose] public section

namespace RKCert.DIRK13TwoClockMinor
variable {R : Type u} [Lean.Grind.CommRing R]

def s60 (x q r : R) := 15*x^4-20*(q+r)*x^3+30*q*r*x^2

def ys60 (x q r : R) := 12*x^5-15*(q+r)*x^4+20*q*r*x^3

/-- Sixty times the exact integrals of S=Y(Y-q)(Y-r), YS at the two read sites. -/
theorem primitiveValues (q r : R) :
    s60 q q r = 5*q^3*(2*r-q) ∧ s60 r q r = 5*r^3*(2*q-r) ∧
    ys60 q q r = q^4*(5*r-3*q) ∧ ys60 r q r = r^4*(5*q-3*r) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [s60,ys60] <;> grind

/-- The error of a causal rule on its first two proper, nonzero clocks has
rank at least two on P4: the two nodal test columns cannot be proportional.
The two signed integral factors here are scaled by 60 each. -/
theorem twoClockMinor (q r : R) :
    s60 q q r * ys60 r q r - s60 r q r * ys60 q q r =
      30*q^3*r^3*(q-r)^3 := by
  obtain ⟨h1,h2,h3,h4⟩ := primitiveValues q r
  rw [h1,h2,h3,h4]; grind

theorem rankOneImpossible (q r zq zr a b : R)
    (hn : 30*q^3*r^3*(q-r)^3≠0)
    (hq : s60 q q r=zq*a) (hr : s60 r q r=zr*a)
    (hyq : ys60 q q r=zq*b) (hyr : ys60 r q r=zr*b) : False := by
  have h := twoClockMinor q r
  rw [hq,hr,hyq,hyr] at h
  apply hn
  calc
    _ = (zq*a)*(zr*b)-(zr*a)*(zq*b) := h.symm
    _ = 0 := by grind

#print axioms primitiveValues
#print axioms twoClockMinor
#print axioms rankOneImpossible
end RKCert.DIRK13TwoClockMinor
