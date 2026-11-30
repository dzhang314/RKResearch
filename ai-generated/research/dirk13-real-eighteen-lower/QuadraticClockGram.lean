module

public import Init

@[expose] public section

namespace RKCert.DIRK13QuadraticClockGram

variable {R : Type u} [Lean.Grind.CommRing R]

def m0 (a b c : R) := 30*a+10*b+5*c
def m1 (a b c : R) := 10*a+5*b+3*c
def m2 (a b c : R) := 5*a+3*b+2*c

/-- 60 times the three formal beta moments of (1−X)(a+bX+cX²).
The exact determinant is 5, without any real sign premise. -/
theorem betaAdjugate (a b c : R) :
    m0 a b c-5*m1 a b c+5*m2 a b c=5*a ∧
    (-5)*m0 a b c+35*m1 a b c-40*m2 a b c=5*b ∧
    5*m0 a b c-40*m1 a b c+50*m2 a b c=5*c := by
  refine ⟨?_,?_,?_⟩ <;> simp only [m0,m1,m2] <;> grind

theorem noQuadratic (a b c : R) (u0 : m0 a b c=0)
    (u1 : m1 a b c=0) (u2 : m2 a b c=0)
    (cancelFive : ∀ r : R, 5*r=0 → r=0) : a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨h0,h1,h2⟩ := betaAdjugate a b c
  rw [u0,u1,u2] at h0 h1 h2
  exact ⟨cancelFive a (by grind), cancelFive b (by grind), cancelFive c (by grind)⟩

/-- Rigid two-direction numerical zero-clock line: the given scalar
factor need only be cancellable, even if the head factor vanishes. -/
theorem zeroClockProportional (alpha beta v w h k : R)
    (hv : alpha*v=beta*h) (hw : alpha*w=beta*k)
    (cancel : ∀ r : R, alpha*r=0 → r=0) : v*k-w*h=0 := by
  apply cancel
  calc
    alpha*(v*k-w*h) = (alpha*v)*k-(alpha*w)*h := by grind
    _ = 0 := by rw [hv,hw]; grind

#print axioms noQuadratic
#print axioms zeroClockProportional
end RKCert.DIRK13QuadraticClockGram
