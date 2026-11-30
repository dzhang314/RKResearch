module

public import Init

@[expose] public section

namespace RKCert.DIRK13ThreeClock
variable {R : Type u} [Lean.Grind.CommRing R]

/-- Sixty times J_a[S], J_a[xS], J_a[x²S] for S=(x-a)(x-b)(x-c). -/
def t0 (a b c : R) := -5*a^2*(a^2-2*a*b-2*a*c+6*b*c)
def t1 (a b c : R) := -a^3*(3*a^2-5*a*b-5*a*c+10*b*c)
def t2 (a b c : R) := -a^4*(2*a^2-3*a*b-3*a*c+5*b*c)

def det3 (a b c d e f g h i : R) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Three actual primitive coordinates, no division by numerical clocks. -/
theorem threeClock (u v w : R) :
    det3 (t0 u v w) (t1 u v w) (t2 u v w)
      (t0 v w u) (t1 v w u) (t2 v w u)
      (t0 w u v) (t1 w u v) (t2 w u v) =
       -300*u^2*v^2*w^2*(u-v)^3*(u-w)^3*(v-w)^3 := by
  simp only [det3,t0,t1,t2]
  grind

#print axioms threeClock
end RKCert.DIRK13ThreeClock
