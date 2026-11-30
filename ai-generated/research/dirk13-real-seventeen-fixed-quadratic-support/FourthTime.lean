module

public import Init

@[expose] public section

namespace RKCert.DIRK13QuadraticFourthTime
variable {K : Type u} [Lean.Grind.CommRing K]

def p (t a d : K) := t^2*d^2-2*t*a*d-6*t*d^2+a^2+6*a*d+d^2-4*d
def w5 (t a d : K) := 5*p t a d+4*d*(2*t*d-2*a+1)

theorem special (t d k : K) :
    w5 t (d*(t+k)) d = d*(d*(5*k^2+22*k+5)-16) := by
  simp only [w5,p]; grind

theorem specialClock (t d k : K) : t*d-d*(t+k)+d = d*(1-k) := by grind

end RKCert.DIRK13QuadraticFourthTime
