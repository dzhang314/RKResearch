module

/-! Portable cleared scalar gates for the normalized monomial terminal ghost. -/@[expose] public section
namespace RKResearch.DIRK11MonomialTerminal
open Lean.Grind
variable {R : Type} [CommRing R]

/-- 60 times the anchored quartic primitive divided by X, reduced by the old cubic. -/
theorem degree_one_remainder (x t u v : R) :
  12*x^4+15*t*x^3+20*u*x^2+30*v*x =
    (12*x+3*t)*(x^3+t*x^2+u*x+v) +
    (8*u-3*t^2)*x^2+(18*v-3*t*u)*x-3*t*v := by grind

theorem degree_two_remainder (x t u v : R) :
  12*x^3+15*t*x^2+20*u*x+30*v =
    12*(x^3+t*x^2+u*x+v)+3*t*x^2+8*u*x+18*v := by grind

/-- Degree three has one inverse X, cleared here by one X. -/
theorem degree_three_remainder (x t u v : R) :
  (12*x^2+15*t*x+20*u)*x+30*v =
    30*(x^3+t*x^2+u*x+v)+x*(-18*x^2-15*t*x-10*u) := by grind

/-- Nonzero second-support deviation, with both scalar denominators cleared. -/
theorem second_support_deviation (n x u d Q M : R)
    (hd : (n+2)*d=x) (hQ : Q=x^2*d*u) (hM : (n+3)*M=x^3*u) :
    (n+2)*(n+3)*(Q-M)=x^3*u := by
  rw [hQ]
  calc
    _=(n+3)*x^2*u*((n+2)*d)-(n+2)*((n+3)*M) := by grind
    _=_ := by rw [hd,hM]; grind

/-- No inversion of the actual second ghost's diagonal in the marked power row. -/
theorem additional_ghost_power (n r b t d Q : R)
    (h : (n+2)*(r*d+b*t)=r^2)
    (hQ : Q=b^2*t+r^2*d) :
    (n+2)*Q=r^3+(n+2)*b*(b-r)*t := by
  rw [hQ]
  calc
    _=r*((n+2)*(r*d+b*t))+(n+2)*b*(b-r)*t := by grind
    _=_ := by rw [h]; grind

/-- With 6 invertible the first two Jacobi coefficients already contradict
the divisible five-prefix monomial degree-three candidate. -/
theorem five_prefix_pencil (k a u : R)
    (hu : 6*u=1) (h0 : -1= -k+k*a) (h1 : 14=20*k-14*k*a) :
    (1:R)=0 := by
  have h : 6*k=0 := by grind
  have kz : k=0 := calc
    k=(6*u)*k := by rw [hu]; grind
    _=u*(6*k) := by grind
    _=0 := by rw [h]; grind
  rw [kz] at h0
  grind

end RKResearch.DIRK11MonomialTerminal
#print axioms RKResearch.DIRK11MonomialTerminal.degree_one_remainder
#print axioms RKResearch.DIRK11MonomialTerminal.degree_two_remainder
#print axioms RKResearch.DIRK11MonomialTerminal.degree_three_remainder
#print axioms RKResearch.DIRK11MonomialTerminal.second_support_deviation
#print axioms RKResearch.DIRK11MonomialTerminal.additional_ghost_power
#print axioms RKResearch.DIRK11MonomialTerminal.five_prefix_pencil
