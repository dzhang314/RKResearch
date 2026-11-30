
module

public import Init.Grind

@[expose] public section

namespace ERK11PairMonic
open Lean.Grind

/-- Cleared repeated-site adjoint cancellation. This leaves all
cancellation hypotheses to the actual physical interpretation. -/
theorem monic_paid {K : Type} [CommRing K]
    (a s ell e n L g0 g1 g2 k0 k1 q0 q1 : K)
    (hL : e*k0-n*k1=L)
    (hQ0 : s*(a*q0)= -g1)
    (hQ1 : s*(a*q1)= -g2)
    (hK0 : (2*s)*q0=ell*k0+g0)
    (hK1 : (2*s)*q1=ell*k1+g1)
    (hG0 : e*g0=n*g1)
    (hG1 : e*g1=(n+1)*g2) :
    a*(ell*L-2*s*q1)=0 := by
  have E0 : ell*k0=(2*s)*q0-g0 := by rw [hK0]; grind
  have E1 : ell*k1=(2*s)*q1-g1 := by rw [hK1]; grind
  have A0 : a*(ell*k0)= -2*g1-a*g0 := by
    calc
      _=2*(s*(a*q0))-a*g0 := by rw [E0]; grind
      _=_ := by rw [hQ0]; grind
  have A1 : a*(ell*k1)= -2*g2-a*g1 := by
    calc
      _=2*(s*(a*q1))-a*g1 := by rw [E1]; grind
      _=_ := by rw [hQ1]; grind
  calc
    a*(ell*L-2*s*q1)=e*(a*(ell*k0))-n*(a*(ell*k1))-2*(s*(a*q1)) := by
      rw [←hL]
      grind
    _=e*(-2*g1-a*g0)-n*(-2*g2-a*g1)+2*g2 := by rw [A0,A1,hQ1]; grind
    _= -2*(e*g1-(n+1)*g2)-a*(e*g0-n*g1) := by grind
    _=0 := by rw [hG0,hG1]; grind

theorem multiplier_cross {K : Type} [CommRing K]
    (a b q1 q2 x y : K) (hX : a*x=b*q1) (hY : a*y=b*q2) :
    b*(q1*y-q2*x)=0 := by
  calc
    _=(b*q1)*y-(b*q2)*x := by grind
    _=(a*x)*y-(a*y)*x := by rw [←hX,←hY]
    _=0 := by grind

#print axioms monic_paid
#print axioms multiplier_cross
end ERK11PairMonic

