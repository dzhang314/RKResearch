module

/-! Core-only cleared gates for proportional literal front and rear residual fits. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticProportionalRank

universe w

theorem monic_reciprocal_shape {R : Type w} [Lean.Grind.CommRing R]
    (h bu bv eu ev : R)
    (hlin : bu+2*h= -bv-2*h)
    (hcon : h^2+bu*h+eu=h^2+bv*h+ev) :
    4*h= -bu-bv ∧ bu^2-4*eu=bv^2-4*ev := by
  have hh : bu+bv+4*h=0 := by grind
  have he : eu-ev=h*(bv-bu) := by grind
  constructor
  · grind
  · have hc : (bu^2-4*eu)-(bv^2-4*ev)=0 := by
      calc
        (bu^2-4*eu)-(bv^2-4*ev) = (bu-bv)*(bu+bv)-4*(eu-ev) := by grind
        _ = (bu-bv)*(bu+bv+4*h) := by rw [he]; grind
        _ = 0 := by grind
    grind

theorem reciprocal_linear_numerator {R : Type w} [Lean.Grind.CommRing R] (u : R) :
    -(-2+u+4*u^2-u^3)-u*(u-1)^2= -2*(u^2+u-1) := by
  grind

def xiPoly {R : Type w} [Lean.Grind.CommRing R] (r : R) : R :=
  r^4+6*r^3+13*r^2+14*r+10

theorem reciprocal_discriminant_clear {R : Type w} [Lean.Grind.CommRing R] (r : R) :
    (r-1)*(-2*(r^2+3*r+1))^2 + 4*(2*r^3+6*r^2+r-1)
      = 4*(r-1)*xiPoly r+32 := by
  unfold xiPoly
  grind

theorem symmetric_reciprocal_curve {R : Type w} [Lean.Grind.CommRing R] (r s : R) :
    (r-1)*(s-1)*(xiPoly r-xiPoly s)+8*(s-r) =
    (r-s)*((r*s-r-s+1) *
      ((r+s)^3+6*(r+s)^2+13*(r+s)+14-(2*(r+s)+6)*(r*s))-8) := by
  unfold xiPoly
  grind

theorem quotient_scale_clear {R : Type w} [Lean.Grind.CommRing R]
    (l n d c t0 t2 f0 f2 y0 y2 : R)
    (hl : d*l=n) (h0 : y0=l*f0+c*t0) (h2 : y2=l*f2+c*t2) :
    d*(t2*y0-y2*t0)-n*(t2*f0-f2*t0)=0 := by
  rw [h0,h2,← hl]
  grind

end RKCert.Research.SDIRKEightArithmeticProportionalRank

#print axioms RKCert.Research.SDIRKEightArithmeticProportionalRank.monic_reciprocal_shape
#print axioms RKCert.Research.SDIRKEightArithmeticProportionalRank.reciprocal_linear_numerator
#print axioms RKCert.Research.SDIRKEightArithmeticProportionalRank.reciprocal_discriminant_clear
#print axioms RKCert.Research.SDIRKEightArithmeticProportionalRank.symmetric_reciprocal_curve
#print axioms RKCert.Research.SDIRKEightArithmeticProportionalRank.quotient_scale_clear
