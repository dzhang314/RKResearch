module

/-! Core-only scalar gates for the equal-width distinct-axis branch. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticWidthRank

universe w

theorem width_at_axis_cleared {R : Type w} [Lean.Grind.CommRing R]
    (h bu bv eu ev : R)
    (ha : 4*h= -bu-bv) (hw : bu^2-4*eu=bv^2-4*ev) :
    bu+2*h= -bv-2*h ∧
      4*((h^2+bu*h+eu)-(h^2+bv*h+ev))=0 := by
  have h0 : 4*h+bu+bv=0 := by grind
  have h1 : 4*(eu-ev)=(bu-bv)*(bu+bv) := by
    calc
      4*(eu-ev) = bu^2-bv^2 := by grind
      _ = (bu-bv)*(bu+bv) := by grind
  constructor
  · grind
  · calc
      4*((h^2+bu*h+eu)-(h^2+bv*h+ev)) =
        4*h*(bu-bv)+4*(eu-ev) := by grind
      _ = (bu-bv)*(4*h+bu+bv) := by rw [h1]; grind
      _ = 0 := by grind

theorem axis_division_no_drop {R : Type w} [Lean.Grind.CommRing R]
    (h hc p q r : R)
    (noZero : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (haxis : h ≠ hc) (hf : p=(h-hc)*q+r) (hp : p=0) (hr : r=0) :
    q=0 := by
  have h0 : (h-hc)*q=0 := by grind
  exact (noZero _ _ h0).resolve_left (fun hi => haxis (by grind))

theorem linear_quadratic_pivot {R : Type w} [Lean.Grind.CommRing R]
    (h bu bv Au Av : R) :
    (Au*(bu+2*h))*Av - Au*(Av*(-bv-2*h)) =
    Au*Av*(4*h+bu+bv) := by
  grind

end RKCert.Research.SDIRKEightArithmeticWidthRank

#print axioms RKCert.Research.SDIRKEightArithmeticWidthRank.width_at_axis_cleared
#print axioms RKCert.Research.SDIRKEightArithmeticWidthRank.axis_division_no_drop
#print axioms RKCert.Research.SDIRKEightArithmeticWidthRank.linear_quadratic_pivot
