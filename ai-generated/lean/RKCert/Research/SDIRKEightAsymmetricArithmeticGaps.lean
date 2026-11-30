module

/-! Core-only symbolic equations for the actual two-ended arithmetic-gap charts. -/@[expose] public section
namespace RKCert.Research.SDIRKEightAsymmetricArithmeticGaps

universe w

theorem reflection_twice {R : Type w} [Lean.Grind.CommRing R] (l j f fr t tr : R)
    (h0 : fr = l*f-j*t+j*l*tr) (h1 : f = l*fr-j*tr+j*l*t) :
    (1-l^2)*(f+j*tr)=0 := by
  calc
    (1-l^2)*(f+j*tr) =
        (f-(l*fr-j*tr+j*l*t))+l*(fr-(l*f-j*t+j*l*tr)) := by grind
    _ = 0 := by grind

theorem plus_odd_cleared {R : Type w} [Lean.Grind.CommRing R] (j f t : R)
    (hf : -f=f-j*t+j*(-t)) : 2*(f-j*t)=0 := by
  calc
    2*(f-j*t) = (f-j*t+j*(-t))-(-f) := by grind
    _ = 0 := by grind

theorem minus_even_cleared {R : Type w} [Lean.Grind.CommRing R] (j f t : R)
    (hf : f=-f-j*t-j*t) : 2*(f+j*t)=0 := by
  calc
    2*(f+j*t) = f-(-f-j*t-j*t) := by grind
    _ = 0 := by grind

def kappa {R : Type w} [Lean.Grind.CommRing R] (u : R) : R := 1+2*u-u^2

theorem equal_second_product {R : Type w} [Lean.Grind.CommRing R] (u v : R)
    (h : kappa u=kappa v) : (u-v)*(2-u-v)=0 := by
  calc
    (u-v)*(2-u-v) = kappa u-kappa v := by unfold kappa; grind
    _ = 0 := by grind

theorem opposite_second_circle {R : Type w} [Lean.Grind.CommRing R] (u v : R)
    (h : kappa u+kappa v=0) : (u-1)^2+(v-1)^2=4 := by
  calc
    (u-1)^2+(v-1)^2 = 4-(kappa u+kappa v) := by unfold kappa; grind
    _ = 4 := by grind

theorem conic_denominator_clear {R : Type w} [Lean.Grind.CommRing R] (x y t : R)
    (hc : x^2+y^2=4) (hl : t*(x+2)=y) :
    (x+2)*((x+2)*(1+t^2)-4)=0 := by
  calc
    (x+2)*((x+2)*(1+t^2)-4) =
      (x^2+y^2-4)+(t*(x+2)-y)*(t*(x+2)+y) := by grind
    _ = 0 := by grind

theorem conic_numerators {R : Type w} [Lean.Grind.CommRing R] (x y t : R)
    (hd : (x+2)*(1+t^2)=4) (hl : t*(x+2)=y) :
    (1+x)*(1+t^2)=3-t^2 ∧ (1+y)*(1+t^2)=1+t^2+4*t := by
  constructor
  · calc
      (1+x)*(1+t^2) = (x+2)*(1+t^2)-(1+t^2) := by grind
      _ = 3-t^2 := by grind
  · calc
      (1+y)*(1+t^2) = 1+t^2+t*((x+2)*(1+t^2)) := by
        rw [← hl]
        grind
      _ = 1+t^2+4*t := by grind

/-- The domain cancellation hypothesis is explicit, so no field structure is hidden. -/
theorem scale_or_negated_fit {R : Type w} [Lean.Grind.CommRing R] (l j f fr t tr : R)
    (noZero : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (h0 : fr=l*f-j*t+j*l*tr) (h1 : f=l*fr-j*tr+j*l*t) :
    l=1 ∨ l=(-1) ∨ f= -j*tr := by
  rcases noZero _ _ (reflection_twice l j f fr t tr h0 h1) with hz | hz
  · have hs : (l-1)*(l+1)=0 := by grind
    rcases noZero _ _ hs with hp | hm
    · exact Or.inl (by grind)
    · exact Or.inr (Or.inl (by grind))
  · exact Or.inr (Or.inr (by grind))

theorem even_fit_product {R : Type w} [Lean.Grind.CommRing R]
    (t0 t1 t2 x : R) :
    (t0+t1*x+t2*x^2)*(t0-t1*x+t2*x^2) =
    t0^2 + (2*t0*t2-t1^2)*x^2 + t2^2*x^4 := by
  grind

/-- The scalar even-quartic root gate, applied to distinct squared clocks. -/
theorem quadratic_three_reads {R : Type w} [Lean.Grind.CommRing R]
    (c0 c1 c2 x y z : R)
    (noZero : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : c0+c1*x+c2*x^2=0) (hy : c0+c1*y+c2*y^2=0)
    (hz : c0+c1*z+c2*z^2=0) : c0=0 ∧ c1=0 ∧ c2=0 := by
  have a : (x-y)*(c1+c2*(x+y))=0 := by
    calc
      (x-y)*(c1+c2*(x+y)) = (c0+c1*x+c2*x^2)-(c0+c1*y+c2*y^2) := by grind
      _ = 0 := by grind
  have b : (x-z)*(c1+c2*(x+z))=0 := by
    calc
      (x-z)*(c1+c2*(x+z)) = (c0+c1*x+c2*x^2)-(c0+c1*z+c2*z^2) := by grind
      _ = 0 := by grind
  have aa : c1+c2*(x+y)=0 :=
    (noZero _ _ a).resolve_left (fun e => hxy (by grind))
  have bb : c1+c2*(x+z)=0 :=
    (noZero _ _ b).resolve_left (fun e => hxz (by grind))
  have c : c2*(y-z)=0 := by
    calc
      c2*(y-z) = (c1+c2*(x+y))-(c1+c2*(x+z)) := by grind
      _ = 0 := by grind
  have hc2 : c2=0 := (noZero _ _ c).resolve_right (fun e => hyz (by grind))
  have hc1 : c1=0 := by grind
  exact ⟨by grind, hc1, hc2⟩

theorem square_sign_cases {R : Type w} [Lean.Grind.CommRing R] (a b : R)
    (noZero : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (h : a^2=b^2) : a=b ∨ a+b=0 := by
  have hz : (a-b)*(a+b)=0 := by
    calc
      (a-b)*(a+b) = a^2-b^2 := by grind
      _ = 0 := by grind
  rcases noZero _ _ hz with he | he
  · exact Or.inl (by grind)
  · exact Or.inr he

end RKCert.Research.SDIRKEightAsymmetricArithmeticGaps

#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.reflection_twice
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.plus_odd_cleared
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.minus_even_cleared
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.equal_second_product
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.opposite_second_circle
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.conic_denominator_clear
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.conic_numerators

#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.scale_or_negated_fit
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.even_fit_product
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.quadratic_three_reads
#print axioms RKCert.Research.SDIRKEightAsymmetricArithmeticGaps.square_sign_cases
