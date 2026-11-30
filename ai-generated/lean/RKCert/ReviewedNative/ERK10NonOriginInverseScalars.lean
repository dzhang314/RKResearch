module

public import Init

/-! Scalar arithmetic for the inverse affine-cofactor chart.  No Runge--Kutta
bridge or claims about rational points of the full chart are imported here. -/

@[expose] public section

namespace RKCert.ReviewedNative.ERK10NonOriginInverseScalars

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private def binaryCoefficient (e o k : Nat) : Nat :=
  if e ≤ k then binom o (k - e) % 2 else 0

/-- Multiplicities of roots 0, 1 and infinity surviving the three Jacobi
coefficient relations over the two-element residue field. -/
theorem binaryMultiplicity :
    ∀ e o i : Fin 6, e.val + o.val + i.val = 5 →
      binaryCoefficient e.val o.val 2 = 0 →
      binaryCoefficient e.val o.val 4 = binaryCoefficient e.val o.val 0 →
      (binaryCoefficient e.val o.val 1 +
         binaryCoefficient e.val o.val 3 +
         binaryCoefficient e.val o.val 5) % 2 = 0 →
      (e.val = 3 ∧ o.val = 2 ∧ i.val = 0) ∨
      (e.val = 1 ∧ o.val = 4 ∧ i.val = 0) ∨
      (e.val = 1 ∧ o.val = 2 ∧ i.val = 2) ∨
      (e.val = 0 ∧ o.val = 5 ∧ i.val = 0) ∨
      (e.val = 0 ∧ o.val = 4 ∧ i.val = 1) := by decide +kernel

private def gate8 (a₀ a₁ a₂ a₃ a₄ a₅ : Int) : Prop :=
  (a₂ + 14*a₀) % 8 = 0 ∧ (a₄ - 21*a₀) % 8 = 0 ∧
    (21*a₁ + 9*a₃ + 5*a₅) % 8 = 0

private instance (a₀ a₁ a₂ a₃ a₄ a₅ : Int) :
    Decidable (gate8 a₀ a₁ a₂ a₃ a₄ a₅) := by unfold gate8; infer_instance

/-- Three finite even and two finite odd clock factors, modulo eight. -/
theorem threeEvenTwoOdd :
    ∀ u x y : Fin 4, ∀ v : Fin 2,
      let s : Int := 2*u.val
      let p : Int := 4*v.val
      let t : Int := 2*(x.val + y.val + 1)
      let q : Int := (2*x.val+1)*(2*y.val+1)
      ¬ gate8 0 (p*q) (-p*t-s*q) (p+s*t+q) (-s-t) 1 := by decide +kernel

/-- One finite even, two finite odd and two infinity-class factors, modulo eight. -/
theorem oneEvenTwoOddTwoInfinite :
    ∀ e t x y : Fin 4, ∀ v : Fin 2,
      let E : Int := 2*e.val
      let T : Int := 2*t.val
      let Q : Int := 4*v.val
      let S : Int := 2*(x.val+y.val+1)
      let P : Int := (2*x.val+1)*(2*y.val+1)
      ¬ gate8 (-E*P) (P+E*S+T*E*P) (-E-S-T*(P+E*S)-Q*E*P)
          (1+T*(E+S)+Q*(P+E*S)) (-T-Q*(E+S)) Q := by decide +kernel

/-- Divisibility by 16 of the value at 1 and by 8 of the derivative at 1,
after the displayed exact coefficient substitutions. -/
theorem fourOddSameEndpointParity :
    ∀ a₀ a₃ a₅ : Fin 4,
      (42*a₀.val+3*a₃.val+4*a₅.val) % 4 = 0 →
      (588*a₀.val+27*a₃.val+50*a₅.val) % 4 = 0 →
      a₀.val % 2 = a₅.val % 2 := by decide +kernel

/-- Evaluating at both -1 and 1 is stronger when all five factors are odd. -/
theorem fiveOddEvenConstant :
    ∀ a₀ a₃ a₅ : Fin 8,
      (42*(a₀.val : Int)+3*a₃.val+4*a₅.val) % 8 = 0 →
      (42*(a₀.val : Int)-3*a₃.val-4*a₅.val) % 8 = 0 →
      a₀.val % 2 = 0 := by decide +kernel

private def projective13 (i : Fin 14) : Int × Int :=
  if i.val = 13 then (1, 0) else (i.val, 1)

private def p3H (a b x y : Int) : Int :=
  a^3*b^2*y^3 + (a^2*b^3-14*a^3*b^2)*x*y^2 +
    (-9*a*b^4+126*a^2*b^3-504*a^3*b^2+840*a^4*b-420*a^5)*x^2*y +
    (6*b^5-84*a*b^4+336*a^2*b^3-504*a^3*b^2+210*a^4*b)*x^3

private def vH (a b x y : Int) : Int :=
  (75*a^3-108*a^2*b+45*a*b^2-5*b^3)*y^3 -
    3*(175*a^3-244*a^2*b+97*a*b^2-10*b^3)*x*y^2 +
    3*(350*a^3-476*a^2*b+183*a*b^2-18*b^3)*x^2*y -
    15*(42*a^3-56*a^2*b+21*a*b^2-2*b^3)*x^3

/-- No common reduced root, allowing either rational coordinate to have a pole. -/
theorem noTerminalAndFirstTailRoot13 :
    ∀ c f : Fin 14,
      let (a,b) := projective13 c
      let (x,y) := projective13 f
      ¬ (p3H a b x y % 13 = 0 ∧ vH a b x y % 13 = 0) := by decide +kernel

/-- At every projective mod-two point, the terminal cubic has nonzero constant. -/
theorem terminalConstantNonzero2 :
    ∀ a b : Fin 2, a.val ≠ 0 ∨ b.val ≠ 0 →
      vH a.val b.val 0 1 % 2 ≠ 0 := by decide +kernel

/-- The leading terminal coefficient is nonzero at every projective mod-17 point. -/
theorem terminalLeadingNonzero17 :
    ∀ i : Fin 18,
      let (a,b) : Int × Int := if i.val = 17 then (1,0) else (i.val,1)
      (42*a^3-56*a^2*b+21*a*b^2-2*b^3) % 17 ≠ 0 := by decide +kernel

#print axioms terminalLeadingNonzero17
#print axioms binaryMultiplicity
#print axioms threeEvenTwoOdd
#print axioms oneEvenTwoOddTwoInfinite
#print axioms fourOddSameEndpointParity
#print axioms fiveOddEvenConstant
#print axioms noTerminalAndFirstTailRoot13
#print axioms terminalConstantNonzero2

end RKCert.ReviewedNative.ERK10NonOriginInverseScalars
