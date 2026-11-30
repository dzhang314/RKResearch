module

public import Init

/-! Cleared scalar guards for both nine-label modes. No statement
uses a zero pooled or physical score as a divisor. -/

@[expose] public section
namespace RKCert.ERK10MixedNineRawScalars

open Lean
variable {F : Type} [Grind.CommRing F]
set_option maxHeartbeats 0

/-- If the only surviving positive weighted donor would be at b,
no nonzero score at an ordinary x can provide the three consecutive
terminal moments without any cofactor contribution in this column. -/
theorem secondColumnNoCofactor (w x b a₁ a₂ a₃ : F)
    (split : ∀ r s : F, r*s=0 → r=0 ∨ s=0)
    (hw : w≠0) (hx : x≠0)
    (h₁ : 2*a₁=w*x^2) (h₂ : 3*a₂=w*x^3) (h₃ : 4*a₃=w*x^4)
    (r₂ : a₂=b*a₁) (r₃ : a₃=b*a₂) : False := by
  have q₂ : w*x^2*(2*x-3*b)=0 := by
    calc
      w*x^2*(2*x-3*b)=2*(w*x^3)-3*b*(w*x^2) := by grind only
      _=0 := by rw [← h₂,← h₁,r₂]; grind only
  have q₃ : w*x^3*(3*x-4*b)=0 := by
    calc
      w*x^3*(3*x-4*b)=3*(w*x^4)-4*b*(w*x^3) := by grind only
      _=0 := by rw [← h₃,← h₂,r₃]; grind only
  have hx2 : x^2≠0 := by
    intro h
    have hz : x*x=0 := by grind only
    exact (split _ _ hz).elim hx hx
  have hx3 : x^3≠0 := by
    intro h
    have hz : x^2*x=0 := by grind only
    exact (split _ _ hz).elim hx2 hx
  have hq₂ : 2*x-3*b=0 := by
    rcases split _ _ q₂ with h | h
    · exact False.elim ((split _ _ h).elim hw hx2)
    · exact h
  have hq₃ : 3*x-4*b=0 := by
    rcases split _ _ q₃ with h | h
    · exact False.elim ((split _ _ h).elim hw hx3)
    · exact h
  have qq : x=0 := by
    calc
      x = 3*(3*x-4*b)-4*(2*x-3*b) := by grind only
      _ = 0 := by rw [hq₂,hq₃]; grind only
  exact hx qq

/-- A prior unscored timestamp after the real update may not
be discarded as a literal row: only this receiver's score is forced
when both its grade-two defect and earlier positive nominal read vanish. -/
theorem lateRootScoreZero (x w u q : F)
    (split : ∀ r s : F, r*s=0 → r=0 ∨ s=0)
    (hx : x≠0) (hu : u=0) (hq : q=0) (h : 2*(q-u)=x^2*w) : w=0 := by
  have hx2 : x^2≠0 := by
    intro h2
    have hz : x*x=0 := by grind only
    exact (split _ _ hz).elim hx hx
  have hw : x^2*w=0 := by rw [← h,hu,hq]; grind only
  exact (split _ _ hw).resolve_left hx2

/-- At an ordinary repeated b row, matching the actual two defect
reads of its first b row forces the early b tap product to vanish. -/
theorem repeatedSecondTap (a b h u dA dB : F)
    (h₀ : dA+dB=h*u) (h₁ : a*dA+b*dB=a*(h*u)) :
    (b-a)*dB=0 := by
  calc
    (b-a)*dB=(a*dA+b*dB)-a*(dA+dB) := by grind only
    _=0 := by rw [h₀,h₁]; grind only

/-- Same-color nominal/defect ratios agree after the second raw
anchor; the conclusion is fraction-cleared even if one score is zero. -/
theorem repeatedSecondRatio (a b h u v w t : F)
    (h₀ : 4*(h*u)= -a*(2*u+b^2*w))
    (h₁ : 4*(h*v)= -a*(2*v+b^2*t)) :
    a*b^2*(u*t-v*w)=0 := by
  calc
    a*b^2*(u*t-v*w) =
      v*(-a*(2*u+b^2*w))-u*(-a*(2*v+b^2*t)) := by grind only
    _=0 := by rw [← h₀,← h₁]; grind only

end RKCert.ERK10MixedNineRawScalars

#print axioms RKCert.ERK10MixedNineRawScalars.secondColumnNoCofactor
#print axioms RKCert.ERK10MixedNineRawScalars.lateRootScoreZero
#print axioms RKCert.ERK10MixedNineRawScalars.repeatedSecondTap
#print axioms RKCert.ERK10MixedNineRawScalars.repeatedSecondRatio
