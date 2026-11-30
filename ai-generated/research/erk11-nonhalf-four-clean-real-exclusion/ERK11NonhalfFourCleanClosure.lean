module

/-! Denominator-free core of the singular clean reconstruction gate.
The real root enclosures and exact resultants are separate. -/@[expose] public section
namespace RKResearch.ERK11NonhalfFourCleanClosure
open Lean.Grind

theorem singularFirstThird {R : Type} [CommRing R]
    (m0 m1 m2 m3 m4 sigma tau : R)
    (ha : m2-sigma*m1+tau*m0=0)
    (hb : m3-sigma*m2+tau*m1=0)
    (hc : m4-sigma*m3+tau*m2=0)
    (hD : m0*m2-m1^2=0) :
    m0*m3-m1*m2=0 ∧ m1*m3-m2^2=0 ∧ m0*m4-m2^2=0 := by
  have h2 : m2=sigma*m1-tau*m0 := by grind
  have h3 : m3=sigma*m2-tau*m1 := by grind
  have h4 : m4=sigma*m3-tau*m2 := by grind
  have hS : m0*m3-m1*m2=0 := by
    calc
      _ = sigma*(m0*m2-m1^2) := by
        rw [h3]
        have e : m2=sigma*m1-tau*m0 := h2
        grind
      _ = 0 := by rw [hD]; grind
  have hT : m1*m3-m2^2=0 := by
    calc
      _ = tau*(m0*m2-m1^2) := by
        rw [h3]
        have e : m2=sigma*m1-tau*m0 := h2
        grind
      _ = 0 := by rw [hD]; grind
  have hV : m0*m4-m2^2=0 := by
    calc
      _ = sigma*(m0*m3-m1*m2)+tau*(m0*m2-m1^2) := by
        rw [h4]
        have e : m2=sigma*m1-tau*m0 := h2
        grind
      _ = 0 := by rw [hS,hD]; grind
  exact ⟨hS,hT,hV⟩

end RKResearch.ERK11NonhalfFourCleanClosure
#print axioms RKResearch.ERK11NonhalfFourCleanClosure.singularFirstThird
