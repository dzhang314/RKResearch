module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenSilentEighthSignedPivot

/-- The ordinary-minus-hole rule reads exactly one nonzero node on the
six-clock polynomial, so the first moment recovers its true clock. -/
theorem paidClockPivot {R : Type*} [CommRing R] [NoZeroDivisors R]
    (b c d J₀ J₁ : R) (hb : b≠0) (hd : d≠0)
    (h₀ : J₀=b*d) (h₁ : J₁=b*c*d) : J₀≠0 ∧ J₁=c*J₀ := by
  exact ⟨by rw [h₀]; exact mul_ne_zero hb hd,
    by linear_combination h₁-c*h₀⟩

/-- Clear the actual penultimate clock from the two signed upper reads.
The identities do not divide by the clock or a weight, and so remain valid
in every residue field even where the reconstruction denominator drops. -/
theorem clearSignedClock {R : Type*} [CommRing R]
    (a b h₄ h₃ m₄ m₅ J₀ J₁ J₂ J₃ c : R)
    (hclock : J₁=c*J₀)
    (hs₂ : a*m₄-h₄*(J₂-c*J₁)=0)
    (hs₁ : (b-c*a)*m₄+a*m₅-h₃*(J₂-c*J₁)-h₄*(J₃-c*J₂)=0) :
    a*m₄*J₀-h₄*(J₂*J₀-J₁^2)=0 ∧
    (b*J₀-a*J₁)*m₄+a*J₀*m₅-h₃*(J₂*J₀-J₁^2)-
        h₄*(J₃*J₀-J₁*J₂)=0 := by
  constructor
  · linear_combination J₀*hs₂+h₄*J₁*hclock
  · linear_combination J₀*hs₁+(-a*m₄+h₃*J₁+h₄*J₂)*hclock

end RKCert.ReviewedNative.SDIRK8HoleSevenSilentEighthSignedPivot
