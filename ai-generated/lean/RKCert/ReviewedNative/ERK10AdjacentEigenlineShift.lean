module

public import Init

/-! The chronological row subtraction and the surviving scalar output profile.
No unproved tableau ranks are encoded here. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentEigenlineShift
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K]

/-- Subtracting a multiple of the actual j-th row remains strictly
lower when the multiplier vanishes at all stages before j. -/
theorem strictUpdate (A : Nat → Nat → K) (d : Nat → K) (j : Nat)
    (hA : ∀ i k, i≤k → A i k=0) (hd : ∀ i, i<j → d i=0)
    (i k : Nat) (hik : i≤k) : A i k-d i*A j k=0 := by
  rw [hA i k hik]
  by_cases h : i<j
  · rw [hd i h]; grind only
  · have h' : j≤k := by omega
    rw [hA j k h']; grind only

/-- Numerical shift of an actual degree-five output with one isolated
eigenline error; there is no grade increase in the residual error. -/
theorem shiftOutput (l si sj p alpha e f fj ai aj : K)
    (h : si=l*sj) (hi : ai=f+alpha*si+p*e) (hj : aj=fj+alpha*sj) :
    ai-l*aj=f-l*fj+p*e := by rw [hi,hj,h]; grind only

/-- At a clock equal to the carrier clock even the zero correction
amplitude is valid; this calculation never divides by 1-l. -/
theorem sameClock (x l : K) (k : Nat) :
    x^k-l*x^k=(1-l)*x^k := by grind only

end RKResearch.ERK10AdjacentEigenlineShift
#print axioms RKResearch.ERK10AdjacentEigenlineShift.strictUpdate
#print axioms RKResearch.ERK10AdjacentEigenlineShift.shiftOutput
#print axioms RKResearch.ERK10AdjacentEigenlineShift.sameClock
