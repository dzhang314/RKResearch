module

public import Init

@[expose] public section
namespace RKResearch.ERK12TwoMeasure

/-- With two consecutive equal clocks on the complete four-edge
path, a fixed scalar multiplier cannot make both adjacent
coefficient reads zero. -/
theorem equalClockDebit (m gap product z₀ z₁ : Int)
    (first : z₀ = m + gap - product)
    (second : z₁ = m + gap - 1 - product)
    (zero₀ : z₀ = 0) (zero₁ : z₁ = 0) : False := by omega

/-- Projection deletes old physical 18; the paid four-edge suffix
starts at 13, so at most four stages follow a last raw in it. -/
theorem projectedSuffix (g : Nat) (hg : 13 ≤ g) :
    17 - g ≤ 4 ∧ 17 - 13 + 1 = 5 := by omega

theorem twoOutputGrade (j : Nat) (hj : j ≤ 4) :
    6 + j ≤ 10 := by omega

#print axioms equalClockDebit
#print axioms projectedSuffix
#print axioms twoOutputGrade

end RKResearch.ERK12TwoMeasure
