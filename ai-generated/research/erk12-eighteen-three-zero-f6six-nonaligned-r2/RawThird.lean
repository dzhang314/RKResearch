module

public import Init

@[expose] public section

namespace RKResearch.ERK12NonalignedRawThird

open Lean

def rawF {R : Type u} [Grind.CommRing R] (s x : R) : R :=
  let d := 2-s
  (-2)*(d+(s-1)*(x-1))+3*d*(1+s)-6*d*s

def rawG {R : Type u} [Grind.CommRing R] (s x : R) : R :=
  let d := 2-s
  2*(x-1)+2*d*s+d*(1-s)

theorem rawGateCoefficients {R : Type u} [Grind.CommRing R] (s x : R) :
    rawF s x = 3*s^2-5*s-2*(s-1)*x ∧ rawG s x = 2*x+s-s^2 := by
  unfold rawF rawG
  constructor <;> grind only

theorem rawProjection {R : Type u} [Grind.CommRing R] (s x : R) :
    rawF s x+(s-1)*rawG s x = -s*(s-2)*(s-3) := by
  unfold rawF rawG
  grind only

theorem rawExceptionalClock {R : Type u} [Grind.CommRing R] (x : R) :
    rawG 3 x = 2*(x-3) := by
  unfold rawG
  grind only

theorem maskCensus (contrasts exterior : Nat)
    (hl : 1 ≤ contrasts) (hu : contrasts ≤ 2)
    (h : 3 + contrasts + exterior = 18) :
    (contrasts = 1 ∧ exterior = 14) ∨
    (contrasts = 2 ∧ exterior = 13) := by omega

theorem markerBudget (early late : Nat) (h : early + 1 + late = 13)
    (hl : late ≤ 1) : 10 ≤ early - 1 := by omega

end RKResearch.ERK12NonalignedRawThird

#print axioms RKResearch.ERK12NonalignedRawThird.rawGateCoefficients
#print axioms RKResearch.ERK12NonalignedRawThird.rawProjection
#print axioms RKResearch.ERK12NonalignedRawThird.rawExceptionalClock
#print axioms RKResearch.ERK12NonalignedRawThird.maskCensus
#print axioms RKResearch.ERK12NonalignedRawThird.markerBudget
