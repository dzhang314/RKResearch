module

public import Init

@[expose] public section
namespace RKResearch.ERK12NonalignedThirdRow

open Lean

def gateF {R : Type u} [Grind.CommRing R] (s x z : R) : R :=
  let d := 2-s
  2*d*x^3-2*z*(d+(s-1)*(x-1))-3*d*(1+s)*(x^2-z)+6*d*s*(x-z)

def gateG {R : Type u} [Grind.CommRing R] (s x z : R) : R :=
  let d := 2-s
  2*(x-1)*z-2*d*s*(x-z)-d*(1-s)*(x^2-z)

def coeffF {R : Type u} [Grind.CommRing R] (s x : R) : R :=
  let d := 2-s
  (-2)*(d+(s-1)*(x-1))+3*d*(1+s)-6*d*s

def coeffG {R : Type u} [Grind.CommRing R] (s x : R) : R :=
  let d := 2-s
  2*(x-1)+2*d*s+d*(1-s)

/-- Exact coefficient eliminant of the two paid third-row tests. -/
theorem cubicGate {R : Type u} [Grind.CommRing R] (s x z : R) :
    coeffF s x * gateG s x z - coeffG s x * gateF s x z =
      4*x*(x-s)^2*(s-2)*(x-1) := by
  unfold coeffF coeffG gateF gateG
  grind only

theorem clockZeroGate {R : Type u} [Grind.CommRing R] (s z : R) :
    gateG s 0 z = -s*(s-1)*z := by
  unfold gateG
  grind only

theorem firstClockRepeat {R : Type u} [Grind.CommRing R] (s z : R) :
    gateF s 1 z = (s-2)*(3*s-1)*(z-1) ∧
    gateG s 1 z = -(s-2)*(s+1)*(z-1) := by
  unfold gateF gateG
  constructor <;> grind only

end RKResearch.ERK12NonalignedThirdRow

#print axioms RKResearch.ERK12NonalignedThirdRow.cubicGate
#print axioms RKResearch.ERK12NonalignedThirdRow.clockZeroGate
#print axioms RKResearch.ERK12NonalignedThirdRow.firstClockRepeat
