module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantActiveFifth

open Lean.Grind

variable {R : Type} [CommRing R]

def m (σ : R) : Nat → R
  | 0 => (2-σ)*(3-σ)*(4-σ)*(5-σ)*(6-σ)*(7-σ)
  | 1 => 2*(3-σ)*(4-σ)*(5-σ)*(6-σ)*(7-σ)
  | 2 => 6*(4-σ)*(5-σ)*(6-σ)*(7-σ)
  | 3 => 24*(5-σ)*(6-σ)*(7-σ)
  | 4 => 120*(6-σ)*(7-σ)
  | 5 => 720*(7-σ)
  | _+6 => 5040

def n (σ : R) (j : Nat) : R := m σ (j+1)-m σ j

def d (σ : R) : R := (σ-7)*(σ-6)*(σ-5)
def q0 (_ : R) : R := 24
def q1 (σ : R) : R := 36*(σ-5)
def q2 (σ : R) : R := 12*(σ-6)*(σ-5)

def Q (σ z : R) : R := q0 σ + q1 σ*z + q2 σ*z*z + d σ*z*z*z
def U (σ z : R) : R :=
  30*q0 σ*z + 20*q1 σ*z*z + 15*q2 σ*z*z*z + 12*d σ*z*z*z*z
def F (σ z : R) : R := 6+6*(σ-4)*z+(σ-4)*(σ-5)*z*z
def E12 (σ : R) : R := -σ*(σ-7)*(σ-2)*(σ-1)

theorem actualPrimitiveReduction (σ z : R) :
    (σ-7)*U σ z+144*F σ z=12*((σ-7)*z+3)*Q σ z := by
  simp only [U, F, Q, q0, q1, q2, d]
  grind only

theorem actualEndpointPrimitive (σ : R) : (σ-7)*U σ 1 = -12*E12 σ := by
  simp only [U, q0, q1, q2, d, E12]
  grind only

theorem cubicNull0 (σ : R) :
    q0 σ*n σ 0+q1 σ*n σ 1+q2 σ*n σ 2+d σ*n σ 3 = 0 := by
  simp only [q0, q1, q2, d, n, m]
  grind only

theorem cubicNull1 (σ : R) :
    q0 σ*n σ 1+q1 σ*n σ 2+q2 σ*n σ 3+d σ*n σ 4 = 0 := by
  simp only [q0, q1, q2, d, n, m]
  grind only

theorem cubicNull2 (σ : R) :
    q0 σ*n σ 2+q1 σ*n σ 3+q2 σ*n σ 4+d σ*n σ 5 = 0 := by
  simp only [q0, q1, q2, d, n, m]
  grind only

theorem hankelDeterminant (σ : R) :
    n σ 0*(n σ 2*n σ 4-n σ 3*n σ 3)
      - n σ 1*(n σ 1*n σ 4-n σ 2*n σ 3)
      + n σ 2*(n σ 1*n σ 3-n σ 2*n σ 2)
    = -24*σ^3*(σ-7)^3*(σ-6)^2*(σ-5)*(σ-2)*(σ-1)^2 := by
  simp only [n, m]
  grind only

theorem thirdParameter (z : R) : Q 3 z = -24*(z-1)^3 := by
  simp only [Q, q0, q1, q2, d]
  grind only

theorem fourthParameter (z : R) : Q 4 z = -6*(z-2)*(z*z-2*z+2) := by
  simp only [Q, q0, q1, q2, d]
  grind only

end RKResearch.DIRK14.M5InvariantActiveFifth

#print axioms RKResearch.DIRK14.M5InvariantActiveFifth.actualPrimitiveReduction
#print axioms RKResearch.DIRK14.M5InvariantActiveFifth.actualEndpointPrimitive
#print axioms RKResearch.DIRK14.M5InvariantActiveFifth.cubicNull2
#print axioms RKResearch.DIRK14.M5InvariantActiveFifth.hankelDeterminant
#print axioms RKResearch.DIRK14.M5InvariantActiveFifth.fourthParameter
