module

public import Init

@[expose] public section

namespace RKResearch.ERK12.RadauCubicDiagonal

def r : List Int :=
  [6, 1, 1, -6, 2, -5, -1, -2, -2, -6, -5, 2, 5, 0, 5, 0, 4, -2,
   -3, 1, -4, 2, 5, 6, 6, -1, -1, 2, -1, -5, -6, -3, 2, -6, -5, 2,
   3, -4, -2, 0, -2, -5, 4, -2, 6, -4]
def left : List Int :=
  [-5, 5, -4, 6, 0, 0, -6, 4, 0, 5, 4, 6, -4, 3, 5, 0, 3, 4, 6,
   2, -4, -5, 5, -6, 0, -3, 3, 5, 2, 1, 1, -2, 2, 3, -6, -4, -2,
   -3, 2, 0, 0, -5, -4, 4]
def right : List Int :=
  [5, 4, 2, 0, -2, 1, -2, 1, -5, -5, 2, -4, 1, 0, -4, 6, 1, -2,
   -4, 1, 2, -5, 0, -3, -1, -5, -1, -3, -5, 0, -4, -6, -2, 5,
   1, -3, -5, 1, -3, -2, 6, -6, 6, 3, -5]

def coeff (f : List Int) (i : Nat) : Int := (f[i]?).getD 0
def dr : List Int :=
  (List.range 45).map fun i => Int.ofNat (i+1) * coeff r (i+1)
def mulCoeff (f g : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => coeff f j * coeff g (i-j)).sum
def bezoutCoeffs : List Int :=
  (List.range 89).map fun i => (mulCoeff left r i + mulCoeff right dr i) % 13

theorem guarded_degrees :
    r.length = 46 ∧ dr.length = 45 ∧ coeff r 45 % 13 = 9 ∧
    coeff dr 44 % 13 = 2 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem derivative_bezout : bezoutCoeffs = 1 :: List.replicate 88 0 := by decide

theorem exact_cohort_count (n raw honest : Nat)
    (hn : 10 ≤ n) (hr : raw = 2) (hh : 4 ≤ honest)
    (hcap : n+raw+honest ≤ 16) :
    n = 10 ∧ honest = 4 := by omega

theorem true_masks_and_outputs :
    3+2 = 5 ∧ 5+1 = 6 ∧ 3+3 = 6 := by decide

theorem padded_sylvester_size : (3+1)+(4+1) = 8+1 := by decide

end RKResearch.ERK12.RadauCubicDiagonal
