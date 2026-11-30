module

public import Init

@[expose] public section

/- Fixed scalar replay only. No tableau model or Mathlib assumptions. -/
namespace ERK12TwoPairMiddle

def D : List Int := [-1, 20, -120, 300, -330, 132]

def coeff (p : List Int) (k : Nat) : Int := p[k]?.getD 0

def omitted (k : Nat) : Int :=
  ((List.range 5).map fun i =>
    if i ≤ k then (60 / (Int.ofNat i + 2)) * coeff D (k - i + i + 1)
    else 0).foldr (fun a acc => a + acc) 0

theorem omitted_coefficients :
    (List.range 5).map omitted = [600, -6000, 19500, -25410, 11484] := by
  decide

def peval (p : List Int) (x : Int) : Int :=
  p.foldr (fun a r => a + x * r) 0

def roots : List Int := [52, 81, 91, 101, 130]

theorem mod181_split :
    (((List.range 181).map Int.ofNat).filter (fun x => peval D x % 181 == 0))
      = roots := by
  decide

theorem mod181_guards :
    (roots.map (fun x => (x % 181 != 0) &&
      (peval ((List.range 5).map omitted) x % 181 != 0) &&
      (peval D ((x + 91) % 181) % 181 != 0))) =
         [true, true, true, true, true] ∧
    (coeff D 5 % 181 != 0) = true ∧ ((60 : Int) % 181 != 0) = true := by
  decide

end ERK12TwoPairMiddle

