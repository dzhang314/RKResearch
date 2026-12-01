module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LiteralRadauKernel

def p : List Int :=
  [6250, -125000, 662500, 960000, -23770125, 109264140, -264053577,
   386806245, -355395810, 200595780, -63624330, 8674974]
def q : List Int :=
  [0, -43750, 1400000, -15347500, 86982000, -293081565, 625251192,
   -866173770, 776381760, -433755630, 137047680, -18661104]
def left : List Int := [4, 0, 2, -6, -1, 0, 2, -1, -3, -1, 4]
def right : List Int := [-4, -4, -6, 4, 1, 1, 1, 0, -6, 0, -6]

def coefficient (f : List Int) (i : Nat) : Int := (f[i]?).getD 0
def mulCoeff (f g : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => coefficient f j * coefficient g (i-j)).sum

def bezoutCoeffs : List Int :=
  (List.range 22).map fun i => (mulCoeff left p i + mulCoeff right q i) % 13

theorem degree_guard : p.length = 12 ∧ q.length = 12 ∧
    coefficient p 11 % 13 = 9 ∧ coefficient q 11 % 13 = 6 := by decide
theorem modular_certificate :
    bezoutCoeffs = 1 :: List.replicate 21 0 := by decide

def hilbertInv : List (List Int) :=
  [[882, -11760, 52920, -105840, 97020, -33264],
   [-11760, 176400, -846720, 1764000, -1663200, 582120],
   [52920, -846720, 4233600, -9072000, 8731800, -3104640],
   [-105840, 1764000, -9072000, 19845000, -19404000, 6985440],
   [97020, -1663200, 8731800, -19404000, 19209960, -6985440],
   [-33264, 582120, -3104640, 6985440, -6985440, 2561328]]

def invEntry (i j : Nat) : Int := coefficient ((hilbertInv[i]?).getD []) j
def scaledHilbertTimesInverse : List Int :=
  (List.range 36).map fun m =>
    ((List.range 6).map fun k =>
      (27720 / Int.ofNat (m / 6 + k + 2)) * invEntry k (m % 6)).sum

theorem exact_hilbert_inverse :
    scaledHilbertTimesInverse =
      (List.range 36).map (fun m => if m / 6 = m % 6 then 27720 else 0) := by decide

theorem paid_cap : (6 + 5 = 11) ∧ (5 + 6 = 11) ∧ (3 + 8 = 11) := by decide
theorem literal_refund (r m : Nat) (hr : r ≤ 5) (hm : m ≤ 5 - r) :
    (12 - m) - (5 - r - m) - 1 = 6 + r := by omega
theorem literal_cut (r q : Nat) (hr : r ≤ 5) (hq : q ≤ 13) (h : 13-q ≤ 5-r) :
    8+r ≤ q := by omega

theorem dense_no_skip (m q : Nat) (hq : q + m = 13)
    (hm : m ≤ 5) (hdense : 5 ≤ 5 - m) : m = 0 ∧ q = 13 := by omega

end RKResearch.ERK12.LiteralRadauKernel
