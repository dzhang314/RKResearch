module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FirstTwoDonors

def prime : Int := 193

def roots : List Int := [37, 47, 51, 143, 147, 157]

def legendre (x : Int) : Int :=
  (924*x^6-2772*x^5+3150*x^4-1680*x^3+420*x^2-42*x+1) % prime

def add (a b : List Int) : List Int :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | x :: xs, y :: ys => (x+y) :: add xs ys

def mulLinear (x : Int) (p : List Int) : List Int :=
  add (p.map fun c => -x*c) (0::p)

def monicFactor (xs : List Int) : List Int := xs.foldl (fun p x => mulLinear x p) [1]

def test (x : Int) (selected : List Int) : Int :=
  let denomNumerators : List Int := [30, 20, 15, 12, 10]
  let cs := (monicFactor selected).zip denomNumerators
  ((cs.zipIdx).map (fun (pair,j) => pair.1*pair.2*x^(j+2))).sum % prime

def witnesses : List Int :=
  roots.flatMap (fun x => (roots.filter fun t => t != x).map
    (fun dropRoot => test x (roots.filter fun t => t != x && t != dropRoot)))

theorem splitRoots : roots.all (fun x => legendre x == 0 && x != 0) = true := by decide

theorem exactWitnessCount : witnesses.length = 30 := by decide

theorem allClear : witnesses.all (fun x => x != 0) = true := by decide

theorem paidThirdTap :
    5 + 1 = 6 ∧ 1 + 4 + 6 = 11 := by decide

end RKCert.Research.ERK12.FirstTwoDonors
