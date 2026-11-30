module

import Init

namespace RKResearch.ERK12OriginTwoGhost

private def d : List Int := [-6,105,-560,1260,-1260,462]

private def peval (p : List Int) (x : Int) : Int :=
  p.foldr (fun c s => c + x*s) 0

private def momentNumerator (j : Nat) : Int :=
  ((List.range d.length).zip d).foldl
    (fun s (i, a) => s + a * Int.ofNat (27720 / (i+j+2))) 0

example :
    (List.range 5).map momentNumerator = [0,0,0,0,0] ∧
    peval d 0 = -6 ∧ peval d 1 = 1 := by decide

private def roots : List Int := [196,419,1015,1163,1406]

example :
    ((List.range 39).drop 2).all (fun i => 1489 % i != 0) = true ∧
    roots.Nodup ∧ roots.length = 5 ∧
    roots.all (fun z => peval d z % 1489 == 0) = true ∧
    (462 : Int) % 1489 ≠ 0 ∧ (12 : Int) * 1365 % 1489 = 1 := by decide

private def gate (a b z : Int) : Int :=
  ((z*z) * (3*z*z - 4*(a+b)*z + 6*a*b) * 1365) % 1489

private def tests : List Int :=
  roots.foldr (fun a acc =>
    roots.foldr (fun b acc' =>
      if a < b then
        roots.foldr (fun z acc'' =>
          if z ≠ a ∧ z ≠ b then gate a b z :: acc'' else acc'') acc'
      else acc') acc) []

example :
    tests.length = 30 ∧ tests.all (· != 0) = true ∧
    tests.foldl (fun total z => (total*z) % 1489) 1 = 908 := by decide

end RKResearch.ERK12OriginTwoGhost
