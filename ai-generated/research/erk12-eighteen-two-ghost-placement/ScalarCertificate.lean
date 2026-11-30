module

import Init

namespace RKResearch.ERK12TwoGhostPlacement

-- Integer-scaled moments of the (1-X)-weighted unit interval.
private def dot (a b : List Int) : Int :=
  (a.zipWith (· * ·) b).foldl (· + ·) 0

private def peval (p : List Int) (x : Int) : Int :=
  p.foldr (fun a s => a + x*s) 0

private def jacobi : List Int := [1, -8, 10]

example : (30 : Int)*5 - 10*10 = 50 ∧
    dot jacobi [30,10,5] = 0 ∧ dot jacobi [10,5,3] = 0 := by decide

example : jacobi.zipWith (· - ·) jacobi.reverse = [-9,0,9] ∧
    peval jacobi 1 = 3 ∧ peval jacobi (-1) = 19 := by decide

-- The last coefficient identity is the normalized next dormant gate.
private def deriv (p : List Int) : List Int :=
  ((List.range p.length).zip p).tail.map (fun (j,a) => (Int.ofNat j)*a)

private def add (p q : List Int) : List Int :=
  match p, q with
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

private def mul (p q : List Int) : List Int :=
  p.foldr (fun a s => add (q.map (a * ·)) (0 :: s)) []

private def firstFit10 : List Int := [3,-12,10]
private def nextPrimitive20 : List Int := [0,0,-3,10,-11,4]

example : dot firstFit10 [6,4,3] = 0 ∧ dot firstFit10 [20,15,12] = 0 ∧
    peval firstFit10 1 = 1 ∧ (8 : Int) ≠ 9 := by decide

example :
    deriv nextPrimitive20 = [0,-6,30,-44,20] ∧
    (mul [0, -1, 1] firstFit10).take 5 = [0,-3,15,-22,10] ∧
    (mul [0,0,1,-2,1] [-3,4]).take 6 = nextPrimitive20 := by decide

end RKResearch.ERK12TwoGhostPlacement
