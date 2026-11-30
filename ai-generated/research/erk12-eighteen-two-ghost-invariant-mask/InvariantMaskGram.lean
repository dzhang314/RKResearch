module

import Init

namespace RKResearch.ERK12TwoGhostInvariantMask

private abbrev Coeff := Nat → Int
private def f (xs : List Int) : Coeff := fun k => (xs[k]?).getD 0
private def add (p q : Coeff) : Coeff := fun k => p k + q k
private def sub (p q : Coeff) : Coeff := fun k => p k - q k
private def scale (a : Int) (p : Coeff) : Coeff := fun k => a * p k
private def mul (p q : Coeff) : Coeff :=
  fun k => (List.range (k+1)).foldl (fun s i => s + p i * q (k-i)) 0

private def det (a b c d e f g h i : Coeff) : Coeff :=
  add (sub (mul a (sub (mul e i) (mul f h)))
           (mul b (sub (mul d i) (mul f g))))
      (mul c (sub (mul d h) (mul e g)))

private def quartic : Coeff := f [36,-200,435,-420,150]
private def clearedMoments : Coeff :=
  det (f [0,0,30]) (f [0,0,0,20]) (f [0,0,0,0,15])
      (f [20,-30]) (f [15,-20]) (f [12,-15])
      (f [15,-20]) (f [12,-15]) (f [10,-12])

-- Each row of primitive values is multiplied by 60.
example : (List.range 7).map clearedMoments =
    (List.range 7).map (scale 5 (mul (f [0,0,1]) quartic)) := by decide

private def squares : Coeff :=
  let z := f [-7,10]
  let a := sub (mul z z) (f [5])
  let d := sub (scale 9 z) (f [13])
  add (add (scale 27 (mul a a)) (scale 2 (mul d d))) (f [976])

example : (List.range 5).map squares =
    (List.range 5).map (scale 1800 quartic) := by decide

private def basis : List (List Int) := [[1], [-2,3], [3,-12,10]]
private def gram60 (p q : List Int) : Int :=
  ((List.range p.length).zip p).foldl
    (fun outer (i,a) =>
      outer + ((List.range q.length).zip q).foldl
        (fun inner (j,b) => inner + a*b*Int.ofNat (60 / (i+j+2))) 0) 0

example : basis.map (fun p => basis.map (gram60 p)) =
    [[30,0,0],[0,15,0],[0,0,10]] := by decide

private def lobatto : List Int := [-1, 20, -120, 300, -330, 132]
private def scaledValue (p q : Int) : Int :=
  ((List.range 6).zip lobatto).foldl
    (fun s (i,d) => s + d*p^i*q^(5-i)) 0

example : scaledValue 3 4 = -28 ∧ scaledValue 4 3 = 8925 := by decide

end RKResearch.ERK12TwoGhostInvariantMask

