module

public import Init

/-! Paid polynomial grid and finite arithmetic for the order-nine seven-edge profile. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SevenEdgeProfile
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
def get (v : List Int) (i : Nat) : Int := v[i]?.getD 0
def hor (v : List Int) (g : Int) : Int := v.foldr (fun c p => c+g*p) 0
def step (g : Int) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (i : Nat) => (if i = 0 then 0 else get v (i-1)) - g * get v i
def advance (g : Int) : Nat → List Int → List Int
  | 0, v => v
  | r+1, v => step g (advance g r v)
def mark (g : Int) (r : Nat) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (i : Nat) =>
    (if i = 0 then 0 else 7*(i : Int)*get v (i-1)) - (7*g+(r : Int)*(1-2*g))*get v i
def moment (v : List Int) : Int :=
  (List.range 9).foldl (fun s i => s + get [362880,181440,60480,15120,3024,504,72,9,1] i * get v i) 0
def L : List Int := [1, -72, 2016, -28224, 211680, -846720, 1693440, -1451520, 362880]
def M : List Int := [1, -56, 1176, -11760, 58800, -141120, 141120, -40320]
def P : List Int := [1, -56, 1088, -9184, 33936, -47040, 13440]
def pair (r s : Nat) (g : Int) : Bool :=
  let v := advance g (7-s) (mark g s (advance g (s-r-1) (mark g r (advance g r [1]))))
  moment v == 9*(r : Int)*(7-(s : Int))*hor P g + (7-2*(r : Int))*(7-2*(s : Int))*hor L g
def skip (h j : Nat) : Nat := if j < h then j else j+1
theorem omittedHeights : (List.range 8).all (fun r => (List.range 8).all (fun s =>
    (List.range 8).all (fun h => decide (¬ (0 < r ∧ r < s ∧ s < 7)) ||
      skip h r == r || skip h (s-1) == s))) = true := by decide
theorem tallGrid : (List.range 9).all (fun n => moment (advance n 8 [1]) == hor L n &&
    moment (advance n 7 [1]) == 9*hor M n) = true := by decide
theorem single0 : (List.range 9).all (fun g => moment (advance g 7 (mark g 0 (advance g 0 [1]))) == (7 : Int)*hor L g) = true := by decide
theorem single1 : (List.range 9).all (fun g => moment (advance g 6 (mark g 1 (advance g 1 [1]))) == (5 : Int)*hor L g) = true := by decide
theorem single2 : (List.range 9).all (fun g => moment (advance g 5 (mark g 2 (advance g 2 [1]))) == (3 : Int)*hor L g) = true := by decide
theorem single3 : (List.range 9).all (fun g => moment (advance g 4 (mark g 3 (advance g 3 [1]))) == (1 : Int)*hor L g) = true := by decide
theorem single4 : (List.range 9).all (fun g => moment (advance g 3 (mark g 4 (advance g 4 [1]))) == (-1 : Int)*hor L g) = true := by decide
theorem single5 : (List.range 9).all (fun g => moment (advance g 2 (mark g 5 (advance g 5 [1]))) == (-3 : Int)*hor L g) = true := by decide
theorem single6 : (List.range 9).all (fun g => moment (advance g 1 (mark g 6 (advance g 6 [1]))) == (-5 : Int)*hor L g) = true := by decide
theorem single7 : (List.range 9).all (fun g => moment (advance g 0 (mark g 7 (advance g 7 [1]))) == (-7 : Int)*hor L g) = true := by decide
theorem pair12 : (List.range 9).all (fun g => pair 1 2 g) = true := by decide
theorem pair13 : (List.range 9).all (fun g => pair 1 3 g) = true := by decide
theorem pair14 : (List.range 9).all (fun g => pair 1 4 g) = true := by decide
theorem pair15 : (List.range 9).all (fun g => pair 1 5 g) = true := by decide
theorem pair16 : (List.range 9).all (fun g => pair 1 6 g) = true := by decide
theorem pair23 : (List.range 9).all (fun g => pair 2 3 g) = true := by decide
theorem pair24 : (List.range 9).all (fun g => pair 2 4 g) = true := by decide
theorem pair25 : (List.range 9).all (fun g => pair 2 5 g) = true := by decide
theorem pair26 : (List.range 9).all (fun g => pair 2 6 g) = true := by decide
theorem pair34 : (List.range 9).all (fun g => pair 3 4 g) = true := by decide
theorem pair35 : (List.range 9).all (fun g => pair 3 5 g) = true := by decide
theorem pair36 : (List.range 9).all (fun g => pair 3 6 g) = true := by decide
theorem pair45 : (List.range 9).all (fun g => pair 4 5 g) = true := by decide
theorem pair46 : (List.range 9).all (fun g => pair 4 6 g) = true := by decide
theorem pair56 : (List.range 9).all (fun g => pair 5 6 g) = true := by decide
def cv (a b : List Int) (n : Nat) : Int := (List.range (n+1)).foldl (fun s i => s+get a i*get b (n-i)) 0
def unit (a b u v : List Int) : Bool := (List.range 17).all fun i =>
  ((cv a u i + cv b v i) % 11) == (if i = 0 then 1 else 0)
theorem bezM : unit L M [1, 6, 6] [0, 0, 5, 10] = true := by decide
theorem bezP : unit L P [6, 7, 4, 8, 9, 4] [6, 2, 6, 7, 9, 4, 9, 2] = true := by decide
def homogen (x : Int) : Int := (List.range 9).foldl (fun s i => s+get L i*x^i*(1000 : Int)^(8-i)) 0
theorem eightSignChanges : ([40, 57, 82, 122, 192, 338, 722, 2442] : List Int).all (fun n => decide (homogen n * homogen (n+1) < 0)) = true := by decide
end RKCert.Portable.SDIRK9SevenEdgeProfile
end
