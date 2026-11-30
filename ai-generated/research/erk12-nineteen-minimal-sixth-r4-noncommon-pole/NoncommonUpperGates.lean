module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.NoncommonUpperGates

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (f : List Int) : List Int :=
  ((f.map (· % 29)).reverse.dropWhile (· == 0)).reverse

def evalP (f : List Int) (x : Int) : Int :=
  f.foldr (fun c z => c+x*z) 0

def Q : List Int := [2,24,6,11]
def H : List Int := [12,18,1]

def V (s : Int) : List Int :=
  [-9*s-3, 5*s-8, 7*s-2, -7*s-14, -6]

def primP (f : List Int) : List Int :=
  0 :: List.zipWith (·*·) f [1,15,10,22,6]

def checkPrimitive (s : Int) : Bool :=
  let f := mulP (mulP [-s,1] [0,1]) H
  let F := primP f
  modP (mulP [-4,1] (V s)) ==
    modP (addP [evalP F 4] (F.map (fun t => -t)))

theorem finitePrimitive : checkPrimitive 0 = true ∧ checkPrimitive 1 = true :=
  by decide

theorem atZero :
    modP (addP (mulP [-12,12,-7,-4] Q) (mulP [11,-11,12] (V 0))) = [1] ∧
    modP (V 0) = [26,21,27,15,23] := by decide

theorem atOne :
    modP (addP (mulP [13,14,-11,12] Q) (mulP [-10,-3,-7] (V 1))) = [1] ∧
    modP (V 1) = [17,26,5,8,23] := by decide

theorem atOtherCubic :
    modP (addP (mulP [-5,7,-10] [1,2,7]) (mulP [3,9] Q)) = [1] :=
  by decide

theorem orientedCutGrades :
    3+1 = 4 ∧ 3+2 = 5 ∧ 5+1 = 6 ∧ 6+1 = 7 ∧
    4+7 = 11 ∧ 6+5 = 11 ∧ 4+3+4 = 11 ∧ 3+8 = 11 := by decide

end RKCert.Research.ERK12.NoncommonUpperGates
