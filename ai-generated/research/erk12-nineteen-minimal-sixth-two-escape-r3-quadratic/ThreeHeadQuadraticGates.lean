module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ThreeHeadQuadraticGates

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (p : Int) (f : List Int) : List Int :=
  ((f.map (· % p)).reverse.dropWhile (· == 0)).reverse

def root5 : List Int := [412,790,1234,1300,1419]
def root6 : List Int := [37,47,51,143,147,157]

def pick2 : List Int → List (Int × Int)
  | [] => []
  | h::t => t.map (h, ·) ++ pick2 t

def pick3 : List Int → List (Int × Int × Int)
  | [] => []
  | h::t => (pick2 t).map (fun (a,b) => (h,a,b)) ++ pick3 t

def productMod (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun x y => (x*y)%p) 1

def quad (y a b : Int) : Int :=
  (1-y^3)*756-(a+b)*(1-y^2)*1134+a*b*(1-y)

def cubic (y a b c : Int) : Int :=
  (1-y^4)*145-(a+b+c)*(1-y^3)*129+
    (a*b+a*c+b*c)*(1-y^2)*97-a*b*c*(1-y)

def quad0 := root5.flatMap fun y =>
  (root5.filter (· != y)).map fun a => quad y a 0
def quad2 := root5.flatMap fun y =>
  (pick2 (root5.filter (· != y))).map fun (a,b) => quad y a b
def cubic3 := root6.flatMap fun y =>
  (pick3 (root6.filter (· != y))).map fun (a,b,c) => cubic y a b c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem fixedUpper :
    quad0.length = 20 ∧ productMod 2267 quad0 = 2033 ∧
    quad2.length = 30 ∧ productMod 2267 quad2 = 748 ∧
    cubic3.length = 60 ∧ productMod 193 cubic3 = 13 := by decide

theorem unweightedLower :
    modP 13 (addP
      (mulP [9,1,7,11,10,4,11,9,12] [9,8,6,4,3,6,10,8,12,8])
      (mulP [2,12,5,1,4,10,2,2] [12,11,4,0,4,12,5,12,11,5,4])) = [1] := by
  decide

def d12 : List Int := [14,12,9,3,6,10,16,13,3,13,9,5,10]
def h8 : List Int := [18,15,5,4,10,10,13,10,4]
def rem33 : List Int := [4,4,14,6,16,1,6,13,4,3,3,12]

theorem weightedCuts :
    modP 19 (addP
      (mulP [5,13,4,17,3,18,8,7,5,0,1,15] h8)
      (mulP [14,8,4,1,11,12,18,13] d12)) = [1] ∧
    modP 19 (addP
      (mulP [6,4,7,7,3,6,4,17,17,2,0,8] rem33)
      (mulP [16,16,13,8,9,15,2,0,11,10,17] d12)) = [1] := by decide

theorem trueBudgets :
    4+7 = 11 ∧ 3+1 = 4 ∧ 2+1+1 = 4 ∧
    5+3 = 8 ∧ 4+4 = 8 ∧ 3+5 = 8 := by decide

end RKCert.Research.ERK12.ThreeHeadQuadraticGates
