module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TwoHeadUnitLowFits

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (p : Int) (f : List Int) : List Int :=
  ((f.map (· % p)).reverse.dropWhile (· == 0)).reverse

def eval (f : List Int) (z : Int) : Int := f.foldr (fun c w => c+z*w) 0

def pick2 : List Int → List (Int × Int)
  | [] => []
  | h::t => t.map (h, ·) ++ pick2 t

def pick3 : List Int → List (Int × Int × Int)
  | [] => []
  | h::t => (pick2 t).map (fun (a,b) => (h,a,b)) ++ pick3 t

def roots37 : List Int := [6,8,30,32]
def roots1489 : List Int := [84,327,475,1071,1294]

def quadGate (z u v : Int) : Int :=
  28*z^4-25*(u+v)*z^3+19*u*v*z^2
def cubicGate (z u v w : Int) : Int :=
  298*z^5-1117*(u+v+w)*z^4+993*(u*v+u*w+v*w)*z^3-745*u*v*w*z^2

def qGates := roots37.flatMap fun z =>
  (pick2 (roots37.filter (· != z))).map fun (u,v) => quadGate z u v
def cGates := roots1489.flatMap fun z =>
  (pick3 (roots1489.filter (· != z))).map fun (u,v,w) => cubicGate z u v w

def prodMod (p : Int) (q : List Int) : Int := q.foldl (fun a b => (a*b)%p) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem degreePreservedFixed :
    roots37.Nodup ∧ roots1489.Nodup ∧
    roots37.all (fun z => z != 0 && z != 1 &&
      eval [11,-154,616,-924,462] z % 37 == 0) = true ∧
    roots1489.all (fun z => z != 0 && z != 1 &&
      eval [-2,70,-560,1680,-2100,924] z % 1489 == 0) = true ∧
    (462 : Int)%37 != 0 ∧ (924 : Int)%1489 != 0 ∧
    qGates.length=12 ∧ prodMod 37 qGates=31 ∧
    cGates.length=20 ∧ prodMod 1489 cGates=755 := by decide

theorem cubicMinor :
    modP 17 (addP
      (mulP [3,8,1,15,2,16,2,2,13,6,6,12,7] [6,1,10,16,3,16,5,3,3,0,5])
      (mulP [10,4,15,15,9,13,9,10,2] [0,0,16,4,8,8,6,6,15,4,12,1,8,15,8])) = [1] := by decide

theorem gradeArith :
    4+7=11 ∧ 4+1=5 ∧ 5+1=6 ∧
    4+3=7 ∧ 3+4=7 ∧ 2+5=7 := by decide

end RKCert.Research.ERK12.TwoHeadUnitLowFits
