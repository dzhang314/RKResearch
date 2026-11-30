module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.PenultimateQuietGate

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def fixedRoots : List Int := [7,21,57,93,107]
def fixedPoly : List Int := [-13,260,-1560,3900,-4290,1716]

def eval (f : List Int) (z : Int) : Int := f.foldr (fun c w => c+z*w) 0

def pick2 : List Int → List (Int × Int)
  | [] => []
  | h::t => t.map (h, ·) ++ pick2 t

def pick3 : List Int → List (Int × Int × Int)
  | [] => []
  | h::t => (pick2 t).map (fun (a,b) => (h,a,b)) ++ pick3 t

def oriented (z u v w : Int) : Int :=
  let co := mulP [-1,1] (mulP [-u,1] (mulP [-v,1] [-w,1]))
  let upowers := [1-z,1-z^2,1-z^3,1-z^4,1-z^5]
  ((List.zipWith (·*·) (List.zipWith (·*·) co upowers)
      [1,57,38,85,68]).foldl (·+·) 0)%113

def fixedGates :=
  fixedRoots.flatMap fun z =>
    (pick3 (fixedRoots.filter (· != z))).map fun (u,v,w) => oriented z u v w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem fixedEndpoint :
    fixedRoots.Nodup ∧
    fixedRoots.all (fun z => z != 0 && z != 1 && eval fixedPoly z % 113 == 0) = true ∧
    (1716 : Int)%113 != 0 ∧ fixedGates.length=20 ∧
    fixedGates.foldl (fun a b => (a*b)%113) 1=6 := by decide

theorem eliminateRawClock (l₁ l₂ d e η : Int)
    (hl : l₂ = η*l₁) (hr : e = η*d) :
    l₁*e - l₂*d = 0 := by
  rw [hl, hr, ← Int.mul_assoc l₁ η d, Int.mul_comm l₁ η, Int.sub_self]

theorem genuineBudgets :
    4+7=11 ∧ 5+6=11 ∧ 3+1=4 ∧ 4+1=5 ∧
    5*18+18*4+60=222 ∧ (List.sum [1,3,3,5,6,7,8,8,9,28] : Nat)=78 := by
  decide

end RKCert.Research.ERK12.PenultimateQuietGate
