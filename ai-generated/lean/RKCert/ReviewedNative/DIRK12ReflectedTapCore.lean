module

public import Init

/-! Exact portable scaled-cardinal receipts for the three actual reflected
old mini covectors. No condition on the final copy clock is used here. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12ReflectedTapCore

def poly (r : List Int) : List Int :=
  r.foldl (fun f q => List.zipWith (fun a b => a-q*b) (0::f) (f++[0])) [1]

def primitive60 (f : List Int) (s : Int) : Int :=
  f.zipIdx.foldl (fun v (a,i) => v + a*s^(i+1)*(60/(i+1 : Int))) 0

def tap (c : List Int) (row col : Nat) (nodes : List Nat) : Int × Int :=
  let r := (nodes.filter (fun x => x != col)).map (fun j => c.getD j 0)
  ⟨primitive60 (poly r) (c.getD row 0),
    r.foldl (fun v x => v * (c.getD col 0 - x)) 1⟩

def allExcept (pairs : List (Int × Int)) (j : Nat) : Int :=
  pairs.zipIdx.foldl (fun v (r,i) => if i == j then v else v*r.2) 1

def defect (c : List Int) (row : Nat) (idx : List Nat) : Int × Int :=
  let rs:=idx.map (fun j => tap c row j idx)
  let d:=rs.foldl (fun v r => v*r.2) 1
  let x:=((rs.zip idx).zipIdx.foldl (fun v ((r,j),k) =>
    v + r.1*(c.getD j 0)^5*allExcept rs k) 0)
  ⟨x-10*d*(c.getD row 0)^6,d⟩

def clearRead (N : List Int) (v : List (Int × Int)) : Int :=
  ((v.zip N).zipIdx).foldl (fun d ((r,a),i) => d + a*r.1*allExcept v i) 0

def nonzeroMinor : List (Int × Int) → List (Int × Int) → Bool
  | a::b::_, c::d::_ => a.1*d.1*b.2*c.2 != b.1*c.1*a.2*d.2
  | _,_ => false

def specs : List (Nat × List Nat) :=
  [(5,[0,3,4,5]),(6,[0,3,4,5,6]),(7,[0,3,4,5,7])]

def compare (c N : List Int) : Bool :=
  let v:=specs.map (fun (i,L) => tap c i 3 L)
  let w:=specs.map (fun (i,L) => tap c i 4 L)
  let d:=specs.map (fun (i,L) => defect c i L)
  let p5:=poly ([0,5,6,7,8].map (fun i => c.getD i 0))
  (v++w++d).all (fun r => r.2 != 0) && nonzeroMinor v w &&
  clearRead N v == 0 && clearRead N w == 0 && clearRead N d == 0 &&
  primitive60 p5 (c.getD 8 0) == 0

def cNeg : List Int := [0,-5,-10,-20,22,40,-50,-5,-10]
def cSix : List Int := [0,15,30,60,18,90,10,50,100]
def cFive : List Int := [0,9,18,36,15,45,25,35,70]

theorem negative_covector : compare cNeg [875,-512,-768000] = true := by decide
theorem sixth_covector : compare cSix [4375,455625,23328] = true := by decide
theorem fifth_covector : compare cFive [1329125,-2750517,1458000] = true := by decide

end RKResearch.Certified.DIRK12ReflectedTapCore
