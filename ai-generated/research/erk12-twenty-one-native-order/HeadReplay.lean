module

public import Catalogue

/-! Actual rational nine-row forward head and the three high source classes. -/

@[expose] public section
namespace ERK12Native.HeadReplay
open SourceBudget
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

/-- Integer numerator rows for a common literal denominator 1920. -/
def rows : List (List Int) := [
 [],
 [640],
 [0,1280],
 [160,640,-160],
 [3360,-17280,4320,11520],
 [-90,2160,-270,-810,-30],
 [-31200,155520,4320,-63360,-1920,-61440],
 [176,0,1296,1296,160,-1024,16],
 [193,0,243,1053,-70,-512,-7,60]]

/-- Integer numerator decoder rows with denominator 2. -/
def decoder : List (List Int) := [
 [2,0,0,0,0,0,0,0,0],
 [-15,0,27,54,0,-32,0,-2,-32],
 [40,0,-162,-243,-10,160,-1,24,192],
 [-45,0,297,351,30,-256,3,-60,-320],
 [18,0,-162,-162,-20,128,-2,40,160]]

def dot (a b : List Int) : Int := (List.zipWith (·*·) a b).sum

def prof : Tree → List Int
  | .leaf => List.replicate 9 1
  | .join a b => List.zipWith (·*·) (prof a) (rows.map (dot · (prof b)))

def rowScale (t : Tree) : Int := 1920^(t.size-1)
def den (t : Tree) : Int := 2*rowScale t*Int.ofNat (forestNat t)
def source (t : Tree) (j : Nat) : Int :=
    (if j+1=t.size then 2*rowScale t else 0) -
    Int.ofNat (forestNat t)*dot (decoder[j]?.getD []) (prof t)

def H0 : List Int := [0,1,-3,2]
def H1 : List Int := [0,1,-7,18,-20,8]
def Kmid : List Int := [0,4,-4]
def atC (v : List Int) (j : Nat) : Int := v[j]?.getD 0

def sixA (t : Tree) : Int := 8*source t 3-source t 5*atC H1 3
def sixB (t : Tree) : Int := 2*source t 5

def midScale : Int := 53760
def midWeight (j : Nat) : Int := midScale/(2^(j+1)*(Int.ofNat (j+1)))
def intMid (f : Nat→Int) : Int := ((List.range 7).map fun j => f j * midWeight j).sum

def termShift (f : List Int) (e j : Nat) : Int :=
  if e≤j then atC f (j-e) else 0

def step (f : Nat→Int) (e : Nat) : (Nat→Int) × Int :=
  let v := f (e+3)
  (fun j => 2*f j-v*termShift H0 e j,v)

def quot4 (f : Nat→Int) : List Int :=
  let (r3,a3) := step f 3
  let (r2,a2) := step r3 2
  let (r1,a1) := step r2 1
  let (_,a0) := step r1 0
  [a0,2*a1,4*a2,8*a3]

def factor4 (c : List Int) (j : Nat) : Int :=
  ((List.range 4).map fun i=>atC c i*termShift H0 i j).sum

def projectedUnary (t : Tree) (j : Nat) : Int :=
  midScale*den t*source (.join .leaf t) j -
    den (.join .leaf t)*intMid (source t)*atC Kmid j

def lowCheck : Bool := (List.range 5).all fun n =>
  (execTrees 7 n).all fun t => (List.range 7).all fun j => source t j==0

def sixCheck : Bool := (execTrees 7 5).all fun t => (List.range 7).all fun j =>
  16*source t j == sixA t*atC H0 j+sixB t*atC H1 j

def sevenCheck : Bool := (execTrees 7 6).all fun t =>
  match t with
  | .join .leaf _ => true
  | _ => (List.range 7).all fun j => 16*source t j == factor4 (quot4 (source t)) j

def unaryCheck : Bool := (execTrees 7 5).all fun t => (List.range 7).all fun j =>
  16*projectedUnary t j == factor4 (quot4 (projectedUnary t)) j

theorem low_checked : lowCheck=true := by decide +kernel
theorem six_checked : sixCheck=true := by decide +kernel
theorem seven_checked : sevenCheck=true := by decide +kernel
theorem unary_checked : unaryCheck=true := by decide +kernel

theorem low (t : Tree) (h : t.size≤5) (j : Nat) (hj : j<7) :
    source t j=0 := by
  have hp := size_pos t
  have hn : t.size-1<5 := by omega
  have ht : t ∈ execTrees 7 (t.size-1) := (mem_execTrees _ _ (by omega) _).mpr (by omega)
  have hlow := low_checked
  unfold lowCheck at hlow
  have hk := List.all_eq_true.mp hlow (t.size-1) (List.mem_range.mpr hn)
  have hr := List.all_eq_true.mp hk t ht
  exact eq_of_beq (List.all_eq_true.mp hr j (List.mem_range.mpr hj))

theorem six (t : Tree) (h : t.size=6) (j : Nat) (hj : j<7) :
    16*source t j=sixA t*atC H0 j+sixB t*atC H1 j := by
  have ht : t ∈ execTrees 7 5 := (mem_execTrees _ _ (by omega) _).mpr h
  have hs := six_checked
  unfold sixCheck at hs
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hs t ht) j
    (List.mem_range.mpr hj))

theorem seven (t : Tree) (h : t.size=7) (hu : ¬UnarySix t) (j : Nat) (hj : j<7) :
    16*source t j=factor4 (quot4 (source t)) j := by
  have hs := seven_checked
  unfold sevenCheck at hs
  have ht := List.all_eq_true.mp hs t ((mem_execTrees _ _ (by omega) _).mpr h)
  cases t with
  | leaf => simp at h
  | join a b =>
    cases a with
    | leaf =>
      exfalso
      apply hu
      change b.size=6
      simp at h
      omega
    | join c d =>
      exact eq_of_beq (List.all_eq_true.mp ht j (List.mem_range.mpr hj))

theorem unary (t : Tree) (h : t.size=6) (j : Nat) (hj : j<7) :
    16*projectedUnary t j=factor4 (quot4 (projectedUnary t)) j := by
  have hu := unary_checked
  unfold unaryCheck at hu
  exact eq_of_beq (List.all_eq_true.mp
    (List.all_eq_true.mp hu t ((mem_execTrees _ _ (by omega) _).mpr h)) j (List.mem_range.mpr hj))

end
end ERK12Native.HeadReplay

#print axioms ERK12Native.HeadReplay.low
#print axioms ERK12Native.HeadReplay.six
#print axioms ERK12Native.HeadReplay.seven
#print axioms ERK12Native.HeadReplay.unary
