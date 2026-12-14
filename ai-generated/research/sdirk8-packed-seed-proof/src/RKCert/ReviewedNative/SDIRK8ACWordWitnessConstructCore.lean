module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData

@[expose] public section

/-! Residue constructor for the selected ten-stage tableau. Real root
selection, word verification, and nonzero order residuals are downstream. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open IntegerPolyRootReplay
open IntegerPolyRootReplay.RationalResidue

abbrev ResidueVector := Array QP
abbrev ResidueMatrix := Array ResidueVector

namespace ConstructorInternal

def qadd := addQ P 28
def qmul := mulQ P 28
def qscale (a : ℚ) (v : QP) : QP :=
  if a = 0 then [] else v.map fun c => a * c
def qneg := qscale (-1)
def qsub (a b : QP) := qadd a (qneg b)

def vecAt (v : ResidueVector) (i : Nat) : QP := v.getD i []
def matAt (B : ResidueMatrix) (i j : Nat) : QP := vecAt (B.getD i #[]) j
def vec (n : Nat) (f : Nat → QP) : ResidueVector :=
  ((List.range n).map f).toArray
def mat (m n : Nat) (f : Nat → Nat → QP) : ResidueMatrix :=
  ((List.range m).map fun i => vec n (f i)).toArray
def tr (m n : Nat) (B : ResidueMatrix) : ResidueMatrix :=
  mat n m fun i j => matAt B j i
def dot (n : Nat) (u v : Nat → QP) : QP :=
  (List.range n).foldl (fun a i => qadd a (qmul (u i) (v i))) []
def mm (m n k : Nat) (A B : ResidueMatrix) : ResidueMatrix :=
  mat m k fun i j => dot n (matAt A i) (fun l => matAt B l j)
def read (p : List QP) (x : QP) : QP :=
  p.foldr (fun c v => qadd c (qmul x v)) []

/-- The finite-list polynomials in the stage clock are not the residues in y. -/
def timesLinear (x : QP) (p : List QP) : List QP :=
  match p with
  | [] => []
  | c :: cs =>
    [qneg (qmul x c)] ++
      ((c :: cs).zip cs).map (fun (a,b) => qsub a (qmul x b)) ++
      [(c :: cs).getLastD []]

def z : QP := [0,1/13]
def clocks : ResidueVector :=
  #[[1],[4],[7],aSeed,mSeed,qsub z mSeed,qsub z aSeed,qsub z [7],qsub z [4],qsub z [1]]
def h : List QP := [[18/5],[-3],[2/5]]
def f : List QP := [[-18],[33],[-19/2],[2/3]]
def ell : QP := qsub (qscale (17/6) aSeed) [9]
def deltaNumerator : QP := qneg (qadd (read f aSeed) (qmul ell (read h aSeed)))
def cardinals : Array (List QP) :=
  #[[[28/18],[-11/18],[1/18]],[[-7/9],[8/9],[-1/9]],[[4/18],[-5/18],[1/18]]]
def card (j : Nat) : List QP := cardinals.getD j []
def nodal (i : Nat) : List QP :=
  (List.range 10).foldl (fun u j => if j = i then u else timesLinear (vecAt clocks j) u)
    [[1]]
def zPowers : ResidueVector :=
  (List.range 9).foldl (fun v _ => v.push (qmul z (vecAt v (v.size-1)))) #[[1]]
def moment (p : List QP) : QP :=
  p.zipIdx.foldl (fun u (c,j) => qadd u (qscale (1 / ((j+1 : Nat) : ℚ))
    (qmul c (vecAt zPowers j)))) []

def factorHeads : ResidueVector × ResidueVector :=
  let ns := (List.range 5).map nodal |>.toArray
  (vec 5 (fun i => read (ns.getD i []) (vecAt clocks i)),
   vec 5 (fun i => qadd (moment (ns.getD i []))
     (qmul (qsub (vecAt clocks i) (qscale (1/2) z)) lambdaSeed)))

def allFactors (D L : ResidueVector) : List QP :=
  D.toList ++ L.toList ++ [ell,deltaNumerator]

end ConstructorInternal

open ConstructorInternal

def guardProduct : QP :=
  let (D,L) := factorHeads
  prodQ P 28 (allFactors D L)

def guardCheck : Bool := inverseObs P 28 guardProduct groupInverse

theorem guardCheck_sound {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (checked : guardCheck = true) :
    qEval guardProduct y * qEval groupInverse y = 1 :=
  eval_inverseObs root (degree:=28) (p:=guardProduct) (u:=groupInverse) checked

namespace ConstructorInternal

/-- Keep each factor next to the product strictly to its right. -/
def suffixes : List QP → QP × List (QP × QP)
  | [] => ([1],[])
  | a :: as =>
    let (v,buf) := suffixes as
    (qmul a v,(a,v) :: buf)

/-- Running reciprocal of the yet-unconsumed product. -/
def groupFactors : List (QP × QP) → QP → List QP
  | [], _ => []
  | (f,s) :: fs, u => qmul u s :: groupFactors fs (qmul u f)

def headIndex (i : Nat) := if i < 5 then i else 9-i
def fiveValues (v : ResidueVector) : ResidueVector :=
  vec 10 (fun i => vecAt v (headIndex i))

def defectColumn (L di li : ResidueVector) (ellInv : QP) : ResidueVector :=
  let head : ResidueVector := #[[1],[-2],[11/5],qneg (qmul (read f aSeed) ellInv)]
  let p3 := fun x => dot 3 (fun j => qmul (vecAt head j) (vecAt L j))
    (fun j => read (card j) x)
  let aCubeInv := qmul (vecAt di 3) (prodQ P 28 ((List.range 6).map fun j =>
    qsub aSeed (vecAt clocks (4+j))))
  let k := qmul (qsub (qmul (vecAt head 3) (vecAt L 3)) (p3 aSeed)) aCubeInv
  vec 10 fun i =>
    if i < 4 then vecAt head i
    else
      let x := vecAt clocks i
      let u := qadd (p3 x) (qmul k (prodQ P 28 ((List.range 3).map fun j =>
        qsub x (vecAt clocks j))))
      let v := vecAt li (headIndex i)
      qmul u (if i < 5 then v else qneg v)

def inputRows (g : ResidueVector) : ResidueMatrix :=
  ((List.range 10).map fun i =>
    let x := vecAt clocks i
    #[[1],x,qmul x x,vecAt g i]).toArray

def actionRows (T : ResidueMatrix) : ResidueMatrix :=
  ((List.range 10).map fun i =>
    let x := matAt T i 1
    let x2 := matAt T i 2
    let g := matAt T i 3
    let al := qscale (1/2) (qsub [3] x)
    #[qsub x [1],qsub (qscale (1/2) (qadd x2 g)) x,
      qsub (qscale (1/3) (qadd (qmul x x2) (qmul (qadd x al) g))) x2,
      qmul (qsub al [1]) g]).toArray

def lastSelector (r : ResidueVector) (deltaInv : QP) : QP :=
  qmul (qsub (vecAt r 3) (dot 3 (vecAt r) (fun i => h.getD i []))) deltaInv

/-- The coefficients expressing a four-coordinate row in the first four rows of T. -/
def decode (r : ResidueVector) (deltaInv : QP) : ResidueVector :=
  let v := lastSelector r deltaInv
  let u := vec 3 fun j =>
    qsub (dot 3 (vecAt r) (fun i => (card j).getD i [])) (qmul v (read (card j) aSeed))
  u.push v

def prefixRows (r : ResidueMatrix) (deltaInv : QP) : ResidueMatrix :=
  let fourth := vec 5 fun j =>
    if j < 3 then dot 3 (matAt r 3) (fun i => (card j).getD i []) else []
  let fifth := (decode (r.getD 4 #[]) deltaInv).push []
  #[#[[],[],[],[],[]],#[[3],[],[],[],[]],#[[9/5],[21/5],[],[],[]],fourth,fifth]

def changeBasisInv (T : ResidueMatrix) (deltaInv : QP) : ResidueMatrix :=
  let first := ((List.range 4).map fun i =>
    (decode (vec 4 fun j => if i = j then [1] else []) deltaInv).push []).toArray
  first.push (((decode (T.getD 4 #[]) deltaInv).map qneg).push [1])

end ConstructorInternal

structure Constructed where
  strictLower : ResidueMatrix
  weights : ResidueVector
  expectedClock : ResidueVector

/-- Build the normalized B (diagonal 1), before scaling by the actual diagonal. -/
def tableau : Constructed :=
  let (D,L) := factorHeads
  let reciprocals := (groupFactors (suffixes (allFactors D L)).2 groupInverse).toArray
  let di := vec 5 fun i => vecAt reciprocals i
  let li := vec 5 fun i => vecAt reciprocals (5+i)
  let b := fiveValues (vec 5 fun i => qmul (vecAt L i) (vecAt di i))
  let bi := fiveValues (vec 5 fun i => qmul (vecAt D i) (vecAt li i))
  let g := defectColumn L di li (vecAt reciprocals 10)
  let T := inputRows g
  let r := actionRows T
  let deltaInv := qmul ell (vecAt reciprocals 11)
  let pre := prefixRows r deltaInv
  let cross := mat 5 5 fun i j => qmul (vecAt b (4-j)) (matAt pre (4-j) i)
  let gap := mat 5 4 fun i k => qsub (qmul (vecAt b (9-i)) (matAt r (9-i) k))
    (dot 5 (matAt cross i) (fun j => matAt T (5+j) k))
  let U := mat 5 5 fun i j =>
    if j < 4 then matAt T i j else if i = 4 then [1] else []
  let Ui := changeBasisInv T deltaInv
  let K := mm 5 5 4 (tr 5 5 U) gap
  let Q := mat 5 5 fun i j =>
    if j < 4 then matAt K i j else if i < 4 then matAt K 4 i else xiSeed
  let M := mm 5 5 5 (tr 5 5 Ui) (mm 5 5 5 Q Ui)
  let N := mat 10 10 fun i j =>
    if i ≤ j then []
    else if i < 5 then matAt pre i j
    else if j < 5 then qmul (vecAt bi i) (matAt M (9-i) j)
    else qmul (vecAt bi i) (matAt cross (9-i) (j-5))
  ⟨N,b,clocks⟩

def rawBOf (r : Constructed) (i j : Fin 10) : QP :=
  if i = j then [1] else if j < i then matAt r.strictLower i.val j.val else []

def rawWeightOf (r : Constructed) (i : Fin 10) : QP := vecAt r.weights i.val

def rowSumCheck : Bool :=
  let t := tableau
  (List.finRange 10).all fun i =>
    decide ((List.finRange 10).foldl (fun u j => qadd u (rawBOf t i j)) [] =
      vecAt t.expectedClock i.val)

end RKResearch.Certified.SDIRK8ACWordWitness
