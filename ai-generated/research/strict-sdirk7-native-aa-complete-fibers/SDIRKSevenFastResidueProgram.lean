module
public import SDIRKSevenBalancedPack
public import SDIRKSevenAALocalHornerProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (fill)
open RKResearch.PackedConvolution

/-- Candidate quotient from a reversed-modulus series. Its correctness
is not assumed: successful no-carry checks and the literal high zero
test make every returned fast remainder exact. -/
def proposedRevQuot (w : Nat) (full invRev : List Nat) : List Nat :=
  ((packedMod101Balanced ((full.take (2*w-1)).reverse.take (w-1)) invRev).take (w-1)).reverse

local instance : Arithmetic Nat := mod101Scalar

def fastDifference (full poly proposed : List Nat) : List Nat :=
  addCoeffs full ((packedMod101Balanced poly proposed).map (fun x : Nat=>-x))

def tryFastRes101Mul (a : Spectral101Entry) (iv : List Nat) (x y : Spectral101V a) :
    Option (Spectral101V a) :=
  let p:=res101PolyList a
  let l:=fill x
  let r:=fill y
  if a.low.length=a.width ∧ packedProdCheck l r=true then
    let raw:=packedMod101Balanced l r
    let q:=proposedRevQuot a.width raw iv
    if packedProdCheck p q then
      let c:=fastDifference raw p q
      if (c.drop a.width).all (·==0) then some (res101Vec a c)
      else none
    else none
  else none

def fastRes101Mul (a : Spectral101Entry) (iv : List Nat) (x y : Spectral101V a) : Spectral101V a :=
  if x.val.length≤1 then (res101Ops a).mul x y
  else if y.val.length≤1 then (res101Ops a).mul y x
  else if res101Zero a x || res101Zero a y then res101Vec a []
  else match tryFastRes101Mul a iv x y with
  | some z=>z
  | none=>(res101Ops a).mul x y

@[implicit_reducible] def fastRes101Ops (a : Spectral101Entry) (iv : List Nat) : Arithmetic (Spectral101V a) :=
  {(res101Ops a) with mul:=fastRes101Mul a iv}

/-- Zero-array special cases do not depend on the proposed quotient. -/
def fastTopHorner {d : Nat} (a : Spectral101Entry) (iv : List Nat)
    (rel : TowerVector.Vec (Spectral101V a) d) (xs : List (Spectral101V a)) :
    TowerVector.Vec (Spectral101V a) d :=
  letI : Arithmetic (Spectral101V a) := fastRes101Ops a iv
  TowerVector.normalizedHorner (res101Zero a) rel xs

/-- Benchmark and production path with the identical literal structure
but the checked base operations at its width-one coordinate. -/
def wholeZWithOps (a : Spectral101Entry) (ops : Arithmetic (Spectral101V a)) (r : WholeZRows) : Bool :=
  letI : Arithmetic (Spectral101V a) := ops
  let s := res101S a
  let b := fun i : Fin 31=>horner s (jetColumn primaryFCoeffs i.val)
  let c := fun i : Fin 93=>horner s (jetColumn secondaryHCoeffs i.val)
  let n := wholeZInverse a r
  let rel:=TowerVector.normalizedVec b n
  letI : Arithmetic (WholeZV a) := TowerVector.gOps (res101Zero a) rel
  let h := TowerVector.normalizedHorner (res101Zero a) rel (List.ofFn c)
  let k := TowerVector.normalizedHorner (res101Zero a) rel (wholeZQLiteral.map (fun i : Int=>(i:Spectral101V a)))
  res101EqualOne a (n*b (Fin.last 30)) &&
    ((wholeZPad a (h*wholeZDecode a r.hCofactor)==wholeZPad a
      ((TowerVector.gRoot 28) ⊖ TowerVector.gConst (res101Z a))) &&
      (wholeZPad a (k*wholeZDecode a r.qInverse)==wholeZPad a (numR 1)))

abbrev wholeZFastTest (a : Spectral101Entry) (iv : List Nat) (r : WholeZRows) : Bool :=
  wholeZWithOps a (fastRes101Ops a iv) r

end RKResearch.Certified.MixedResidue.AAFour
end
