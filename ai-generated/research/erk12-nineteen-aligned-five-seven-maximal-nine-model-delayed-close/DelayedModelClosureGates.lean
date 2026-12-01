module

public import Init

@[expose] public section

namespace RKResearch.ERK12.DelayedModelClosure

set_option maxRecDepth 11000
set_option maxHeartbeats 0

def p : Int := 100003
def fp (x : Int) : Int := x % p
def roots : List Int := [1065,36075,50002,63929,98939]
def sites : List Int := (0 :: roots) ++ [1]
def jacobi : List Int := [-1,20,-120,300,-330,132]

def powMod (x : Int) (n : Nat) : Nat → Int
  | 0 => 1
  | fuel+1 =>
    if n = 0 then 1 else
      let h := powMod x (n/2) fuel
      if n % 2 = 0 then fp (h*h) else fp (x*h*h)

def inv (x : Int) : Int := powMod (fp x) 100001 18

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def eval (a : List Int) (x : Int) : Int :=
  fp (((List.range a.length).map (fun i => coeff a i * x^i)).sum)

def add (a b : List Int) : List Int :=
  (List.range (max a.length b.length)).map (fun j => fp (coeff a j + coeff b j))

def scale (z : Int) (a : List Int) : List Int := a.map (fun v => fp (z*v))

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    fp (((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum))

def hull (zs : List Int) : List Int := zs.foldl (fun a z => mul a [-z,1]) [1]

def deriv (f : List Int) : List Int :=
  (List.range (f.length-1)).map (fun j => fp (Int.ofNat (j+1) * coeff f (j+1)))

def moment (a : List Int) (x : Int) (mark : Nat := 0) : Int :=
  fp (((List.range a.length).map (fun i =>
    coeff a i * inv (Int.ofNat (i+mark+1)) * x^(i+mark+1))).sum)

def product (a : List Int) : Int := a.foldl (fun x y => fp (x*y)) 1

def hullPrime (zs : List Int) (z : Int) : Int :=
  product ((zs.filter (· != z)).map (fun w => z-w))

def computedWeight (x : Int) : Int :=
  fp (moment (hull (sites.filter (· != x))) 1 * inv (hullPrime sites x))

-- Reuse the seven verified cardinal weights instead of rebuilding their
-- hulls inside the 120 separate clock cases.
def weight (x : Int) : Int :=
  if x = 0 || x = 1 then 97622 else
  if x = 1065 || x = 98939 then 45424 else
  if x = 36075 || x = 63929 then 95152 else
  if x = 50002 then 23620 else 0

def guard : Bool :=
  roots.Nodup && roots.length == 5 && fp 132 != 0 &&
  roots.all (fun x => x != 0 && x != 1 && eval jacobi x == 0)

theorem splitAndWeights :
    guard = true ∧ sites.map computedWeight = sites.map weight ∧
    sites.map weight = [97622,45424,95152,23620,95152,45424,97622] := by decide

def pickPivot : List (List Int) → List (List Int) → Bool →
    Option (List Int × List (List Int) × Bool)
  | [], _, _ => none
  | row::rest, skipped, odd =>
    if fp (coeff row 0) = 0 then pickPivot rest (row::skipped) (!odd)
    else some (row, skipped.reverse ++ rest, odd)

def determinant : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, m =>
    match pickPivot m [] false with
    | none => 0
    | some (row, rest, odd) =>
      let lead := fp (coeff row 0)
      let rest' := rest.map (fun r =>
        let q := fp (coeff r 0 * inv lead)
        (List.zip r.tail row.tail).map (fun (a,b) => fp (a-q*b)))
      fp ((if odd then -lead else lead) * determinant n rest')

def sylvester (a b : List Int) : Int :=

  determinant 5 ((List.range 2).map (fun j =>
    List.replicate j 0 ++ a ++ List.replicate (1-j) 0) ++
    (List.range 3).map (fun j =>
      List.replicate j 0 ++ b ++ List.replicate (2-j) 0))

def interpolate (xs : List Int) (f : Int → Int) : List Int :=
  xs.foldl (fun a x =>
    add a (scale (fp (f x * inv (hullPrime xs x))) (hull (xs.filter (· != x))))) [0]

def perms : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | fuel+1, xs =>
    xs.flatMap (fun x => (perms fuel (xs.filter (· != x))).map (fun tail => x::tail))

def divideLinear (f : List Int) (r : Int) : List Int :=
  let l3 := coeff f 4
  let l2 := fp (coeff f 3+r*l3)
  let l1 := fp (coeff f 2+r*l2)
  let l0 := fp (coeff f 1+r*l1)
  [l0,l1,l2,l3]

def caseGates (firstAlpha : Bool) : List Int → List Int
  | [alpha,x1,x2,x3,x4] =>
    let gamma := if firstAlpha then alpha else x3
    let Tprime := deriv (hull [0,0,x1,x1,x2,x2,gamma])
    let triple := [alpha,x3,x4]
    let H5sites := [0,x1,x2,x3,x4]
    let late := [alpha,x2,x3,x4]
    let gt := fun x =>
      fp (eval Tprime x * hullPrime triple x * inv (hullPrime H5sites x))
    let f := hull [0,1-alpha,1-x3,1-x4]
    let r := fun x => fp (weight x*x*(x-x1)*moment f (1-x))
    let read2 := fp (-(r x3*gt x3+r x4*gt x4)*inv (r x2))
    let H4 := hull late
    let denom := moment H4 x1 1
    let g := interpolate late (fun x =>
      if x = alpha then 0 else if x = x2 then read2 else gt x)
    let G := add g (scale (-moment g x1 1*inv denom) H4)
    let L := divideLinear G alpha
    let l1 := coeff L 1
    let l2 := coeff L 2
    let l3 := coeff L 3
    let U := [fp (l3*alpha*alpha*inv 4+l2*alpha*inv 3+l1*inv 2),
      fp (l3*alpha*inv 3+l2*inv 2),fp (l3*inv 2)]
    let V := [fp (l1*inv 2),fp (l2*5*inv 6),fp (l3*13*inv 12)]
    [product (triple.map (eval Tprime)),r x2,denom,l3,sylvester L U,sylvester L V]
  | _ => List.replicate 6 0

def allOrders : List (List Int) := perms 5 roots

def products (firstAlpha : Bool) : List Int :=
  allOrders.foldl (fun acc xs =>
    (List.zip acc (caseGates firstAlpha xs)).map (fun (a,b) => fp (a*b)))
    (List.replicate 6 1)

theorem lateAlphaCutReceipts :
    allOrders.length = 120 ∧ products true = [57070,91278,18815,9754,12649,26681] := by
  decide

theorem thirdHonestCutReceipts :
    products false = [57070,91278,18815,78468,20833,25730] := by
  decide

end RKResearch.ERK12.DelayedModelClosure
