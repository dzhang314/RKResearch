module

public import Init

@[expose] public section

namespace RKResearch.ERK12.ModelBadEarlyCompletion

set_option maxRecDepth 11000
set_option maxHeartbeats 0

def p : Int := 479
def fp (x : Int) : Int := x % p
def roots : List Int := [64,163,240,317,416]
def sites : List Int := (0 :: roots) ++ [1]
def jacobi : List Int := [-1,20,-120,300,-330,132]

def powMod (x : Int) (n : Nat) : Nat → Int
  | 0 => 1
  | fuel+1 =>
    if n = 0 then 1 else
      let h := powMod x (n/2) fuel
      if n % 2 = 0 then fp (h*h) else fp (x*h*h)

def inv (x : Int) : Int := powMod (fp x) 477 10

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

def weight (x : Int) : Int :=
  fp (moment (hull (sites.filter (· != x))) 1 * inv (hullPrime sites x))

def guard : Bool :=
  roots.Nodup && roots.length == 5 && fp 132 != 0 &&
  roots.all (fun x => x != 0 && x != 1 && eval jacobi x == 0)

theorem splitAndWeights :
    guard = true ∧ sites.map weight = [422,33,96,336,96,33,422] := by decide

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
  determinant 8 ([a,b].flatMap (fun f =>
    (List.range 4).map (fun j =>
      List.replicate j 0 ++ f ++ List.replicate (3-j) 0)))

def interpolate (xs : List Int) (f : Int → Int) : List Int :=
  xs.foldl (fun a x =>
    add a (scale (fp (f x * inv (hullPrime xs x))) (hull (xs.filter (· != x))))) [0]

def perms : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | fuel+1, xs =>
    xs.flatMap (fun x => (perms fuel (xs.filter (· != x))).map (fun tail => x::tail))

def sylvester32 (a b : List Int) : Int :=
  determinant 5 ((List.range 2).map (fun j =>
    List.replicate j 0 ++ a ++ List.replicate (1-j) 0) ++
    (List.range 3).map (fun j =>
      List.replicate j 0 ++ b ++ List.replicate (2-j) 0))

def caseGates : List Int → List Int
  | [alpha,x1,x2,x3,x4] =>
    let late := [x2,x3,x4]
    let Tprime := deriv (hull [0,0,alpha,alpha,x1,x1,x2])
    let H5sites := [0,x1,x2,x3,x4]
    let H4 := hull (alpha::late)
    let denom := moment H4 x1 1
    let g := interpolate (alpha::late) (fun z => if z = alpha then 0 else
      fp (eval Tprime z * hullPrime late z * inv (hullPrime H5sites z)))
    let G := add g (scale (-moment g x1 1 * inv denom) H4)
    let l3 := coeff G 4
    let l2 := fp (coeff G 3 + alpha*l3)
    let l1 := fp (coeff G 2 + alpha*l2)
    let l0 := fp (coeff G 1 + alpha*l1)
    let L := [l0,l1,l2,l3]
    let U := [fp (l3*alpha*alpha*inv 4+l2*alpha*inv 3+l1*inv 2),
              fp (l3*alpha*inv 3+l2*inv 2),fp (l3*inv 2)]
    let V := [fp (l1*inv 2),fp (l2*5*inv 6),fp (l3*13*inv 12)]
    [product (late.map (eval Tprime)),denom,l3,sylvester32 L U,sylvester32 L V]
  | _ => List.replicate 5 0

def allOrders : List (List Int) := perms 5 roots

def products : List Int :=
  allOrders.foldl (fun acc xs =>
    (List.zip acc (caseGates xs)).map (fun (a,b) => fp (a*b))) (List.replicate 5 1)

theorem earlyCompletionReceipts :
    allOrders.length = 120 ∧ products = [322,12,72,305,16] := by decide

end RKResearch.ERK12.ModelBadEarlyCompletion
