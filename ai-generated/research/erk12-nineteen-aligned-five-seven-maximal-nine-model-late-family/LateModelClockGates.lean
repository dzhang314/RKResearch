module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LateModelClockFamily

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
  determinant 6 ([a,b].flatMap (fun f =>
    (List.range 3).map (fun j =>
      List.replicate j 0 ++ f ++ List.replicate (2-j) 0)))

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

def caseGates : List Int → List Int
  | [alpha,x1,x2,x3,x4] =>
    let sites := [alpha,x2,x3,x4]
    let f := hull [0,1-alpha,1-x3,1-x4]
    let r := fun x => fp (weight x*x*(x-x1)*moment f (1-x))
    let H4 := hull sites
    let JH := moment H4 x1 1
    let vals := fun u v x =>
      if x=alpha then 0 else if x=x2 then fp (-(u*r x3+v*r x4)*inv (r x2))
      else if x=x3 then u else v
    let mk := fun u v =>
      let z := interpolate sites (vals u v)
      divideLinear (add z (scale (-moment z x1 1 * inv JH) H4)) alpha
    let a := mk 1 0
    let b := mk 0 1
    -- The z² coefficient in the Bezoutian equals a₃ B(X) - b₃ A(X).
    let top := fun j => fp (coeff a 3*coeff b j - coeff b 3*coeff a j)
    let leadA := fp (top 0*inv 2 + alpha*top 1*inv 3 + alpha*alpha*top 2*inv 4)
    let leadZ := fp (top 2*inv 4)
    [r x2,JH,coeff a 3,coeff b 3,fp (-sylvester a b),leadA,leadZ]
  | _ => List.replicate 7 0

def allOrders : List (List Int) := perms 5 roots

def products : List Int :=
  allOrders.foldl (fun acc xs =>
    (List.zip acc (caseGates xs)).map (fun (a,b) => fp (a*b))) (List.replicate 7 1)

theorem guardedLateClockFamily :
    allOrders.length = 120 ∧ products = [91278,18815,35250,35250,8929,42176,4519] := by
  decide

end RKResearch.ERK12.LateModelClockFamily
