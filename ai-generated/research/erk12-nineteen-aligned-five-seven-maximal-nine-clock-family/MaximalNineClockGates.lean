module

public import Init

@[expose] public section

namespace RKResearch.ERK12.MaximalNineClockFamily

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

def caseGates : List Int → List Int
  | [x1,x2,x3,x4,x5] =>
    let late3 := [x3,x4,x5]
    let late4 := [x2,x3,x4,x5]
    let Tprime := deriv (hull [0,0,x1,x1,x2,x2,x3])
    let muLate := fun x => inv (fp (eval Tprime x * hullPrime late3 x))
    let f := hull [0,1-x3,1-x4,1-x5]
    let prim := fun x => moment f (1-x)
    let affine := fun x => fp (-weight x * prim x * inv (muLate x))
    let interp := fp (((x2-x4)*affine x5+(x5-x2)*affine x4)*inv (x5-x4))
    let mu2 := fp (-weight x2 * prim x2 * inv interp)
    let mu := fun x => if x = x2 then mu2 else muLate x
    let H4 := hull late4
    let mark := fun g => moment g x1 1
    let primHull := mark H4
    let normalize := fun g => add g (scale (-mark g * inv primHull) H4)
    let mult := fun x => fp (mu x * hullPrime (0::roots) x)
    let ga := normalize (interpolate late4 (fun x => inv (mult x)))
    let gb := normalize (interpolate late4 (fun x => fp (x*inv (mult x))))
    let relation := fun g z => fp (
      (x5-x4)*mult z * eval g z - (x5-z)*mult x4 * eval g x4 -
        (z-x4)*mult x5 * eval g x5)
    let U := mul [-2,1] [-2,0,1]
    let V := mul [-2,1] [-4*inv 3,1]
    let columns := [0::U,0::V,U,V]
    let rows := [columns.map (fun g => relation g x2), columns.map (fun g => relation g x3),
                 columns.map mark]
    let minor := fun j => determinant 3 (rows.map (fun r => r.take j ++ r.drop (j+1)))
    -- Alternating cofactor signs are equal in the two cross-products.
    let E2 := fp (minor 1 * minor 2 - minor 0 * minor 3)
    [product (late3.map (eval Tprime)), interp, prim x2, primHull,
      coeff ga 4, coeff gb 4, sylvester ga gb, E2]
  | _ => List.replicate 8 0

def allGates : List (List Int) := (perms 5 roots).map caseGates

def gateProducts : List Int :=
  (List.range 8).map (fun i => product (allGates.map (fun r => coeff r i)))

theorem finiteClockReceipts :
    allGates.length = 120 ∧ gateProducts = [322,44,147,12,405,448,97,64] := by decide

end RKResearch.ERK12.MaximalNineClockFamily
