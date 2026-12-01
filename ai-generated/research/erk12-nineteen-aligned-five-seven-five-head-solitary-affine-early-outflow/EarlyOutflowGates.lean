module
public import Init

@[expose] public section

namespace ERK12.FiveHeadEarlyOutflow

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem firstPiece (a b : Int) :
    det3 (10*(2*a-3*b)) (5*(3*a-4*b)) 10
      (5*a*(3*a-4*b)) (3*a*(4*a-5*b)) (5*b)
      (3*a^2*(4*a-5*b)) (2*a^2*(5*a-6*b)) (3*b^2) =
      30*a*(a-b)^2*(2*a^2-6*a*b+5*b^2) := by
  unfold det3
  grind

theorem secondPiece (a b : Int) :
    det3 (10*(2*a-3*b)) 5 10
      (5*a*(3*a-4*b)) (3*b) (5*b)
      (3*a^2*(4*a-5*b)) (2*b^2) (3*b^2) =
        -30*b*(a-b)^2*(2*a-b) := by
  unfold det3
  grind

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def wd (x : Int) : Int :=
  (1 - 42*x + 420*x^2 - 1680*x^3 + 3150*x^4 - 2772*x^5 + 924*x^6) % 479

def wu (x : Int) : Int :=
  (10 - 1638*x + 21378*x^2 - 94920*x^3 + 186060*x^4 - 166320*x^5 + 55440*x^6) % 479

def roots : List Int := [64, 163, 240, 317, 416]

def row (θ ξ : Int) : List Int :=
  match roots.filter (fun x => x != θ && x != ξ) with
  | [r,s,t] =>
    let a := 1-θ
    let b := 1-ξ
    let s1 := r+s+t
    let s2 := r*s+r*t+s*t
    let s3 := r*s*t
    let p := fun x => (x-r)*(x-s)*(x-t) % 479
    let ds := (12*ξ^5 - 15*s1*ξ^4 + 20*s2*ξ^3 - 30*s3*ξ^2) % 479
    let ns := (10*ξ^6 - 12*s1*ξ^5 + 15*s2*ξ^4 - 20*s3*ξ^3) % 479
    let dd := b^5*(2*a-b) % 479
    let nd := (-a^4*(2*a^2-6*a*b+5*b^2)) % 479
    let sd := wu θ * wd ξ % 479
    let sn := wu ξ * wd θ % 479
    let u := sn*ξ*p ξ % 479
    let v := sd*θ*p θ % 479
    let dp := (u*dd-v*nd) % 479
    let np := (ξ*u*dd-θ*v*nd) % 479
    let da := 60*θ*(θ*dp-np)*p θ % 479
    let na := (ns*dp-np*ds) % 479
    let ga := sd*dd*da % 479
    let gb := sd*nd*da % 479
    let gc := 60*sn*dd*na % 479
    let f1 := fun z => 20*z^3-30*b*z^2
    let f2 := fun z => 15*z^4-20*b*z^3
    let f3 := fun z => 12*z^5-15*b*z^4
    let g := det3
      (ga*30*a^2+gb*30*b^2-gc*b)
      (ga*20*a^3+gb*20*b^3-gc*b^2) (30*b^2)
      (ga*f1 a+gb*f1 b) (ga*f2 a+gb*f2 b) (f1 b)
      (ga*f2 a+gb*f2 b) (ga*f3 a+gb*f3 b) (f2 b)
    [dd,sd,dp,da,na,g%479]
  | _ => []

def gates : List (List Int) :=
  roots.flatMap fun θ => (roots.filter (fun x => x != θ)).map (row θ)

theorem rootCheck : roots.map (fun x => jacobi x % 479) = [0,0,0,0,0] := by decide

theorem allGates : gates.length = 20 ∧
    gates.all (fun r => r.length == 6 && r.all (fun n => n != 0)) = true ∧
    (List.range 6).map
      (fun j => gates.foldl (fun a r => (a * (r[j]?.getD 0)) % 479) 1)
      = [350,445,122,144,211,265] := by decide

theorem cutoff (r : Nat) (h : r + 6 + 3 ≤ 19) : r ≤ 10 := by omega

end ERK12.FiveHeadEarlyOutflow
