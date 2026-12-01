module
public import Init

@[expose] public section

namespace ERK12.FiveHeadDelayedOutflow

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

theorem determinantFirst (a b : Int) :
    det3 10 5 (10*(2*b-3*a))
      (5*a) (3*a) (5*b*(3*b-4*a))
      (3*a^2) (2*a^2) (3*b^2*(4*b-5*a)) =
        -30*a*(a-2*b)*(a-b)^2 := by
  unfold det3
  grind

theorem determinantSecond (a b : Int) :
    det3 10 (5*(3*b-4*a)) (10*(2*b-3*a))
      (5*a) (3*b*(4*b-5*a)) (5*b*(3*b-4*a))
      (3*a^2) (2*b^2*(5*b-6*a)) (3*b^2*(4*b-5*a)) =
        -30*b*(a-b)^2*(5*a^2-6*a*b+2*b^2) := by
  unfold det3
  grind

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def wd (x : Int) : Int :=
  (1 - 42*x + 420*x^2 - 1680*x^3 + 3150*x^4 - 2772*x^5 + 924*x^6) % 479

def wu (x : Int) : Int :=
  (10 - 1638*x + 21378*x^2 - 94920*x^3 + 186060*x^4 - 166320*x^5 + 55440*x^6) % 479

def roots : List Int := [64, 163, 240, 317, 416]

def row (θ x : Int) : Int × Int :=
  match roots.filter (fun a => a != θ && a != x) with
  | [q,r,s] =>
    let s1 := q+r+s
    let s2 := q*r+q*s+r*s
    let s3 := q*r*s
    let dstar := (12*x^5 - 15*s1*x^4 + 20*s2*x^3 - 30*s3*x^2) % 479
    let nstar := (10*x^6 - 12*s1*x^5 + 15*s2*x^4 - 20*s3*x^3) % 479
    let p := fun y => (y-q)*(y-r)*(y-s)
    let u := (x*(x*dstar-nstar)*p x*wu x*wd θ) % 479
    let d := (θ*(θ*dstar-nstar)*p θ*wu θ*wd x) % 479
    let a := 1-θ
    let b := 1-x
    (d, (-d*a^5*(a-2*b) + u*b^4*(5*a^2-6*a*b+2*b^2)) % 479)
  | _ => (0,0)

def gates : List (Int × Int) :=
  roots.flatMap fun θ => (roots.filter (fun x => x != θ)).map (row θ)

theorem rootCheck : roots.map (fun x => jacobi x % 479) = [0,0,0,0,0] := by decide

theorem weightChecks :
    roots.foldl (fun p x => p * wu x % 479) 1 = 116 ∧
    roots.foldl (fun p x => p * wd x % 479) 1 = 317 := by decide

theorem allGates : gates.length = 20 ∧
    gates.all (fun (d,g) => d != 0 && g != 0) = true ∧
    gates.foldl (fun (a,b) (d,g) => (a*d % 479,b*g % 479)) (1,1)
      = (210,307) := by decide

theorem cutoff (i : Nat) (h : i + 6 + 3 ≤ 19) : i ≤ 10 := by omega

end ERK12.FiveHeadDelayedOutflow
