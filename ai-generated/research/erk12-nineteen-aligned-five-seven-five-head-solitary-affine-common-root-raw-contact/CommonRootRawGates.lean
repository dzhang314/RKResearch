module
public import Init

@[expose] public section

namespace ERK12.FiveHeadCommonRootRawGates

def roots : List Int := [64, 163, 240, 317, 416]

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def clearEval (s1 s2 s3 n d : Int) : Int :=
  n^3 - s1*n^2*d + s2*n*d^2 - s3*d^3

def row (θ x : Int) : Int × Int × Int :=
  match roots.filter (fun a => a != θ && a != x) with
  | [a,b,c] =>
    let s1 := a+b+c
    let s2 := a*b+a*c+b*c
    let s3 := a*b*c
    let d := (12*x^5 - 15*s1*x^4 + 20*s2*x^3 - 30*s3*x^2) % 479
    let n := (10*x^6 - 12*s1*x^5 + 15*s2*x^4 - 20*s3*x^3) % 479
    (d, (n-x*d) % 479,
      (8*clearEval s1 s2 s3 n d + 4*clearEval s1 s2 s3 n (2*d)) % 479)
  | _ => (0,0,0)

def checks : List (Int × Int × Int) :=
  roots.flatMap fun θ => (roots.filter (fun x => x != θ)).map (row θ)

theorem allRoots : roots.map (fun x => jacobi x % 479) = [0,0,0,0,0] := by
  decide

theorem allChecks : checks.length = 20 ∧
    checks.all (fun (d,c,g) => d != 0 && c != 0 && g != 0) = true ∧
    checks.foldl (fun (d,c,g) (a,b,e) => (d*a % 479,c*b % 479,g*e % 479))
      (1,1,1) = (6,465,449) := by decide

theorem trueGrades :
    3 + 2 + 1 = 6 ∧ 2 + 3 + 1 + 5 = 11 ∧ 5 + 1 + 5 = 11 := by decide

theorem unitPrimitive : (22 - 66 + 75 - 40 + 10 - 1 : Int) = 0 := by decide

end ERK12.FiveHeadCommonRootRawGates
