module
public import Init

@[expose] public section

namespace ERK12.FiveHeadActiveFourCubic

def roots : List Int := [52,81,91,101,130]

def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x*x+20*x-1

def residue (x rho : Int) : Int :=
  let rest := roots.filter (fun z => z != x && z != rho)
  (8*rest.foldl (fun a z => a*(x-z) % 181) 1 +
    4*rest.foldl (fun a z => a*(x-2*z) % 181) 1) % 181

def gates : List Int :=
  roots.flatMap (fun x => (roots.filter (· != x)).map (residue x))

theorem exactRoots :
    roots.Nodup ∧ roots.all (fun x => x != 0 && x != 1 &&
      jacobi x % 181 == 0) = true := by
  decide

theorem allGates : gates.length = 20 ∧ gates.all (· != 0) = true ∧
    gates.foldl (fun a b => a*b % 181) 1 = 78 := by
  decide

end ERK12.FiveHeadActiveFourCubic
