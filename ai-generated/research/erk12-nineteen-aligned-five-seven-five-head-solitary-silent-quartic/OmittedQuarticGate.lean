module
public import Init

@[expose] public section

namespace ERK12.FiveHeadSilentQuartic

def roots : List Int := [52,81,91,101,130]

def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x*x+20*x-1

def residue (x : Int) : Int :=
  let rest := roots.filter (· != x)
  (16*rest.foldl (fun a z => a*(x-z) % 181) 1 +
    4*rest.foldl (fun a z => a*(x-2*z) % 181) 1) % 181

theorem exactRoots :
    roots.Nodup ∧ roots.all (fun x => x != 0 && x != 1 &&
      jacobi x % 181 == 0) = true := by
  decide

theorem exactOmittedQuartic :
    (roots.map residue).all (· != 0) = true ∧
      (roots.map residue).foldl (fun a b => a*b % 181) 1 = 101 := by
  decide

theorem honestMomentCost (j : Nat) (h : j ≤ 4) :
    j + 1 ≤ 5 ∧ 5 + 1 ≤ 6 := by
  omega

end ERK12.FiveHeadSilentQuartic
