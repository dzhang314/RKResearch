module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineCubicOriginGates

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def clearedPrimitive (a b y : Int) : Int :=
  let u := (1-a)*(1-b)
  let v := a+b-2
  30*u*y^2 + 20*(v-u)*y^3 + 15*(1-v)*y^4 - 12*y^5

def roots : List Int := [64, 163, 240, 317, 416]

def residues : List Int :=
  roots.flatMap fun a => roots.flatMap fun b =>
    if a < b then
      (roots.filter fun x => (x+a-1) % 479 != 0 && (x+b-1) % 479 != 0).map
        (fun x => clearedPrimitive a b x % 479)
    else []

theorem allRootResidues : roots.map (fun x => jacobi x % 479) = [0,0,0,0,0] := by
  decide

theorem allGates : residues.length = 30 ∧
    residues.all (fun x => x != 0) = true ∧
    residues.foldl (fun p x => (p*x) % 479) 1 = 354 := by decide

theorem costs :
    3 + 1 + 1 = 5 ∧ 3 + 1 = 4 ∧ 4 + 1 + 1 = 6 ∧
    1 + 1 + 1 = 3 ∧ 5 + 6 = 11 := by decide

theorem counts (n : Nat) (h : 13 ≤ n) (budget : n + 6 ≤ 19) : n = 13 := by omega

end ERK12.FiveHeadAffineCubicOriginGates
