module

public import Init

@[expose] public section
namespace RKResearch.ERK12TerminalPairComplete

/- Integer coefficient checks of the cleared primitive identities.
   The variable orders are fixed independently in each identity. -/
abbrev Term := List Nat × Int
abbrev Poly := List Term

def c (n : Int) : Poly := [([0,0,0,0],n)]

def v (j : Nat) : Poly :=
  [((List.range 4).map fun i => if i == j then 1 else 0,1)]

def add (p q : Poly) : Poly := p ++ q

def neg (p : Poly) : Poly := p.map fun (m,k) => (m,-k)

def sub (p q : Poly) : Poly := add p (neg q)

def mul (p q : Poly) : Poly :=
  p.flatMap fun (m,k) => q.map fun (n,l) => (List.zipWith Nat.add m n,k*l)

def coeff (p : Poly) (m : List Nat) : Int :=
  p.foldl (fun a (n,k) => if n == m then a+k else a) 0

def equal (p q : Poly) : Bool :=
  (p++q).all fun (m,_) => coeff p m == coeff q m

def zeroClockQuadratic : Bool :=
  let y := v 0
  let t := v 1
  let twoYMinusThreeT := sub (mul (c 2) y) (mul (c 3) t)
  equal (add (mul y twoYMinusThreeT) (mul t y)) (mul (mul (c 2) y) (sub y t))

def interpolateDifference : Bool :=
  let a := v 0
  let d := v 1
  equal (sub (add d a) (mul a (add d (c 1)))) (mul (sub (c 1) a) d)

def affineCoefficientDet : Bool :=
  let p := v 0
  let q := v 1
  let s := sub (c (-1)) p
  let t := sub (c (-1)) q
  equal (sub (mul s q) (mul t p)) (sub p q)

def zeroSecondCubic : Bool :=
  let y := v 0
  let t := v 1
  let beta := v 2
  let factor := sub (mul (c 2) y) (mul (c 3) t)
  equal
    (add (mul factor (add t (mul (mul (c 2) beta) y))) (mul (c 3) (mul t t)))
    (mul (mul (c 2) y) (add t (mul beta factor)))

def threeSiteDifference : Bool :=
  let a := v 0
  let b := v 1
  let x := v 2
  let c₀ := v 3
  -- Fourth variable supplies a common value at the last two sites;
  -- the first value is set to 1 by linearity.
  equal
    (add (sub (sub b x) (mul c₀ (sub a x))) (mul c₀ (sub a b)))
    (mul (sub (c 1) c₀) (sub b x))

theorem scalarClears :
    zeroClockQuadratic = true ∧ interpolateDifference = true ∧
    affineCoefficientDet = true ∧ zeroSecondCubic = true ∧
    threeSiteDifference = true := by decide

theorem actualTailBudget :
    18-5=13 ∧ 12-1-6=5 ∧ 12-1-1-6=4 ∧ 12-3-1=8 := by decide

end RKResearch.ERK12TerminalPairComplete

#print axioms RKResearch.ERK12TerminalPairComplete.scalarClears
#print axioms RKResearch.ERK12TerminalPairComplete.actualTailBudget
