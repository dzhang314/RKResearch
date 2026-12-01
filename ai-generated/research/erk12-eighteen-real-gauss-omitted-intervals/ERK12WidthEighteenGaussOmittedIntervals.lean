module
public import Init

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

/-- An integer interval with common positive denominator. All
arithmetic in this finite receipt is exact, without machine floats. -/
structure I where
  lo : Int
  hi : Int
  den : Int
  deriving DecidableEq

def D : Int := 1000000000000

def floors : List Int :=
  [33765242898,169395306766,380690406958,619309593041,830604693233,966234757101]

def root (j : Nat) : I :=
  let a := floors[j]?.getD 0
  ⟨a,a+1,D⟩

def point (n : Int) : I := ⟨n,n,1⟩

def add (a b : I) : I :=
  ⟨a.lo*b.den + b.lo*a.den, a.hi*b.den + b.hi*a.den, a.den*b.den⟩

def neg (a : I) : I := ⟨-a.hi,-a.lo,a.den⟩

def mul (a b : I) : I :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min p q) (min r t), max (max p q) (max r t), a.den*b.den⟩

def legendreNumerator (a : Int) : Int :=
    924*a^6 - 2772*a^5*D + 3150*a^4*D^2 - 1680*a^3*D^3
    +420*a^2*D^4 -42*a*D^5 + D^6

def factor (a : I) (coeff : List I) : List I :=
  (point 0 :: coeff).zipWith add (coeff.map (mul (neg a)) ++ [point 0])

def eval (x : I) (coeff : List I) : I :=
  coeff.foldr (fun z rest=>add z (mul x rest)) (point 0)

def rootSubsets (xs : List Nat) : List (List Nat) :=
  xs.foldr (fun x old=>old ++ old.map (x :: ·)) [[]]

def factorsAt (j : Nat) : List (List Nat) :=
  (rootSubsets ((List.range 6).filter (· != j))).filter (fun n=>n.length<=4)

/-- This encloses sixty times the ordinary primitive J[X P](x). -/
def primitive60 (j : Nat) (S : List Nat) : I :=
  let x := root j
  let pol := S.foldl (fun coeff i=>factor (root i) coeff) [point 1]
  let norm := (List.range pol.length).zipWith
    (fun k a=>mul (point (Int.ofNat (60/(k+2)))) a) pol
  mul (mul x x) (eval x norm)

def strongSign (x : I) : Int :=
  if x.lo*100000>x.den*60 then 1 else if x.hi*100000 < -(x.den*60) then -1 else 0

def targetChecks (j : Nat) : Prop :=
  let x := root j
  let signs := (factorsAt j).map (fun S=>strongSign (primitive60 j S))
  0<x.lo ∧ x.lo<x.hi ∧ x.hi<x.den ∧
  legendreNumerator x.lo * legendreNumerator x.hi < 0 ∧
  (factorsAt j).length = 31 ∧ signs.all (· != 0)=true

theorem root_bracket_0 : targetChecks 0 := by unfold targetChecks; decide
theorem root_bracket_1 : targetChecks 1 := by unfold targetChecks; decide
theorem root_bracket_2 : targetChecks 2 := by unfold targetChecks; decide
theorem root_bracket_3 : targetChecks 3 := by unfold targetChecks; decide
theorem root_bracket_4 : targetChecks 4 := by unfold targetChecks; decide
theorem root_bracket_5 : targetChecks 5 := by unfold targetChecks; decide

theorem sign_counts :
    (List.range 6).map (fun j=>
      let signs := (factorsAt j).map (fun S=>strongSign (primitive60 j S))
      ((signs.filter (· == 1)).length,(signs.filter (· == -1)).length))=
      [(16,15),(15,16),(16,15),(16,15),(18,13),(24,7)] := by decide

#print axioms root_bracket_0
#print axioms root_bracket_1
#print axioms root_bracket_2
#print axioms root_bracket_3
#print axioms root_bracket_4
#print axioms root_bracket_5
#print axioms sign_counts

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
