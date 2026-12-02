module

public import ERK12WidthEighteenGaussOmittedIntervals

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

/-- The three normalized monomial moments of (X-a)(X-b) at x
use the fixed integer triples (30,20,15), (20,15,12),
and (15,12,10), respectively. -/
def pairMomentTape (a b x : I) (r t v : Int) : I :=
  add (add (mul (point r) (mul a b)) (neg (mul (point t) (mul (add a b) x))))
    (mul (point v) (mul x x))

def pairMomentDetTape (j a b : Nat) : I :=
  let x := root j
  let u := root a
  let v := root b
  let n₁ := pairMomentTape u v x 30 20 15
  let n₂ := pairMomentTape u v x 20 15 12
  let n₃ := pairMomentTape u v x 15 12 10
  add (mul n₁ n₃) (neg (mul n₂ n₂))

def intervalExcludesZero (z : I) : Bool :=
  decide (0<z.lo ∨ z.hi<0)

def pairMomentTargetCheck (j : Nat) : Prop :=
  (List.range 6).all (fun a=>(List.range 6).all
    (fun b=>intervalExcludesZero (pairMomentDetTape j a b)))=true

theorem pair_moment_rows_0 : pairMomentTargetCheck 0 := by unfold pairMomentTargetCheck; decide
theorem pair_moment_rows_1 : pairMomentTargetCheck 1 := by unfold pairMomentTargetCheck; decide
theorem pair_moment_rows_2 : pairMomentTargetCheck 2 := by unfold pairMomentTargetCheck; decide
theorem pair_moment_rows_3 : pairMomentTargetCheck 3 := by unfold pairMomentTargetCheck; decide
theorem pair_moment_rows_4 : pairMomentTargetCheck 4 := by unfold pairMomentTargetCheck; decide
theorem pair_moment_rows_5 : pairMomentTargetCheck 5 := by unfold pairMomentTargetCheck; decide

#print axioms pair_moment_rows_0
#print axioms pair_moment_rows_1
#print axioms pair_moment_rows_2
#print axioms pair_moment_rows_3
#print axioms pair_moment_rows_4
#print axioms pair_moment_rows_5

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
