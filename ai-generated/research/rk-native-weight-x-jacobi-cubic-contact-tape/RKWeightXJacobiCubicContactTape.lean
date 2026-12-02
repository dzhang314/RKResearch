module

public import RKWeightXJacobiIntervalTape

@[expose] public section

/-! # Exact cubic products at the weight-X Jacobi-five roots -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

/-- Interval for sixty times the first primitive after stripping the
target squared. Both three-factor and target choices are ordered. -/
def weightXCubicMomentAt (a b c x : I) : I :=
  let x2 := mul x x
  add (add (neg (mul (point 30) (mul (mul a b) c)))
      (mul (point 20) (mul (add (add (mul a b) (mul a c)) (mul b c)) x)))
    (add (neg (mul (point 15) (mul (add (add a b) c) x2)))
      (mul (point 12) (mul x2 x)))

def weightXCubicMomentTape (j a b c : Nat) : I :=
  weightXCubicMomentAt (weightXJacobiBracket a) (weightXJacobiBracket b)
    (weightXJacobiBracket c) (weightXJacobiBracket j)

def weightXCubicTargetCheck (j : Nat) : Prop :=
  (List.range 5).all (fun a=>(List.range 5).all (fun b=>(List.range 5).all
    (fun c=>intervalExcludesZero (weightXCubicMomentTape j a b c))))=true

theorem weight_x_cubic_contact_0 : weightXCubicTargetCheck 0 := by unfold weightXCubicTargetCheck; decide +kernel
theorem weight_x_cubic_contact_1 : weightXCubicTargetCheck 1 := by unfold weightXCubicTargetCheck; decide +kernel
theorem weight_x_cubic_contact_2 : weightXCubicTargetCheck 2 := by unfold weightXCubicTargetCheck; decide +kernel
theorem weight_x_cubic_contact_3 : weightXCubicTargetCheck 3 := by unfold weightXCubicTargetCheck; decide +kernel
theorem weight_x_cubic_contact_4 : weightXCubicTargetCheck 4 := by unfold weightXCubicTargetCheck; decide +kernel

#print axioms weight_x_cubic_contact_0
#print axioms weight_x_cubic_contact_1
#print axioms weight_x_cubic_contact_2
#print axioms weight_x_cubic_contact_3
#print axioms weight_x_cubic_contact_4

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
