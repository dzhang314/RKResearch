module

public import RKGaussTwoRootPrimitiveDetTape

@[expose] public section

/-! # Exact ordinary primitive intervals for every quartic Gauss hull -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

/-- All fifteen four-element sublists, without omitting the
primitive target from the possible factor indices. -/
def quarticContactFactors : List (List Nat) :=
  (rootSubsets (List.range 6)).filter (fun xs=>decide (xs.length=4))

def quarticContactChecks (j : Nat) : Prop :=
  quarticContactFactors.length=15 ∧
    (quarticContactFactors.map (fun xs=>intervalExcludesZero (primitive60 j xs))).all id=true

theorem quartic_contact_0 : quarticContactChecks 0 := by unfold quarticContactChecks; decide
theorem quartic_contact_1 : quarticContactChecks 1 := by unfold quarticContactChecks; decide
theorem quartic_contact_2 : quarticContactChecks 2 := by unfold quarticContactChecks; decide
theorem quartic_contact_3 : quarticContactChecks 3 := by unfold quarticContactChecks; decide
theorem quartic_contact_4 : quarticContactChecks 4 := by unfold quarticContactChecks; decide
theorem quartic_contact_5 : quarticContactChecks 5 := by unfold quarticContactChecks; decide

#print axioms quartic_contact_0
#print axioms quartic_contact_1
#print axioms quartic_contact_2
#print axioms quartic_contact_3
#print axioms quartic_contact_4
#print axioms quartic_contact_5

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
