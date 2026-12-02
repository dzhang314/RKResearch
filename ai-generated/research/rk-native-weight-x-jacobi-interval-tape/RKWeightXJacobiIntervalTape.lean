module

public import RKGaussTwoRootPrimitiveDetTape

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

def weightXJacobiFloors : List Int :=
  [98535085798,304535726646,562025189752,801986582126,960190142948]

def weightXJacobiBracket (j : Nat) : I :=
  let a := weightXJacobiFloors[j]?.getD 0
  ⟨a,a+1,D⟩

def weightXJacobiNumerator (a : Int) : Int :=
  462*a^5-1260*a^4*D+1260*a^3*D^2-560*a^2*D^3+105*a*D^4-6*D^5

def weightXJacobiPairPrimitive (j a b : Nat) : I :=
  pairMomentTape (weightXJacobiBracket a) (weightXJacobiBracket b)
    (weightXJacobiBracket j) 30 20 15

def weightXJacobiTargetCheck (j : Nat) : Prop :=
  let t := weightXJacobiBracket j
  weightXJacobiNumerator t.lo * weightXJacobiNumerator t.hi < 0 ∧
  (List.range 5).all (fun a=>(List.range 5).all (fun b=>
    intervalExcludesZero (weightXJacobiPairPrimitive j a b)))=true

theorem weight_x_jacobi_rows_0 : weightXJacobiTargetCheck 0 := by unfold weightXJacobiTargetCheck; decide
theorem weight_x_jacobi_rows_1 : weightXJacobiTargetCheck 1 := by unfold weightXJacobiTargetCheck; decide
theorem weight_x_jacobi_rows_2 : weightXJacobiTargetCheck 2 := by unfold weightXJacobiTargetCheck; decide
theorem weight_x_jacobi_rows_3 : weightXJacobiTargetCheck 3 := by unfold weightXJacobiTargetCheck; decide
theorem weight_x_jacobi_rows_4 : weightXJacobiTargetCheck 4 := by unfold weightXJacobiTargetCheck; decide

#print axioms weight_x_jacobi_rows_0
#print axioms weight_x_jacobi_rows_1
#print axioms weight_x_jacobi_rows_2
#print axioms weight_x_jacobi_rows_3
#print axioms weight_x_jacobi_rows_4

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
