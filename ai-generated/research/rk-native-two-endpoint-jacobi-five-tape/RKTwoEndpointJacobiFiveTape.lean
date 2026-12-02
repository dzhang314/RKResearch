module

public import RKGaussTwoRootPrimitiveDetTape

@[expose] public section

/-! # Exact integer root brackets and affine pair determinants for weight X(1-X) -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

def twoEndpointFloors : List Int :=
  [84888051860,265575603264,500000000000,734424396735,915111948139]

def twoEndpointBracket (j : Nat) : I :=
  let a := twoEndpointFloors[j]?.getD 0
  ⟨a-(if j=2 then 1 else 0),a+1,D⟩

def twoEndpointNumerator (a : Int) : Int :=
  132*a^5-330*a^4*D+300*a^3*D^2-120*a^2*D^3+20*a*D^4-D^5

def twoEndpointPairDet (j a b : Nat) : I :=
  let x := twoEndpointBracket j
  let u := twoEndpointBracket a
  let v := twoEndpointBracket b
  let m₁ := pairMomentTape u v x 30 20 15
  let m₂ := pairMomentTape u v x 20 15 12
  let m₃ := pairMomentTape u v x 15 12 10
  add (mul m₁ m₃) (neg (mul m₂ m₂))

def twoEndpointTargetCheck (j : Nat) : Prop :=
  let t := twoEndpointBracket j
  twoEndpointNumerator t.lo*twoEndpointNumerator t.hi<0 ∧
  (List.range 5).all (fun a=>(List.range 5).all (fun b=>
    intervalExcludesZero (twoEndpointPairDet j a b)))=true

theorem two_endpoint_rows_0 : twoEndpointTargetCheck 0 := by unfold twoEndpointTargetCheck; decide
theorem two_endpoint_rows_1 : twoEndpointTargetCheck 1 := by unfold twoEndpointTargetCheck; decide
theorem two_endpoint_rows_2 : twoEndpointTargetCheck 2 := by unfold twoEndpointTargetCheck; decide
theorem two_endpoint_rows_3 : twoEndpointTargetCheck 3 := by unfold twoEndpointTargetCheck; decide
theorem two_endpoint_rows_4 : twoEndpointTargetCheck 4 := by unfold twoEndpointTargetCheck; decide

#print axioms two_endpoint_rows_0
#print axioms two_endpoint_rows_1
#print axioms two_endpoint_rows_2
#print axioms two_endpoint_rows_3
#print axioms two_endpoint_rows_4

end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
