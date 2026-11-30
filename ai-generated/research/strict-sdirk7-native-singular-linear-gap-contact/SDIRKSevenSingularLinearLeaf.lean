module
public import SDIRKSevenSingularLinearProgram
public meta import SDIRKSevenSingularLinearProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem singularLinearTailZ : singularLinearTailCheck false=true := by native_decide
theorem singularLinearTailA : singularLinearTailCheck true=true := by native_decide
theorem singularLinearTail_checked (front : Bool) : singularLinearTailCheck front=true := by
  cases front
  · exact singularLinearTailZ
  · exact singularLinearTailA

#print axioms singularLinearTail_checked
end RKResearch.Certified.MixedResidue.AAFour
end
