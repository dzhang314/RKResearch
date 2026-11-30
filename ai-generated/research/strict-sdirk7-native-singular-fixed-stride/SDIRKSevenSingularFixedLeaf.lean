module
public import SDIRKSevenSingularFixedData
public meta import SDIRKSevenSingularFixedData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fixedSingularCheckedZ1 : fixedSingularPass false false fixedSingularZ1=true := by native_decide
theorem fixedSingularCheckedZ2 : fixedSingularPass false true fixedSingularZ2=true := by native_decide
theorem fixedSingularCheckedA1 : fixedSingularPass true false fixedSingularA1=true := by native_decide
theorem fixedSingularCheckedA2 : fixedSingularPass true true fixedSingularA2=true := by native_decide

#print axioms fixedSingularCheckedZ1
#print axioms fixedSingularCheckedZ2
#print axioms fixedSingularCheckedA1
#print axioms fixedSingularCheckedA2
end RKResearch.Certified.MixedResidue.AAFour
end
