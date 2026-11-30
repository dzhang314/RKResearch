module
public import SDIRKSevenAAFullLocalData
public meta import SDIRKSevenAAFullLocalData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem wholeMedFast_compiled :
    (wholeMedCheckedRows.all fun t=>wholeZFastTest t.1.1 t.2 t.1.2.1)=true := by native_decide

#print axioms wholeMedFast_compiled

end RKResearch.Certified.MixedResidue.AAFour
end
