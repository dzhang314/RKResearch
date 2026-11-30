module
public import SDIRKSevenAALocalHornerDataSmall
public meta import SDIRKSevenAALocalHornerDataSmall

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem wholeZSmall_compiled :
    (wholeZW_Small.all fun t=>wholeZPassed t.1 t.2.1)=true := by native_decide

#print axioms wholeZSmall_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
