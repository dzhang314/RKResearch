module
public import SDIRKSevenAALocalHornerDataSmall
public import SDIRKSevenAANormBanksShared
public meta import SDIRKSevenAALocalHornerDataSmall
public meta import SDIRKSevenAANormBanksShared

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem cubicBanksLow_compiled :
    ((wholeZW_Small.take 7).all fun t=>cubicWitnessBanksPassed t.1 t.2.2)=true := by native_decide

#print axioms cubicBanksLow_compiled

end RKResearch.Certified.MixedResidue.AAFour
end
