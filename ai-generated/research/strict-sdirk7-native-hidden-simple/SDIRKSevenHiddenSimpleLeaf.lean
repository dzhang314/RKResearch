module
public import SDIRKSevenHiddenSimpleData
public meta import SDIRKSevenHiddenSimpleData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 20000 in
theorem hiddenSimpleCheckedZ : hiddenSimplePassed false hiddenSimpleExactZ=true := by native_decide

set_option maxRecDepth 20000 in
theorem hiddenSimpleCheckedG : hiddenSimplePassed true hiddenSimpleExactG=true := by native_decide

#print axioms hiddenSimpleCheckedZ
#print axioms hiddenSimpleCheckedG
end RKResearch.Certified.MixedResidue.AAFour
end
