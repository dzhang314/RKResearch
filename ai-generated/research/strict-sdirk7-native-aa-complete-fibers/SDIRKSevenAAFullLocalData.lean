module
public import SDIRKSevenAALocalHornerDataSmall
public import SDIRKSevenAALocalHornerDataMedA
public import SDIRKSevenAALocalHornerDataMedB
public import SDIRKSevenAALocalHornerDataD175
public import SDIRKSevenAALocalHornerDataD283
public import SDIRKSevenAALocalHornerDataD1012
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAACubicWithOps

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def wholeMedCheckedRows :=
  (wholeZW_MedA++wholeZW_MedB).zip [fastRecip9,fastRecip10,fastRecip11,fastRecip12,fastRecip13]

end RKResearch.Certified.MixedResidue.AAFour
end
