module
public import SDIRKSevenNormalizedVector

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Compact samples for the two degree-one spectral components. The
same executable identity can take a higher-degree coefficient quotient. -/
structure CubicResidueWitness where
  qLeadInv : String
  kInverse : List String

def cubicWitness0 : CubicResidueWitness := ⟨"58", ["44", "5c", "58"]⟩
def cubicWitness1 : CubicResidueWitness := ⟨"3e", ["12", "10", "5f"]⟩

end RKResearch.Certified.MixedResidue.AAFour
end
