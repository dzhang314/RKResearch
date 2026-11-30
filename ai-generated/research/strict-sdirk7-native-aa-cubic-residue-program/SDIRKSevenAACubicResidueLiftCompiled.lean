module
public import SDIRKSevenAACubicResidueSound
public import SDIRKSevenAACubicResidueCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift

noncomputable section

def HasLiteralCubicUnit (a : Spectral101Entry) : Prop :=
  ∃ i : AAFactorE a,
    i*aaQColumn (aaFactorActualZ a) (aaFactorS a) (Fin.last 3)=1 ∧
    let q := finiteMonic (aaQColumn (aaFactorActualZ a) (aaFactorS a)) i
    let M := MonicQuotient.Q q
    IsUnit (aaCubicNormUnit (algebraMap (AAFactorE a) M (aaFactorActualZ a))
      (algebraMap (AAFactorE a) M (aaFactorS a)) (MonicQuotient.root q))

theorem cubicWitness0_unit : HasLiteralCubicUnit spectral101Entry0 :=
  cubicKUnit_sound _ _ cubicWitness0_compiled

theorem cubicWitness1_unit : HasLiteralCubicUnit spectral101Entry1 :=
  cubicKUnit_sound _ _ cubicWitness1_compiled

#print axioms cubicWitness0_unit
#print axioms cubicWitness1_unit

end
end RKResearch.Certified.MixedResidue.AAFour
end
