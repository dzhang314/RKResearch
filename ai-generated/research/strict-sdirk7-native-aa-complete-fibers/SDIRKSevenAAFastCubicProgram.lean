module
public import SDIRKSevenAACubicResidueProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gConst gRoot)

section Fast
variable {A : Type u} [Arithmetic A]

def normTapeRowUsing (P : Fin 2→Fin 3→A×A) (i j : Fin 3) : A :=
  let d := normTapePair i
  normTapeAffProd (P 0 d.1) (P 1 d.2) j ⊖ normTapeAffProd (P 0 d.2) (P 1 d.1) j

/-- These six pairs are read from both physical banks exactly once.
This is plain sharing, not a new determinant or new coefficient tape. -/
def normTapeDetShared (z u v : A) : A :=
  let p00 := normTapeAffine z u v 0 0
  let p01 := normTapeAffine z u v 0 1
  let p02 := normTapeAffine z u v 0 2
  let p10 := normTapeAffine z u v 1 0
  let p11 := normTapeAffine z u v 1 1
  let p12 := normTapeAffine z u v 1 2
  let P := fun j k=>if (j:Fin 2)=0 then
      if (k:Fin 3)=0 then p00 else if k=1 then p01 else p02
    else if k=0 then p10 else if k=1 then p11 else p12
  let M := normTapeRowUsing P
  M 0 0*(M 1 1*M 2 2 ⊖ M 1 2*M 2 1) ⊖
  M 0 1*(M 1 0*M 2 2 ⊖ M 1 2*M 2 0) +
  M 0 2*(M 1 0*M 2 1 ⊖ M 1 1*M 2 0)

theorem normTapeDetShared_eq (z u v : A) : normTapeDetShared z u v=normTapeDet z u v := rfl

def normTapeOfShared (z s w : A) : A :=
  letI : Arithmetic (A×A) := normQuadOps s w
  let q := normTapeDetShared (z,numR 0) (numR 0,numR 1) (s,-(numR 1:A))
  q.1⇈2+s*q.1*q.2+w*q.2⇈2

def jointNormTapeShared (z s w : A) : A :=
  let b := List.ofFn (fun i : Fin 4=>bihorner z s (bareCoeffs i))
  jointNormTape.coeffEvalTape w b + normTapeOfShared z s w

theorem jointNormTapeShared_eq (z s w : A) : jointNormTapeShared z s w=jointNormTape z s w := by
  simp only [jointNormTapeShared,jointNormTape,normTapeOfShared,normTapeOfChosen,normTapeDetShared_eq]

end Fast

def cubicNormShared (a : Spectral101Entry) (w : CubicResidueWitness) : CubicV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  jointNormTapeShared (gConst (res101Z a)) (gConst (res101S a)) (gRoot 1)

def cubicKUnitSharedPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  cubicVPad a (cubicNormShared a w*cubicWInvVec a w)==cubicVPad a (numR 1)

def cubicWitnessSharedPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  cubicQLeadPassed a w && cubicKUnitSharedPassed a w

theorem cubicWitnessSharedPassed_eq (a : Spectral101Entry) (w : CubicResidueWitness) :
    cubicWitnessSharedPassed a w=cubicWitnessPassed a w := by
  simp only [cubicWitnessSharedPassed,cubicWitnessPassed,cubicKUnitSharedPassed,
    cubicKUnitPassed,cubicNormShared,cubicNormValue,jointNormTapeShared_eq]

end RKResearch.Certified.MixedResidue.AAFour
end
