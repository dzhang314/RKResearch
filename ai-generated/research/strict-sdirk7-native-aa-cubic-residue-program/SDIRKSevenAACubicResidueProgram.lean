module
public import SDIRKSevenAACubicResidueData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

def cubicQVector (a : Spectral101Entry) (i : Fin 4) : Spectral101V a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  bihorner (res101Z a) (res101S a) (qCoeffs i)

def cubicQInverse (a : Spectral101Entry) (w : CubicResidueWitness) : Spectral101V a :=
  aaFLeadInvV a w.qLeadInv

def cubicQLeadPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  res101EqualOne a (cubicQInverse a w*cubicQVector a (Fin.last 3))

abbrev CubicV (a : Spectral101Entry) := TowerVector.Vec (Spectral101V a) 2

@[implicit_reducible] def cubicVOps (a : Spectral101Entry) (w : CubicResidueWitness) : Arithmetic (CubicV a) :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  gOps (res101Zero a) (normalizedVec (cubicQVector a) (cubicQInverse a w))

def cubicWInvVec (a : Spectral101Entry) (w : CubicResidueWitness) : CubicV a :=
  ⟨(w.kInverse.take 3).map (aaFLeadInvV a),by rw [List.length_map,List.length_take]; omega⟩

def cubicNormValue (a : Spectral101Entry) (w : CubicResidueWitness) : CubicV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  jointNormTape (gConst (res101Z a)) (gConst (res101S a)) (gRoot 1)

def cubicVPad (a : Spectral101Entry) (x : CubicV a) : List (List Nat) :=
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := res101Ops a
  (fill x).map fill

def cubicKUnitPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (CubicV a) := cubicVOps a w
  cubicVPad a (cubicNormValue a w*cubicWInvVec a w)==cubicVPad a (numR 1)

def cubicWitnessPassed (a : Spectral101Entry) (w : CubicResidueWitness) : Bool :=
  cubicQLeadPassed a w && cubicKUnitPassed a w

end RKResearch.Certified.MixedResidue.AAFour
end
