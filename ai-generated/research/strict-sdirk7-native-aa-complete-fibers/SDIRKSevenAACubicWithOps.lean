module
public import SDIRKSevenAANormBanksShared
public import SDIRKSevenFastResidueProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (gConst gRoot normalizedVec gOps)

def cubicWithOps (a : Spectral101Entry) (ops : Arithmetic (Spectral101V a)) (r : CubicResidueWitness) : Bool :=
  letI : Arithmetic (Spectral101V a) := ops
  let b := fun i : Fin 4=>bihorner (res101Z a) (res101S a) (qCoeffs i)
  let i := cubicQInverse a r
  letI : Arithmetic (CubicV a) := gOps (res101Zero a) (normalizedVec b i)
  let G := jointNormTapeBanks (gConst (res101Z a)) (gConst (res101S a)) (gRoot 1)
  res101EqualOne a (i*b (Fin.last 3)) &&
    (cubicVPad a (G*cubicWInvVec a r)==cubicVPad a (numR 1))

abbrev cubicFastPassed (a : Spectral101Entry) (iv : List Nat) (r : CubicResidueWitness) : Bool :=
  cubicWithOps a (fastRes101Ops a iv) r

end RKResearch.Certified.MixedResidue.AAFour
end
