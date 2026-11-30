module

public import DonorTapeCode

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh

def q4Extra (j : Nat) : Ref :=
  arRef.add (subR arRef (lhsRef 4 j) (qRef 4 j))
    (arRef.mul (qRef 4 13) (thRef j))

theorem schurGuard :
    sgRef 12=some 731 ∧ lamRef 11=some 779 ∧
    noZero 731=true ∧ noZero 779=true := by decide +kernel

theorem schurRaw :
    divR arRef (lhsRef 3 12) (sgRef 12)=cbRef 1 ∧
    divR arRef (q4Extra 12) (sgRef 12)=cbRef 3 ∧
    divR arRef (lhsRef 3 11) (lamRef 11)=cbRef 0 ∧
    divR arRef (q4Extra 11) (lamRef 11)=cbRef 2 := by decide +kernel

theorem finalMask :
    thetaIds[13]! =oneAddr ∧
    sigmaIds[11]! =zeroAddr ∧ sigmaIds[13]! =zeroAddr := by decide +kernel

#print axioms schurGuard
#print axioms schurRaw
#print axioms finalMask
end ERKPhysical.Donor
