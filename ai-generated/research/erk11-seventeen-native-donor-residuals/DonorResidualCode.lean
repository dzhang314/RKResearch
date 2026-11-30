module

public import ClockMeshCode

@[expose] public section
namespace ERKPhysical.Donor
open Cards ClockMesh
set_option maxRecDepth 190000
set_option maxHeartbeats 0

def thetaIds : Array Nat := #[1802, 1304, 1304, 1304, 1304, 1304, 1804, 1806, 1808, 708, 710, 712, 10, 10]
def sigmaIds : Array Nat := #[1859, 1304, 1304, 13, 10, 1304, 1880, 1901, 1922, 752, 773, 1304, 731, 1304]
def schurIds : Array Nat := #[831, 795, 839, 800]
def donorNode : Array Nat := #[1304, 1304, 1304, 1304, 1304, 1304, 8, 0, 1, 2, 9, 5, 3, 3]
def shiftIds : Array (Array Nat) := #[#[1532, 1304, 1304, 1304, 1304, 1304, 1545, 1558, 1571, 1584, 434, 447, 679, 681], #[1599, 1304, 1304, 1304, 1304, 1304, 1612, 1625, 1638, 474, 487, 500, 685, 687], #[1653, 1304, 1304, 1304, 1304, 1304, 1666, 1679, 1692, 527, 540, 553, 691, 693], #[1707, 1304, 1304, 1304, 1304, 1304, 1720, 1733, 1746, 581, 594, 607, 697, 699], #[1761, 1304, 1304, 1304, 1304, 1304, 1774, 1787, 1800, 635, 648, 661, 703, 705]]
def choice : Array (Nat × Nat) := #[(12,1), (12,2), (11,2), (10,3), (10,4), (9,4)]
def qRef (i j : Nat) : Ref := some (shiftIds[i]!)[j]!
def thRef (j : Nat) : Ref := some thetaIds[j]!
def sgRef (j : Nat) : Ref := some sigmaIds[j]!
def lamRef (j : Nat) : Ref := arRef.mul (thRef j) (subR arRef (some donorNode[j]!) (some 3))
def adjRef (i j : Nat) : Ref := if i<3 then qRef i j else if i=3 then thRef j else qRef 3 j
def cbRef (i : Nat) : Ref := some schurIds[i]!
def rhsRef (i j : Nat) : Ref :=
  if i<3 then subR arRef (qRef (i+1) j) (arRef.mul (qRef (i+1) 13) (thRef j))
  else if i=3 then arRef.add (arRef.mul (cbRef 0) (lamRef j)) (arRef.mul (cbRef 1) (sgRef j))
  else arRef.add (arRef.add
    (subR arRef (qRef 4 j) (arRef.mul (qRef 4 13) (thRef j))) (arRef.mul (cbRef 2) (lamRef j)))
    (arRef.mul (cbRef 3) (sgRef j))

def lhsRef (i j : Nat) : Ref :=
  accum arRef (some zeroAddr) ((List.range (14-(j+1))).map fun d =>
    let k := j+1+d
    arRef.mul (adjRef i k) (some (idsA[k]!)[j]!))

def residualRef (i j : Nat) : Ref := subR arRef (lhsRef i j) (rhsRef i j)


theorem zeroOutput1 : residualRef 1 12=some 790 := by decide +kernel
#print axioms zeroOutput1
theorem zeroOutput2 : residualRef 2 12=some 793 := by decide +kernel
#print axioms zeroOutput2
theorem zeroOutput3 : residualRef 2 11=some 828 := by decide +kernel
#print axioms zeroOutput3
theorem zeroOutput4 : residualRef 3 10=some 904 := by decide +kernel
#print axioms zeroOutput4
theorem zeroOutput5 : residualRef 4 10=some 911 := by decide +kernel
#print axioms zeroOutput5
theorem zeroOutput6 : residualRef 4 9=some 1028 := by decide +kernel
#print axioms zeroOutput6
end ERKPhysical.Donor
