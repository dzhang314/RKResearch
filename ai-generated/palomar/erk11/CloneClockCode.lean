module

public import ClockMeshCode

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def freshIds : Array Nat := #[125, 7]
def etaIds : Array Nat := #[4135, 5293]
def oldNodeIds : Array (Array Nat) := #[#[1304, 8, 0, 1, 2, 9, 5, 3], #[1304, 8, 0, 1, 2, 9, 5, 3, 125]]
def liftedHIds : Array (Array Nat) := #[#[3366, 1304, 1304, 1304, 1304, 1304, 3379, 3392, 3405, 3418, 3431, 3444, 3458, 3458], #[4299, 1304, 1304, 1304, 1304, 1304, 4314, 4329, 4344, 4359, 4374, 4389, 4420, 4420, 4419]]
def ThetaIds : Array (Array Nat) := #[#[1802, 1304, 1304, 1304, 1304, 1304, 1804, 1806, 1808, 708, 710, 712, 10, 10], #[4276, 1304, 1304, 1304, 1304, 1304, 4277, 4278, 4279, 4280, 4281, 4282, 4283, 4283, 10], #[5463, 1304, 1304, 1304, 1304, 1304, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5470, 5471, 10]]
/-- Standard cardinal interpolation through the actual old scalar sites. -/
def ordinaryNodeCard (nodes : List Ref) (k : Nat) : List Ref :=
  poly arRef (leaveOut nodes k)
def omDen (nodes : List Ref) (k : Nat) : Ref :=
  arRef.inv (ev arRef nodes[k]! (ordinaryNodeCard nodes k))
def scalarInterpolate (r k : Nat) : Ref :=
  let nodes:=refs (oldNodeIds[r]!)
  arRef.mul (omDen nodes k)
    (ev arRef (some freshIds[r]!) (ordinaryNodeCard nodes k))
def physicalLift (f : Nat→Ref) (j : Nat) : Ref :=
  if j=0 then f 0 else if j<6 then some zeroAddr
  else if j=12 || j=13 then arRef.mul (arRef.lit 1 2) (f 7)
  else if j>=14 then f (j-6)
  else f (j-5)
def hCode (r j : Nat) : Ref := physicalLift (scalarInterpolate r) j

/-- The actual first barycentric null, including its two unit reads
on the physical repeated columns. The second null is e_x−h_x below. -/
def firstTheta (j : Nat) : Ref :=
  let nodes:=refs (oldNodeIds[0]!)
  if j=12 || j=13 then some oneAddr
  else if 0<j && j<6 then some zeroAddr
  else divR arRef (arRef.mul (arRef.lit 2 1)
      (omDen nodes (if j=0 then 0 else j-5))) (omDen nodes 7)
def cloneTap (r j : Nat) : Ref :=
  let taps:=(List.range (14+r-(j+1))).map fun k =>
    let i:=j+1+k
    arRef.mul (some (liftedHIds[r]!)[i]!) (some (idsA[i]!)[j]!)
  arRef.add (accum arRef (some zeroAddr) taps)
    (arRef.mul (some etaIds[r]!) (some (ThetaIds[r]!)[j]!))

theorem theta14Gate :
   (List.range 14).all (fun j=>decide (firstTheta j=some (ThetaIds[0]!)[j]!))=true :=
  by decide +kernel
theorem theta15Gate :
  (List.range 14).all (fun j=>decide (arRef.neg (some (liftedHIds[0]!)[j]!)=some (ThetaIds[1]!)[j]!))=true ∧
   (ThetaIds[1]!)[14]! = oneAddr := by decide +kernel
#print axioms theta14Gate
#print axioms theta15Gate

theorem cloneTapGate0 :
    (List.range 14).all (fun j=>decide (cloneTap 0 j=some (idsA[14]!)[j]!))=true :=
  by decide +kernel
#print axioms cloneTapGate0

theorem cloneTapGate1 :
    (List.range 15).all (fun j=>decide (cloneTap 1 j=some (idsA[15]!)[j]!))=true :=
  by decide +kernel
#print axioms cloneTapGate1

theorem liftGate0At0 :
    (List.range 4).all (fun j=>decide (hCode 0 (0+j)=some (liftedHIds[0]!)[0+j]!))=true :=
  by decide +kernel
#print axioms liftGate0At0

theorem liftGate0At4 :
    (List.range 4).all (fun j=>decide (hCode 0 (4+j)=some (liftedHIds[0]!)[4+j]!))=true :=
  by decide +kernel
#print axioms liftGate0At4

theorem liftGate0At8 :
    (List.range 4).all (fun j=>decide (hCode 0 (8+j)=some (liftedHIds[0]!)[8+j]!))=true :=
  by decide +kernel
#print axioms liftGate0At8

theorem liftGate0At12 :
    (List.range 2).all (fun j=>decide (hCode 0 (12+j)=some (liftedHIds[0]!)[12+j]!))=true :=
  by decide +kernel
#print axioms liftGate0At12

theorem liftGate1At0 :
    (List.range 4).all (fun j=>decide (hCode 1 (0+j)=some (liftedHIds[1]!)[0+j]!))=true :=
  by decide +kernel
#print axioms liftGate1At0

theorem liftGate1At4 :
    (List.range 4).all (fun j=>decide (hCode 1 (4+j)=some (liftedHIds[1]!)[4+j]!))=true :=
  by decide +kernel
#print axioms liftGate1At4

theorem liftGate1At8 :
    (List.range 4).all (fun j=>decide (hCode 1 (8+j)=some (liftedHIds[1]!)[8+j]!))=true :=
  by decide +kernel
#print axioms liftGate1At8

theorem liftGate1At12 :
    (List.range 3).all (fun j=>decide (hCode 1 (12+j)=some (liftedHIds[1]!)[12+j]!))=true :=
  by decide +kernel
#print axioms liftGate1At12

end ERKPhysical.ClockMesh
