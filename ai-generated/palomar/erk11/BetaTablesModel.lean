module

public import DonorResidualCode
public import SquarePolynomialCode

@[expose] public section
namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor FinalQuadratic
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def fact : Nat→Nat
  |0=>1
  |n+1=>(n+1)*fact n

def moment (o : Arithmetic α) (m k : Nat) : α :=
  o.lit (fact k) (fact (k+m+1))

def integral (o : Arithmetic α) (m : Nat) (cs : List α) : α :=
  accum o (o.lit 0 1) ((cs.zipIdx).map fun (a,j)=>o.mul a (moment o m j))

def bankNodeIds : Array (Array Nat) := #[#[1304, 8, 0, 1, 2, 9, 5, 3], #[1304, 8, 0, 1, 2, 9, 5, 3, 125], #[1304, 8, 0, 1, 2, 9, 5, 3, 125, 7]]
def BIDs : Array (Array (Array Nat)) := #[#[#[1532, 1304, 1304, 1304, 1304, 1304, 1545, 1558, 1571, 1584, 434, 447, 679, 681], #[1599, 1304, 1304, 1304, 1304, 1304, 1612, 1625, 1638, 474, 487, 500, 685, 687], #[1653, 1304, 1304, 1304, 1304, 1304, 1666, 1679, 1692, 527, 540, 553, 691, 693], #[1707, 1304, 1304, 1304, 1304, 1304, 1720, 1733, 1746, 581, 594, 607, 697, 699], #[1761, 1304, 1304, 1304, 1304, 1304, 1774, 1787, 1800, 635, 648, 661, 703, 705]], #[#[3720, 1304, 1304, 1304, 1304, 1304, 3735, 3750, 3765, 3780, 3795, 3810, 3846, 3847, 3840], #[3865, 1304, 1304, 1304, 1304, 1304, 3880, 3895, 3910, 3925, 3940, 3955, 3989, 3990, 3985], #[4008, 1304, 1304, 1304, 1304, 1304, 4023, 4038, 4053, 4068, 4083, 4098, 4132, 4133, 4128]], #[#[4783, 1304, 1304, 1304, 1304, 1304, 4800, 4817, 4834, 4851, 4868, 4885, 4938, 4939, 4919, 4936], #[4959, 1304, 1304, 1304, 1304, 1304, 4976, 4993, 5010, 5027, 5044, 5061, 5114, 5115, 5095, 5112], #[5135, 1304, 1304, 1304, 1304, 1304, 5152, 5169, 5186, 5203, 5220, 5237, 5290, 5291, 5271, 5288]]]
def gmIds : Array Nat := #[137, 151, 167, 182, 198, 214]
def cardRefs (r k : Nat) : List Ref :=
  poly arRef (leaveOut (refs (bankNodeIds[r]!)) k)
def denRef (r k : Nat) : Ref :=
  ev arRef (some (bankNodeIds[r]!)[k]!) (cardRefs r k)
def pooled (r m k : Nat) : Ref :=
  arRef.mul (arRef.inv (denRef r k)) (integral arRef m (cardRefs r k))

def earlyHalf (m : Nat) (f : Ref) (v : Bool) : Ref :=
  let load:=divR arRef (some gmIds[m]!) (some 6)
  divR arRef (if v then arRef.add f load else subR arRef f load) (arRef.lit 2 1)

def lateHalf (m : Nat) (f : Ref) (v : Bool) : Ref :=
  let load:=divR arRef (some gmIds[m]!) (arRef.mul (arRef.lit 2 1) (some 6))
  let half:=divR arRef f (arRef.lit 2 1)
  if v then arRef.add half load else subR arRef half load

def stageRead (r m j : Nat) : Ref :=
  if j=0 then pooled r m 0
  else if j<6 then some zeroAddr
  else if j=12 || j=13 then
    if r=0 then earlyHalf m (pooled r m 7) (j=13)
    else lateHalf m (pooled r m 7) (j=13)
  else if j≥14 then pooled r m (j-6)
  else pooled r m (j-5)

theorem shiftedLeakageCode :
    (List.range 6).all (fun m=>decide (integral arRef m (gIds.map some)=some gmIds[m]!))=true :=
  by decide +kernel

theorem bankBaseLiteral : BIDs[0]! = shiftIds := by decide +kernel

theorem bankFinalLiteral :
    (List.range 16).all (fun j=>decide ((BIDs[2]![0]!)[j]! =pids[j]!))=true := by decide +kernel

#print axioms shiftedLeakageCode
#print axioms bankBaseLiteral
#print axioms bankFinalLiteral

end ERKPhysical.BetaTables
