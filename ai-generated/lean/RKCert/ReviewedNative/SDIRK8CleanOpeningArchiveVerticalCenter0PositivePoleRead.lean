module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualUpperKernel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ThreeMomentPolars
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2MomentPush
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read an oriented positive pair of the actual exterior pencil
using the common shifted moment family. This leaves the negative
boundary in the independent moment extension and evaluates no
cofactor or determinant in a residue model. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open VerticalCenter2Projected
open VerticalCenter0Sparse (kernelUpper)

variable {R S : Type*} [CommRing R] [CommRing S]

def positiveRightWedge (j k : Fin 4) : Kernels R :=
  view (fun i=>if i=j then 1 else 0) (fun i=>if i=k then 1 else 0)

private theorem contract_basis_right (m : Kernels R) (j k : Fin 4) (ordered : j<k) :
    contract (fun i l=>m i l*positiveRightWedge j k i l)=m j k := by
  fin_cases j <;> fin_cases k <;> simp_all [contract,positiveRightWedge,view,wedge]

private theorem exterior_basis_right (m : Kernels R) (p q : Vectors R)
    (j k : Fin 4) (ordered : j<k) :
    exteriorValue m (view p q) (positiveRightWedge j k)=
      dotFour p (fun i=>m i j)*dotFour q (fun i=>m i k)-
      dotFour q (fun i=>m i j)*dotFour p (fun i=>m i k) := by
  have e (a b : Fin 4) : pairPush m (positiveRightWedge j k) a b=wedge (m a) (m b) j k :=
    contract_basis_right _ j k ordered
  simp only [exteriorValue,e,view,wedge,contract,dotFour]
  ring

private theorem positive_word_slots (g : R) (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>wordBasis g [] i j)=shiftedRightMoment p (j.val+1) ∧
      dotFour p (fun i=>wordBasis g [none] i j)=shiftedRightT g p (j.val+1) ∧
      dotFour p (fun i=>wordBasis g [some 0] i j)=shiftedRightL p (j.val+1) := by
  refine ⟨?_,?_,?_⟩
  · simp only [empty_col,momentCol,shiftedRightMoment,Nat.add_assoc]
  · simp only [hop_col,momentCol,dotFour,shiftedRightT,shiftedRightMoment,Nat.add_assoc]
    ring
  · simp only [zero_mark_col,momentCol,dotFour,shiftedRightL,shiftedRightMoment,Nat.add_assoc]
    ring

omit [CommRing R] in
private theorem positive_col_eq (p q : Segre.Col R) (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c) :
    p=q := by
  cases p
  cases q
  simp_all

/-- The five right polars used at the third head require only
ordinary upper wedges, or else the explicit model slot zero. -/
theorem Y_positive_pole_as_shifted (g : R) (p q : Vectors R) (j k : Fin 4) (ordered : j<k) :
    Y g (view p q) (positiveRightWedge j k)=shiftedRightPolar g p q (j.val+1) (k.val+1) := by
  obtain ⟨mpj,tpj,lpj⟩:=positive_word_slots g p j
  obtain ⟨mqj,tqj,lqj⟩:=positive_word_slots g q j
  obtain ⟨mpk,tpk,lpk⟩:=positive_word_slots g p k
  obtain ⟨mqk,tqk,lqk⟩:=positive_word_slots g q k
  apply positive_col_eq
  · change exteriorValue (wordBasis g [none]) (view p q) (positiveRightWedge j k)=_
    simp only [exterior_basis_right _ _ _ _ _ ordered,tpj,tqj,tpk,tqk,shiftedRightPolar,rightMomentBracket]
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) (view p q) (positiveRightWedge j k)=_
    simp only [exteriorPolar,exterior_basis_right _ _ _ _ _ ordered,euler_add_slot,
      mpj,tpj,mqj,tqj,mpk,tpk,mqk,tqk,shiftedRightPolar,rightMomentBracket]
    ring
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (view p q) (positiveRightWedge j k)=_
    simp only [exteriorPolar,exterior_basis_right _ _ _ _ _ ordered,euler_add_slot,
      lpj,tpj,lqj,tqj,lpk,tpk,lqk,tqk,shiftedRightPolar,rightMomentBracket]
    ring

/-- Equality of the six upper entries on each side suffices;
no lower entries are used even in a mixed polar. -/
theorem Y_upper_entries_congr (g : R) (L L' H H' : Kernels R)
    (left : kernelUpper L=kernelUpper L') (right : kernelUpper H=kernelUpper H') :
    Y g L H=Y g L' H' := by
  have l01 : L 0 1=L' 0 1:=congrFun left (0:Fin 6)
  have l02 : L 0 2=L' 0 2:=congrFun left (1:Fin 6)
  have l03 : L 0 3=L' 0 3:=congrFun left (2:Fin 6)
  have l12 : L 1 2=L' 1 2:=congrFun left (3:Fin 6)
  have l13 : L 1 3=L' 1 3:=congrFun left (4:Fin 6)
  have l23 : L 2 3=L' 2 3:=congrFun left (5:Fin 6)
  have h01 : H 0 1=H' 0 1:=congrFun right (0:Fin 6)
  have h02 : H 0 2=H' 0 2:=congrFun right (1:Fin 6)
  have h03 : H 0 3=H' 0 3:=congrFun right (2:Fin 6)
  have h12 : H 1 2=H' 1 2:=congrFun right (3:Fin 6)
  have h13 : H 1 3=H' 1 3:=congrFun right (4:Fin 6)
  have h23 : H 2 3=H' 2 3:=congrFun right (5:Fin 6)
  simp only [Y,exteriorPolar,exteriorValue,pairPush,contract,l01,l02,l03,l12,l13,l23,h01,h02,h03,h12,h13,h23]

/-- In particular this map works for the honest negative
boundary. Its moment numbers are cast, not chosen by a lift. -/
theorem shifted_right_polar_map (f : R→+*S) (g : R) (p q : Vectors R) (j k : ℕ) :
    mapColumn f (shiftedRightPolar g p q j k)=
      shiftedRightPolar (f g) (fun i=>f (p i)) (fun i=>f (q i)) j k := by
  simp only [mapColumn,shiftedRightPolar,rightMomentBracket,shiftedRightMoment,
    shiftedRightT,shiftedRightL,dotFour,map_add,map_sub,map_mul,map_natCast]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
