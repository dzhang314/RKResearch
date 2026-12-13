module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectConcreteCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectMarkedRows
import Mathlib.Tactic.Ring

@[expose] public section

/-! Seventeen-slot expression cone for the literal strict-versus-marked columnCross. No use of empty mass or of the defect identity here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open ArchiveQ0 (rearHop dotFour)
open ArchiveQ0.FrontSlot (frontForm)
open ArchiveQ0.ExteriorPencil (entry)
open GradedPathHeight.MiddlePencil (colCross)

def i3DEMarkedCell (marked : Bool) (k : Fin 3) : QuadraticI3DefectExpr :=
  i3DSum4 (fun i=>i3DEFixed k i (i3DSum4 (fun j=>i3DEAct marked i j (i3DScale 2 (i3DEVHop 17 j)))))

def i3DEMarkedRow (marked : Bool) : Bool→QuadraticI3DefectExpr
  | false => i3DEMarkedCell marked 0
  | true => i3DSub (i3DMul (i3DEQ0 17) (i3DEMarkedCell marked 1))
      (i3DMul (i3DShift 1 (i3DEQDiv 16)) (i3DEMarkedCell marked 2))

def quadraticW0I3RightDefectRawExpr : QuadraticI3DefectExpr :=
  i3DSub (i3DMul (i3DEMarkedRow false false) (i3DEMarkedRow true true))
    (i3DMul (i3DEMarkedRow false true) (i3DEMarkedRow true false))

variable {R : Type*} [CommRing R]

private theorem i3DE_marked_cell_read (t z u : R) (rel : z^4=10*z^2-1)
    (H : QuadraticI3OmegaHeadsFit u (z^3-9*z)) (marked : Bool) (k : Fin 3) :
    i3DRead t z (i3DEMarkedCell marked k)=quadraticI3RightMarkedCell marked t u
      (fun j=>2*quadraticI3DefectHop3 t (fun i=>i3DRead t z (i3DEAmps 17 i)) j) k := by
  simp only [i3DEMarkedCell,i3D_sum4_read,i3DE_fixed_read t z u rel H,
    i3DE_act_read,i3D_scale_read,Int.cast_ofNat,i3DE_vhop_read,quadraticI3RightMarkedCell,entry,dotFour]
  ring

private theorem i3DE_marked_row_read (t z u : R) (rel : z^4=10*z^2-1)
    (H : QuadraticI3OmegaHeadsFit u (z^3-9*z)) (marked k : Bool) :
    i3DRead t z (i3DEMarkedRow marked k)=quadraticI3RightMarkedRow marked t u
      (fun j=>2*quadraticI3DefectHop3 t (fun i=>i3DRead t z (i3DEAmps 17 i)) j)
      (i3DRead t z (i3DEQ0 17)) (t*i3DRead t z (i3DEQDiv 16)) k := by
  cases k <;> simp only [i3DEMarkedRow,quadraticI3RightMarkedRow,i3D_sub_read,i3D_mul_read t z rel,
    i3D_shift_read,pow_one,i3DE_marked_cell_read t z u rel H]

theorem quadratic_I3_right_defect_raw_expr_read (t z u v d l : R) (q : Fin 4→R)
    (rel : z^4=10*z^2-1) (H : QuadraticI3OmegaHeadsFit u (z^3-9*z))
    (amps : ∀ i : Fin 3,i3DRead t z (i3DEAmps 17 i)=d^3*quadraticI3FrontHeadAmps v i)
    (q0 : i3DRead t z (i3DEQ0 17)=l*q 0)
    (q1 : t*i3DRead t z (i3DEQDiv 16)=l*q 1) :
    i3DRead t z quadraticW0I3RightDefectRawExpr=
      (4*l*d^6)*colCross (archiveCofactorTable t u v q [none]) (archiveCofactorTable t u v q [some 0]) := by
  have hw : (fun j=>2*quadraticI3DefectHop3 t (fun i=>i3DRead t z (i3DEAmps 17 i)) j)=
      (fun j=>2*d^3*rearHop t v j) := by
    rw [show (fun i=>i3DRead t z (i3DEAmps 17 i))=(fun i=>d^3*quadraticI3FrontHeadAmps v i) from funext amps]
    funext j
    rw [quadratic_I3_defect_hop3_read]
    ring
  simp only [quadraticW0I3RightDefectRawExpr,i3D_sub_read,i3D_mul_read t z rel,
    i3DE_marked_row_read t z u rel H,hw,q0,q1]
  have e:=quadratic_I3_right_literal_marked_rows_read t u v l (d^3) q
  simpa only [show (d^3)^2=d^6 from (pow_mul d 3 2).symm] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
