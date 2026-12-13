module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectConcreteCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectGradeRows
import Mathlib.Tactic.Ring

@[expose] public section

/-! Sixteen-slot expression cone for S times X times the frozen-grade defect. No marked-data or mass-output premise enters this cone. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open ArchiveQ0 (rearHop rearClock rearHead dotFour)
open ArchiveQ0.FrontSlot (frontForm)

def i3DEPremixDot (k : Fin 3) (p : Fin 4→QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  i3DSum4 (fun j=>i3DEFixed k j (p j))

def i3DEPremixMix (p : Fin 4→QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  i3DSub (i3DMul (i3DEQ0 16) (i3DEPremixDot 1 p))
    (i3DMul (i3DShift 1 (i3DEQDiv 16)) (i3DEPremixDot 2 p))

def quadraticW0I3RightDefectXFExpr : QuadraticI3DefectExpr :=
  let T:=i3DEStrict 16
  let J:=i3DEFrozen 16
  i3DSub (i3DMul (i3DEPremixDot 0 T) (i3DEPremixMix J))
    (i3DMul (i3DEPremixDot 0 J) (i3DEPremixMix T))

variable {R : Type*} [CommRing R]

private theorem i3DE_premix_dot_read (t z u : R) (rel : z^4=10*z^2-1)
    (H : QuadraticI3OmegaHeadsFit u (z^3-9*z)) (k : Fin 3) (p : Fin 4→QuadraticI3DefectExpr) :
    i3DRead t z (i3DEPremixDot k p)=dotFour (frontForm t u k) (fun j=>i3DRead t z (p j)) := by
  simp only [i3DEPremixDot,i3D_sum4_read,i3DE_fixed_read t z u rel H,dotFour]

private theorem i3DE_premix_mix_read (t z u : R) (rel : z^4=10*z^2-1)
    (H : QuadraticI3OmegaHeadsFit u (z^3-9*z)) (p : Fin 4→QuadraticI3DefectExpr) :
    i3DRead t z (i3DEPremixMix p)=quadraticI3RightDefectMixedDot t u
      (i3DRead t z (i3DEQ0 16)) (i3DRead t z (i3DEQDiv 16)) (fun j=>i3DRead t z (p j)) := by
  have hc : frontForm t u 1=rearClock t u := rfl
  have hh : frontForm t u 2=rearHead t u := rfl
  simp only [i3DEPremixMix,i3D_sub_read,i3D_mul_read t z rel,i3D_shift_read,pow_one,
    i3DE_premix_dot_read t z u rel H,hc,hh,quadraticI3RightDefectMixedDot]

theorem quadratic_I3_right_defect_XF_expr_read (t z u v d l q0 qdiv : R)
    (rel : z^4=10*z^2-1) (H : QuadraticI3OmegaHeadsFit u (z^3-9*z))
    (amps : ∀ i : Fin 3,i3DRead t z (i3DEAmps 16 i)=d^3*quadraticI3FrontHeadAmps v i)
    (h0 : i3DRead t z (i3DEQ0 16)=l*q0) (h1 : i3DRead t z (i3DEQDiv 16)=l*qdiv) :
    i3DRead t z quadraticW0I3RightDefectXFExpr=
      l*d^6*(t*quadraticI3LeftDefectCore t v u q0 qdiv) := by
  have hH : (fun i=>i3DRead t z (i3DEAmps 16 i))=(fun i=>d^3*quadraticI3FrontHeadAmps v i) :=
    funext amps
  have hT : (fun j=>i3DRead t z (i3DEStrict 16 j))=
      quadraticI3DefectStrict3 t (fun i=>d^3*quadraticI3FrontHeadAmps v i) := by
    funext j
    rw [i3DE_strict_read,hH]
  have hJ : (fun j=>i3DRead t z (i3DEFrozen 16 j))=
      quadraticI3DefectGrade3 t (fun i=>d^3*quadraticI3FrontHeadAmps v i) := by
    funext j
    rw [i3DE_frozen_read,hH]
  have hh : frontForm t u 0=rearHop t u := rfl
  simp only [quadraticW0I3RightDefectXFExpr,i3D_sub_read,i3D_mul_read t z rel,
    i3DE_premix_dot_read t z u rel H,i3DE_premix_mix_read t z u rel H,hh,hT,hJ,h0,h1]
  have e:=quadratic_I3_right_defect_grade_rows_combine t u v l (d^3) q0 qdiv
  simpa only [show (d^3)^2=d^6 from (pow_mul d 3 2).symm] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
