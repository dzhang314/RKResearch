module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticCrossClockGate
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact signed gate of the six sparse zero-diagonal
moment columns. The right crossed kernel is allowed both
directions needed by the quadratic face. No clock factors are
cancelled here and no tensor blocks are evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (e23)
open VerticalCenter2Model (gateOf)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

omit [CommRing R] in
private theorem cross_head_col_ext (p q : Segre.Col R)
    (ha : p.a=q.a) (hb : p.b=q.b) (hc : p.c=q.c) : p=q := by
  cases p
  cases q
  simp_all

private theorem cross_head_Y_add_right (g : R) (p q r : Kernels R) :
    Y g p (addKernel q r)=add (Y g p q) (Y g p r) := by
  have e : addKernel q r=subKernel q (scaleKernel (-1:R) r) := by
    funext i j
    simp only [addKernel,subKernel,scaleKernel]
    ring
  rw [e,Y_sub_right,Y_scale_right]
  apply cross_head_col_ext <;> simp [subColumn,add,scale]

theorem quadratic_signed_cross_head (a w z k x : R) :
    gateOf (cofactors
      (quadraticCrossGateColumns (0:R) (scaleKernel a quadraticCrossE13)
        (addKernel (scaleKernel k (quadraticPairKernel 0 3)) (scaleKernel x quadraticCrossE13))
        (scaleKernel w e23) (scaleKernel z e23)))=
      (a*w*z)^3*((2:R)^22*7^4*(216*k+13*x)*(18*k+x)^2) := by
  simp only [quadraticCrossGateColumns,Y_scale_left,Y_scale_right,cross_head_Y_add_right,
    quadratic_Y_E13_E03,quadratic_Y_E13_E13,quadratic_Y_E23_E03,quadratic_Y_E23_E13,
    quadratic_Y_E13_E23,quadratic_Y_E23_E23]
  simp [gateOf,cofactors,Segre.det,add,scale] <;> ring

theorem quadratic_signed_cross_head_pure (a b w z : R) :
    gateOf (cofactors
      (quadraticCrossGateColumns (0:R) (scaleKernel a quadraticCrossE13)
        (scaleKernel b quadraticCrossE13) (scaleKernel w e23) (scaleKernel z e23)))=
      (2:R)^22*7^4*13*(a*b*w*z)^3 := by
  have h:=quadratic_signed_cross_head a w z (0:R) b
  have e : addKernel (scaleKernel (0:R) (quadraticPairKernel 0 3))
      (scaleKernel b quadraticCrossE13)=scaleKernel b quadraticCrossE13 := by
    funext i j
    simp only [addKernel,scaleKernel,zero_mul,zero_add]
  rw [e] at h
  rw [h]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
