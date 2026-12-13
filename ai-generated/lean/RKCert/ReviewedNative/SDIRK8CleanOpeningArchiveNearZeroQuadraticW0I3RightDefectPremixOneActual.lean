module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOneTerminal
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOperandCoverage
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectActualXFExpr

@[expose] public section

/-! The selected signed limb in the frozen XF quotient. The other
three coordinates retain their exact symbolic source expressions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (ZP shift)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

theorem quadratic_W0_I3_right_defect_premix_XF_one_read {R : Type*} [CommRing R]
    (t : R) (nil : t^16=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3RightDefectXFExpr 1)=
      IntegerPolyRootReplay.eval (shift quadraticW0I3RightDefectOneRemainder 1) t := by
  have e := quadratic_I3_defect_staged_cross_read t 16 quadraticI3DefectPremixOperands
    quadraticW0I3RightDefectPremixOperandTapes nil quadratic_W0_I3_right_defect_premix_operand_checks
    1 (shift quadraticW0I3RightDefectOneRemainder 1)
    quadratic_W0_I3_right_defect_premix_XF_one_terminal_checked
  rw [quadratic_I3_defect_premix_operand_cross] at e
  exact e

private theorem i3D_read_splice_one {R : Type*} [CommRing R] (t z : R)
    (p : QuadraticI3DefectExpr) (r : ZP)
    (h : IntegerPolyRootReplay.Packing.read t (p 1)=t*IntegerPolyRootReplay.eval r t) :
    IntegerPolyRootReplay.Packing.read t (p 0)+(t*IntegerPolyRootReplay.eval r t)*z+
      IntegerPolyRootReplay.Packing.read t (p 2)*z^2+IntegerPolyRootReplay.Packing.read t (p 3)*z^3=
        i3DRead t z p := by
  unfold i3DRead quadraticC2ZRead
  dsimp only
  rw [h]

theorem actual_quadratic_W0_I3_defect_XF_one_quotient {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 15
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let f:=quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
    let p:=fun j=>IntegerPolyRootReplay.Packing.read t (quadraticW0I3RightDefectXFExpr j)
    p 0+(t*IntegerPolyRootReplay.eval quadraticW0I3RightDefectOneRemainder t)*z+
      p 2*z^2+p 3*z^3=m (S*(X*f)) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let p:=quadraticW0I3RightDefectXFExpr
  let r:=quadraticW0I3RightDefectOneRemainder
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have h := quadratic_W0_I3_right_defect_premix_XF_one_read t nil
  rw [IntegerPolyRootReplay.eval_shift,pow_one] at h
  have e : IntegerPolyRootReplay.Packing.read t (p 1)=t*IntegerPolyRootReplay.eval r t := h
  exact (i3D_read_splice_one t z p r e).trans (actual_quadratic_W0_I3_defect_XF_expr a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
