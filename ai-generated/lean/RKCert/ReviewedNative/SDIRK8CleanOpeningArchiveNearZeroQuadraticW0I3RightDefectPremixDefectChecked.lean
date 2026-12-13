module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixFinalRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectActualXFExpr
import Mathlib.Algebra.GroupWithZero.Divisibility

@[expose] public section

/-! The physical W=0 frozen defect at width 15. Cancel the explicit
time factor only after transporting out of the nilpotent quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

theorem actual_quadratic_W0_I3_right_defect_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    (X:K[X])^15∣S*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX-
      quadraticTapeRead X (C (a+b)) quadraticW0I3RightDefectPremixFinalTape := by
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let f:=quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
  let r:=quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0I3RightDefectPremixFinalTape
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have h₁ : i3DRead t z quadraticW0I3RightDefectXFExpr=m (S*(X*f)) :=
    actual_quadratic_W0_I3_defect_XF_expr a b ha hb
  have h₂ := quadratic_W0_I3_right_defect_premix_XF_full_read t z (i38_jet_mk_nil (K:=K) 15)
  have hmap : m (X*r)=t*quadraticTapeRead t z quadraticW0I3RightDefectPremixFinalTape := by
    change m (X*quadraticTapeRead X (C (a+b)) quadraticW0I3RightDefectPremixFinalTape)=_
    rw [map_mul,quadratic_tape_map]
  have hm : m (S*(X*f))=m (X*r) := h₁.symm.trans (h₂.trans hmap.symm)
  have h : (X:K[X])^16∣S*(X*f)-X*r := (i38_jet_mk_eq_iff (n:=15) _ _).mp hm
  have hf : S*(X*f)-X*r=X*(S*f-r) := by
    rw [mul_left_comm S (X:K[X]) f,mul_sub]
  rw [hf,show (X:K[X])^16=X*X^15 from pow_succ' X 15] at h
  exact (mul_dvd_mul_iff_left X_ne_zero).mp h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
