module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectActualInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixExpr


@[expose] public section

/-! The frozen derivative expression is S times X times the actual defect in the width-16 quotient. No marked fit and no numeric check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (i38JetMk)

theorem actual_quadratic_W0_I3_defect_XF_expr {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 15
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    i3DRead (m X) (m (C (a+b))) quadraticW0I3RightDefectXFExpr=
      m (S*(X*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX)) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l:=m (C (quadraticW0R0SmallDen:K))
  let d:=m (C (quadraticW0Den:K))
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  obtain ⟨rel,H⟩:=actual_I3_defect_fixed_input 15 a b ha hb
  have e:=quadratic_I3_right_defect_XF_expr_read t z (m u) (m v) d l
    (m (q 0)) (m ((q 1).divX)) rel H (actual_I3_defect_amps_prefix 15 (by decide) a b ha hb)
    (actual_I3_defect_Q0_prefix 15 a b ha hb) (actual_I3_defect_QDiv_prefix 15 a b ha hb)
  have dMap : m S=l*d^6 := by
    simp only [S,l,d,(C : K→+*K[X]).map_mul,(C : K→+*K[X]).map_pow,map_mul,map_pow]
  change i3DRead t z quadraticW0I3RightDefectXFExpr=m (S*(X*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX))
  rw [map_mul,dMap,map_mul,quadratic_I3_left_defect_core_map]
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
