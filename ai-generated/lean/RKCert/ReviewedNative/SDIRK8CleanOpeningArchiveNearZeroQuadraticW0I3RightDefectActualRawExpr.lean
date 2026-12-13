module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectActualInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectMarkedExpr
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap

@[expose] public section

/-! The raw expression in the actual width-17 quotient is precisely the original marked cross with the doubled-cell normalization. No numeric check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil (colCross)
open VerticalHistorical (I38JetQuotient i38JetMk)

theorem actual_quadratic_W0_I3_defect_raw_expr {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 16
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    i3DRead (m X) (m (C (a+b))) quadraticW0I3RightDefectRawExpr=
      m (4*S*colCross (archiveCofactorTable X u v q [none]) (archiveCofactorTable X u v q [some 0])) := by
  let m:=i38JetMk K 16
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l:=m (C (quadraticW0R0SmallDen:K))
  let d:=m (C (quadraticW0Den:K))
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let raw:=colCross (archiveCofactorTable X u v q [none]) (archiveCofactorTable X u v q [some 0])
  let raw' := colCross (archiveCofactorTable t (m u) (m v) (fun k=>m (q k)) [none])
    (archiveCofactorTable t (m u) (m v) (fun k=>m (q k)) [some 0])
  obtain ⟨rel,H⟩:=actual_I3_defect_fixed_input 16 a b ha hb
  have e:=quadratic_I3_right_defect_raw_expr_read t z (m u) (m v) d l (fun k=>m (q k)) rel H
    (actual_I3_defect_amps_prefix 16 (by decide) a b ha hb)
    (actual_I3_defect_Q0_prefix 16 a b ha hb) (actual_I3_defect_shifted_QDiv_prefix 16 a b ha hb)
  have h:=congrArg (fun p : Pair (I38JetQuotient K 16)=>p.x) (cofactor_middle_map m X u v q false)
  have rawMap : m raw=raw' := h
  have dMap : m (4*S)=4*l*d^6 := by
    simp only [S,l,d,(C : K→+*K[X]).map_mul,(C : K→+*K[X]).map_pow,map_mul,map_pow,map_ofNat]
    ring
  change i3DRead t z quadraticW0I3RightDefectRawExpr=m (4*S*raw)
  rw [map_mul,dMap,rawMap]
  exact e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
