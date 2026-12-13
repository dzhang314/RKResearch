module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftDotFitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftOneChecked

@[expose] public section

/-! Exactly one numerical radical component of the physical
left-x core. The other three components remain the original
symbolic expression reads. No full numeric coordinate or I3 fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay.Packing (Expr)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

def quadraticW0I3MiddleLeftOutputExpr (j : Fin 4) : Expr :=
  quadraticW0I3MiddleLeftExpr quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape j

def quadraticW0I3MiddleLeftSelectedTape : QuadraticTimeTapes :=
  ![IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 0),
    quadraticW0I3MiddleLeftOneRemainder,
    IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 2),
    IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 3)]

private theorem i3_middle_left_replace_one {R : Type*} [CommRing R] (t z : R) (nil : t^15=0) :
    quadraticTapeRead t z quadraticW0I3MiddleLeftSelectedTape=
      quadraticTapeRead t z (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr j)) := by
  have r0 : quadraticW0I3MiddleLeftSelectedTape 0=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 0) := rfl
  have r2 : quadraticW0I3MiddleLeftSelectedTape 2=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 2) := rfl
  have r3 : quadraticW0I3MiddleLeftSelectedTape 3=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 3) := rfl
  have r1 : IntegerPolyRootReplay.eval (quadraticW0I3MiddleLeftSelectedTape 1) t=
      IntegerPolyRootReplay.eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftOutputExpr 1)) t := by
    rw [IntegerPolyRootReplay.Packing.data_eval]
    exact (quadratic_W0_I3_left_one_checked_read t nil).symm
  simp only [quadraticTapeRead,r0,r1,r2,r3]

theorem actual_quadratic_W0_I3_left_selected_core_read {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 14
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    m (quadraticTapeRead X (C (a+b)) quadraticW0I3MiddleLeftSelectedTape)=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
        quadraticI3LeftCore X u v (q 0) (q 2).divX) := by
  let m:=i38JetMk K 14
  have nil : (m (X:K[X]))^15=0 := i38_jet_mk_nil (K:=K) 14
  have stock:=actual_quadratic_W0_I3_left_expr_of_dot_tapes a b ha hb
    quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape
    (actual_quadratic_W0_I3_left_dots_checked a b ha hb)
  exact ((quadratic_tape_map m X (C (a+b)) quadraticW0I3MiddleLeftSelectedTape).trans
    (i3_middle_left_replace_one (m X) (m (C (a+b))) nil)).trans stock

theorem actual_quadratic_W0_I3_left_selected_x_read {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).x-X*quadraticTapeRead X (C (a+b)) quadraticW0I3MiddleLeftSelectedTape :=
  actual_quadratic_W0_I3_left_coordinate_of_core a b ha hb _
    (actual_quadratic_W0_I3_left_selected_core_read a b ha hb).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
