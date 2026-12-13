module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneChecked

@[expose] public section

/-! One numerical radical component of the physical right mass output, conditional on the physical fits of both supplied dot tapes. Components 0, 2 and 3 remain symbolic; this is not the full literal coordinate or an incidence fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.Packing (Expr data_eval)
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

def quadraticW0I3RightMassOutputExpr (j : Fin 4) : Expr :=
  quadraticW0I3RightMassExpr quadraticW0I3RightMassN quadraticW0I3RightMassW j

def quadraticW0I3RightMassSelectedTape : QuadraticTimeTapes :=
  ![IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 0),
    quadraticW0I3RightMassOneRemainder,
    IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 2),
    IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 3)]

private theorem i3_right_mass_replace_one {R : Type*} [CommRing R] (t z : R) (nil : t^16=0) :
    quadraticTapeRead t z quadraticW0I3RightMassSelectedTape=
      quadraticTapeRead t z (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr j)) := by
  have r0 : quadraticW0I3RightMassSelectedTape 0=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 0) := rfl
  have r2 : quadraticW0I3RightMassSelectedTape 2=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 2) := rfl
  have r3 : quadraticW0I3RightMassSelectedTape 3=
      IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 3) := rfl
  have r1 : eval (quadraticW0I3RightMassSelectedTape 1) t=
      eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr 1)) t := by
    rw [data_eval]
    exact (quadratic_W0_I3_right_mass_one_checked_read t nil).symm
  simp only [quadraticTapeRead,r0,r1,r2,r3]

theorem actual_quadratic_W0_I3_right_z_selected_of_dot_fit {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : QuadraticW0I3RightMassDotFit a b quadraticW0I3RightMassN quadraticW0I3RightMassW) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 4).z-quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassSelectedTape := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let c : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have e:=actual_quadratic_W0_I3_right_mass_expr_of_dots a b ha hb quadraticW0I3RightMassN
    quadraticW0I3RightMassW fit
  have eq : m (quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassSelectedTape)=
      m (c*(quadraticI3ShortDeck u v q 4).z) :=
    ((quadratic_tape_map m X (C (a+b)) quadraticW0I3RightMassSelectedTape).trans
      (i3_right_mass_replace_one t z nil)).trans e
  exact (i38_jet_mk_eq_iff (n:=15) _ _).mp eq.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
