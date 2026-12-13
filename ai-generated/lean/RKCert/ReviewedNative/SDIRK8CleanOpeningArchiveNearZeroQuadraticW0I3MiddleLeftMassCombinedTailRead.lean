module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotFitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneChecked
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Three conditional prefix fits complete middle slot 3 z.
The prior z¹ carry is reused without reevaluation, and the
short coordinate has no outer X. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (Expr data_eval)
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

def quadraticW0I3MiddleLeftMassOutputExpr (j : Fin 4) : Expr :=
  quadraticW0I3MiddleLeftMassExpr quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape j

def QuadraticW0I3MiddleLeftMassCombinedPrefixFit (r : ZP) (j : Fin 4) : Prop :=
  (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr j)).take 16=r

def quadraticW0I3MiddleLeftMassFullTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![r0,quadraticW0I3MiddleLeftMassOneRemainder,r2,r3]

theorem quadratic_W0_I3_left_mass_full_tape_read {R : Type*} [CommRing R] (t z : R) (nil : t^16=0)
    (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r3 3) :
    quadraticTapeRead t z (quadraticW0I3MiddleLeftMassFullTape r0 r2 r3)=
      quadraticTapeRead t z (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr j)) := by
  have cut (j : Fin 4) (r : ZP) (h : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r j) :
      eval r t=eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr j)) t := by
    have e : (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr j)).take 16=r := h
    rw [←e]
    exact w0_eval_prefix t 16 _ nil
  have limb (j : Fin 4) : eval (quadraticW0I3MiddleLeftMassFullTape r0 r2 r3 j) t=
      eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr j)) t := by
    fin_cases j
    · exact cut 0 r0 h0
    · change eval quadraticW0I3MiddleLeftMassOneRemainder t=
        eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3MiddleLeftMassOutputExpr 1)) t
      rw [data_eval]
      exact (quadratic_W0_I3_left_mass_one_checked_read t nil).symm
    · exact cut 2 r2 h2
    · exact cut 3 r3 h3
  simp only [quadraticTapeRead,limb]

theorem actual_quadratic_W0_I3_left_z_of_remaining_prefixes {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3MiddleLeftMassCombinedPrefixFit r3 3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).z-quadraticTapeRead X (C (a+b)) (quadraticW0I3MiddleLeftMassFullTape r0 r2 r3) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let c : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let tape:=quadraticW0I3MiddleLeftMassFullTape r0 r2 r3
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have h:=quadratic_W0_I3_left_mass_full_tape_read t z nil r0 r2 r3 h0 h2 h3
  have e:=actual_quadratic_W0_I3_left_mass_expr_of_dot_tapes a b ha hb
    quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape
    (actual_quadratic_W0_I3_left_mass_dots_checked a b ha hb)
  have eq : m (quadraticTapeRead X (C (a+b)) tape)=m (c*(quadraticI3ShortDeck u v q 3).z) :=
    ((quadratic_tape_map m X (C (a+b)) tape).trans h).trans e
  exact (i38_jet_mk_eq_iff (n:=15) _ _).mp eq.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
