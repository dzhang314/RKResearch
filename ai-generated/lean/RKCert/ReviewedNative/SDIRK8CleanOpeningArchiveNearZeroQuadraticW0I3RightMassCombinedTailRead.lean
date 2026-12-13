module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassSelectedRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Replace only the remaining three right mass output prefixes. The paid z¹ slot is inherited from SelectedRead, and physical transport retains its exact scale and width. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (ZP eval)
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

def QuadraticW0I3RightMassCombinedPrefixFit (r : ZP) (j : Fin 4) : Prop :=
  (IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr j)).take 16=r

def quadraticW0I3RightMassFullTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![r0,quadraticW0I3RightMassOneRemainder,r2,r3]

theorem quadratic_W0_I3_right_mass_full_tape_vs_selected {R : Type*} [CommRing R] (t z : R)
    (nil : t^16=0) (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3RightMassCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3RightMassCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3RightMassCombinedPrefixFit r3 3) :
    quadraticTapeRead t z (quadraticW0I3RightMassFullTape r0 r2 r3)=
      quadraticTapeRead t z quadraticW0I3RightMassSelectedTape := by
  have cut (j : Fin 4) (r : ZP) (h : QuadraticW0I3RightMassCombinedPrefixFit r j) :
      eval r t=eval (IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr j)) t := by
    have e : (IntegerPolyRootReplay.Packing.data (quadraticW0I3RightMassOutputExpr j)).take 16=r := h
    rw [←e]
    exact w0_eval_prefix t 16 _ nil
  have limb (j : Fin 4) : eval (quadraticW0I3RightMassFullTape r0 r2 r3 j) t=
      eval (quadraticW0I3RightMassSelectedTape j) t := by
    fin_cases j
    · exact cut 0 r0 h0
    · rfl
    · exact cut 2 r2 h2
    · exact cut 3 r3 h3
  simp only [quadraticTapeRead,limb]

theorem actual_quadratic_W0_I3_right_z_of_combined_prefixes {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : QuadraticW0I3RightMassDotFit a b quadraticW0I3RightMassN quadraticW0I3RightMassW)
    (r0 r2 r3 : ZP)
    (h0 : QuadraticW0I3RightMassCombinedPrefixFit r0 0)
    (h2 : QuadraticW0I3RightMassCombinedPrefixFit r2 2)
    (h3 : QuadraticW0I3RightMassCombinedPrefixFit r3 3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 4).z-quadraticTapeRead X (C (a+b)) (quadraticW0I3RightMassFullTape r0 r2 r3) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let c : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let tape:=quadraticW0I3RightMassFullTape r0 r2 r3
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have e := quadratic_W0_I3_right_mass_full_tape_vs_selected t z nil r0 r2 r3 h0 h2 h3
  have h : m (c*(quadraticI3ShortDeck u v q 4).z)=m (quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassSelectedTape) :=
    (i38_jet_mk_eq_iff (n:=15) _ _).mpr (actual_quadratic_W0_I3_right_z_selected_of_dot_fit a b ha hb fit)
  have join : m (quadraticTapeRead X (C (a+b)) tape)=m (quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassSelectedTape) :=
    ((quadratic_tape_map m X (C (a+b)) tape).trans e).trans
      (quadratic_tape_map m X (C (a+b)) quadraticW0I3RightMassSelectedTape).symm
  exact (i38_jet_mk_eq_iff (n:=15) _ _).mp (h.trans join.symm)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
