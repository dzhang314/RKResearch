module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortIntegralLedger
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixDefectChecked

@[expose] public section

/-! All four original suffix product inputs are paid. This module only
transfers their precision to the exact physical suffix circuit; it does
not evaluate any product tape or assert a short incidence fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial

def quadraticW0I3SuffixTapeBands {R : Type*} [CommRing R] (t z : R) : Fin 4→R :=
  quadraticI3SuffixBands (quadraticTapeRead t z quadraticW0I3MiddleLeftCheckedTape)
    (quadraticTapeRead t z quadraticW0I3MiddleLeftMassCheckedTape)
    (quadraticTapeRead t z quadraticW0I3RightMassCheckedTape)
    (quadraticTapeRead t z quadraticW0I3RightDefectPremixFinalTape)

theorem actual_quadratic_W0_I3_suffix_tape_band_fit {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let g : K[X]:=X
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let s : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let A:=quadraticI3PhysicalSuffixBands u v s q
    let B:=quadraticW0I3SuffixTapeBands g (C (a+b))
    g^16∣A 0-B 0 ∧ g^15∣A 1-B 1 ∧ g^15∣A 2-B 2 ∧ g^14∣A 3-B 3 := by
  let g : K[X]:=X
  let z:=C (a+b)
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let s : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let Lx:=s*quadraticI3LeftCore g u v (q 0) (q 2).divX
  let Lz:=s*(quadraticI3ShortDeck u v q 3).z
  let P:=s*quadraticI3LeftMassCore g v u (q 0) (q 1).divX
  let F:=s*quadraticI3LeftDefectCore g v u (q 0) (q 1).divX
  let lx:=quadraticTapeRead g z quadraticW0I3MiddleLeftCheckedTape
  let lz:=quadraticTapeRead g z quadraticW0I3MiddleLeftMassCheckedTape
  let p:=quadraticTapeRead g z quadraticW0I3RightMassCheckedTape
  let f:=quadraticTapeRead g z quadraticW0I3RightDefectPremixFinalTape
  have hx : g^15∣Lx-lx :=
    actual_quadratic_W0_I3_left_x_core_15 a b ha hb lx (actual_quadratic_W0_I3_left_x_checked a b ha hb)
  have hz : g^16∣Lz-lz := actual_quadratic_W0_I3_left_z_checked a b ha hb
  have hf : g^15∣F-f := actual_quadratic_W0_I3_right_defect_checked a b ha hb
  have hp : g^16∣s*(quadraticI3ShortDeck u v q 4).z-p := actual_quadratic_W0_I3_right_z_checked a b ha hb
  have e : (quadraticI3ShortDeck u v q 4).z=quadraticI3LeftMassCore g v u (q 0) (q 1).divX :=
    (quadratic_I3_short_right_mass_defect u v q (actual_quadratic_W0_short_input_zeros a b ha hb).1).1
  rw [e] at hp
  have hp' : g^16∣P-p := hp
  change g^16∣Lz*P-lz*p ∧ g^15∣Lx*P-lx*p ∧ g^15∣Lz*F-lz*f ∧ g^14∣Lx*F-lx*f
  exact quadratic_I3_suffix_operand_budgets Lx Lz P F lx lz p f hz hx hp' hf

theorem actual_quadratic_W0_I3_suffix_tape_fit {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (j : Fin 3) :
    let g : K[X]:=X
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let s : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let A:=quadraticI3PhysicalSuffixBands u v s q
    let B:=quadraticW0I3SuffixTapeBands g (C (a+b))
    g^16∣quadraticI3SuffixFromBands g A j-quadraticI3SuffixFromBands g B j := by
  let g : K[X]:=X
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let s : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let A:=quadraticI3PhysicalSuffixBands u v s q
  let B:=quadraticW0I3SuffixTapeBands g (C (a+b))
  obtain ⟨h0,h1,h2,h3⟩:=actual_quadratic_W0_I3_suffix_tape_band_fit a b ha hb
  change g^16∣quadraticI3SuffixFromBands g A j-quadraticI3SuffixFromBands g B j
  exact quadratic_I3_suffix_band_budgets A B h0 h1 h2 h3 j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
