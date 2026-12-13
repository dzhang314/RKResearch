module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortGradedRowMaps
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidencePowerWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOpeningQuotient
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3SuffixFromPaidTapes
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One actual quotient bridge for the three ordinary A/Z rows. The
four suffix products are still expressions in their paid input tapes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (i38JetMk i38_jet_mk_eq_iff)

noncomputable def quadraticW0I3IncidenceActualRow {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (i : Fin 3) : Pair K[X] :=
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let d : K[X]:=C (quadraticW0Den:K)
  let l:=C (quadraticW0R0SmallDen:K)
  let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let w:=quadraticI3IntegerSlotWeights l s
  let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let S:=quadraticI3SuffixFromBands X (quadraticI3PhysicalSuffixBands u v s q)
  let V:=quadraticI3ExactGradedPowers d v
  ⟨quadraticI3GradedShortA X d (fun j=>2*archiveCleanForwardNumerator u j) p n S V i,
    quadraticI3GradedShortZ X d p S V i⟩

def quadraticW0I3IncidenceTapeRow {R : Type*} [CommRing R] (t z d : R) (i : Fin 3) : Pair R :=
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 t z
  let p:=quadraticI3IncidenceOpeningDeck t o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let S:=quadraticI3SuffixFromBands t (quadraticW0I3SuffixTapeBands t z)
  let V:=quadraticW0I3IncidencePowerRead 16 t z
  ⟨quadraticI3GradedShortA t d (quadraticI3IncidenceForward o) p n S V i,
    quadraticI3GradedShortZ t d p S V i⟩

private theorem w0_i3_suffix_tape_map {R U : Type*} [CommRing R] [CommRing U]
    (m : R→+*U) (g z : R) (j : Fin 3) :
    m (quadraticI3SuffixFromBands g (quadraticW0I3SuffixTapeBands g z) j)=
      quadraticI3SuffixFromBands (m g) (quadraticW0I3SuffixTapeBands (m g) (m z)) j := by
  fin_cases j <;> simp [quadraticI3SuffixFromBands,quadraticW0I3SuffixTapeBands,
    quadraticI3SuffixBands,quadratic_tape_map,map_ofNat]

theorem actual_quadratic_W0_I3_incidence_ordinary_quotient {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (i : Fin 3) :
    let m:=i38JetMk K 15
    archiveMapPair m (quadraticW0I3IncidenceActualRow a b ha hb i)=
      quadraticW0I3IncidenceTapeRow (m X) (m (C (a+b))) (m (C (quadraticW0Den:K))) i := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z0:=C (a+b)
  let z:=m z0
  let o:=z^3-9*z
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let d : K[X]:=C (quadraticW0Den:K)
  let l:=C (quadraticW0R0SmallDen:K)
  let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let w:=quadraticI3IntegerSlotWeights l s
  let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let S:=quadraticI3SuffixFromBands X (quadraticI3PhysicalSuffixBands u v s q)
  let V:=quadraticI3ExactGradedPowers d v
  let a0 : Fin 3→K[X]:=fun j=>2*archiveCleanForwardNumerator u j
  let Q:=quadraticW0I3IncidenceOpeningQ 16 t z
  let p':=quadraticI3IncidenceOpeningDeck t o Q
  let n':=quadraticI3IncidenceOpeningNumerators o Q
  let S':=quadraticI3SuffixFromBands t (quadraticW0I3SuffixTapeBands t z)
  let V':=quadraticW0I3IncidencePowerRead 16 t z
  let a':=quadraticI3IncidenceForward o
  have hs : (fun j=>m (S j))=S' := by
    funext j
    have h := (i38_jet_mk_eq_iff (n:=15) _ _).mpr (actual_quadratic_W0_I3_suffix_tape_fit a b ha hb j)
    exact h.trans (w0_i3_suffix_tape_map m (X:K[X]) z0 j)
  have hv : (fun j=>m (V j))=V' := actual_quadratic_W0_I3_incidence_power_read 15 (by decide) a b ha hb
  obtain ⟨h0,h1,h2,h5,hn,ha'⟩:=actual_quadratic_W0_I3_incidence_opening_quotient 15 a b ha hb
  have nmap : (fun j=>m (n j))=n' := hn
  have amap : (fun j=>m (a0 j))=a' := ha'
  have e:=quadratic_I3_graded_ordinary_row_map m (X:K[X]) d a0 p n S V i
  have ep := quadratic_I3_graded_ordinary_row_support t (m d) a'
    (fun k=>archiveMapPair m (p k)) p' n' S' V' h0 h1 h2 h5 i
  change (⟨m (quadraticI3GradedShortA X d a0 p n S V i),
    m (quadraticI3GradedShortZ X d p S V i)⟩ : Pair _) =
      ⟨quadraticI3GradedShortA t (m d) a' p' n' S' V' i,
        quadraticI3GradedShortZ t (m d) p' S' V' i⟩
  rw [e.1,e.2,amap,nmap,hs,hv,ep.1,ep.2]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
