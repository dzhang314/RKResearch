module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOrdinaryQuotient
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IntegralShortCancel

@[expose] public section

/-! The actual signed short model has one tape-side expression in the
16-slot quotient. Its zero is still an independent premise. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_zero_iff)

def quadraticW0I3IncidenceTapeWedge {R : Type*} [CommRing R] (t z : R) (i j : Fin 3) : R :=
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 t z
  quadraticI3ShortWedge (quadraticI3IncidenceOpeningDeck t o Q)
    (quadraticI3IncidenceOpeningNumerators o Q) i j

def quadraticW0I3IncidenceTapeSigned {R : Type*} [CommRing R] (t z d : R) : R :=
  quadraticI3SignedShort (fun i=>(quadraticW0I3IncidenceTapeRow t z d i).x)
    (fun i=>(quadraticW0I3IncidenceTapeRow t z d i).z)
    (quadraticW0I3IncidenceTapeWedge t z)

private theorem w0_i3_signed_short_map {R U : Type*} [CommRing R] [CommRing U]
    (m : R→+*U) (A Z : Fin 3→R) (W : Fin 3→Fin 3→R) :
    m (quadraticI3SignedShort A Z W)=
      quadraticI3SignedShort (fun i=>m (A i)) (fun i=>m (Z i)) (fun i j=>m (W i j)) := by
  simp only [quadraticI3SignedShort,map_mul,map_sub,map_add]

theorem actual_quadratic_W0_I3_incidence_signed_quotient {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 15
    m (quadraticW0I3IntegralModel a b ha hb)=
      quadraticW0I3IncidenceTapeSigned (m X) (m (C (a+b))) (m (C (quadraticW0Den:K))) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let d:=m (C (quadraticW0Den:K))
  let o:=z^3-9*z
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l:=C (quadraticW0R0SmallDen:K)
  let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let w:=quadraticI3IntegerSlotWeights l s
  let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let Q:=quadraticW0I3IncidenceOpeningQ 16 t z
  let P:=quadraticI3IncidenceOpeningDeck t o Q
  let N:=quadraticI3IncidenceOpeningNumerators o Q
  let A : Fin 3→K[X]:=fun i=>(quadraticW0I3IncidenceActualRow a b ha hb i).x
  let Z : Fin 3→K[X]:=fun i=>(quadraticW0I3IncidenceActualRow a b ha hb i).z
  let A' : Fin 3→I38JetQuotient K 15:=fun i=>(quadraticW0I3IncidenceTapeRow t z d i).x
  let Z' : Fin 3→I38JetQuotient K 15:=fun i=>(quadraticW0I3IncidenceTapeRow t z d i).z
  have rows (i : Fin 3) :
      archiveMapPair m (quadraticW0I3IncidenceActualRow a b ha hb i)=
        quadraticW0I3IncidenceTapeRow t z d i :=
    actual_quadratic_W0_I3_incidence_ordinary_quotient a b ha hb i
  have ma : (fun i=>m (A i))=A' := by
    funext i
    have e:=congrArg (fun r : Pair (I38JetQuotient K 15)=>r.x) (rows i)
    change m (A i)=A' i at e
    exact e
  have mz : (fun i=>m (Z i))=Z' := by
    funext i
    have e:=congrArg (fun r : Pair (I38JetQuotient K 15)=>r.z) (rows i)
    change m (Z i)=Z' i at e
    exact e
  obtain ⟨h0,h1,h2,_,hn,_⟩:=actual_quadratic_W0_I3_incidence_opening_quotient 15 a b ha hb
  have mn : (fun i=>m (n i))=N := hn
  have mw : (fun i j=>m (quadraticI3ShortWedge p n i j))=quadraticW0I3IncidenceTapeWedge t z := by
    funext i j
    change m (quadraticI3ShortWedge p n i j)=quadraticI3ShortWedge P N i j
    rw [quadratic_I3_short_wedge_map,mn]
    exact quadratic_I3_short_wedge_support (fun k=>archiveMapPair m (p k)) P N h0 h1 h2 i j
  change m (quadraticI3SignedShort A Z (quadraticI3ShortWedge p n))=
    quadraticI3SignedShort A' Z' (quadraticW0I3IncidenceTapeWedge t z)
  rw [w0_i3_signed_short_map,ma,mz,mw]

theorem actual_quadratic_I3_W0_of_incidence_tape_zero {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (hzero : let m:=i38JetMk K 15
      quadraticW0I3IncidenceTapeSigned (m X) (m (C (a+b))) (m (C (quadraticW0Den:K)))=0) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  apply actual_quadratic_I3_W0_of_integral_short_fit a b ha hb
  exact (i38_jet_mk_zero_iff (n:=15) _).mp
    ((actual_quadratic_W0_I3_incidence_signed_quotient a b ha hb).trans hzero)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
