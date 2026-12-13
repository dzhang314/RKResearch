module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IntegralOpeningReads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The four observed deck positions, three opening amplitudes and
three doubled forward entries in a common original W=0 quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

def quadraticW0I3IncidenceOpeningQ {R : Type*} [CommRing R] (width : ℕ) (t z : R) : Fin 3→R :=
  ![quadraticTapeRead t z (quadraticTapePrefix width quadraticW0R0SmallTape),
    13*quadraticTapeRead t z (quadraticTapePrefix width quadraticW0R1SmallTape),
    13*quadraticTapeRead t z (quadraticTapePrefix width quadraticW0R2SmallTape)]

def quadraticI3IncidenceOpeningDeck {R : Type*} [CommRing R] (t o : R) (Q : Fin 3→R) :
    Fin 6→Pair R :=
  ![⟨t*(4+o),2⟩,⟨t*(3+o),1⟩,⟨t*Q 1,Q 0⟩,⟨0,0⟩,⟨0,0⟩,⟨Q 0-t*Q 2,Q 0⟩]

def quadraticI3IncidenceOpeningNumerators {R : Type*} [CommRing R] (o : R) (Q : Fin 3→R) : Fin 3→R :=
  ![4+o,3+o,Q 1]

def quadraticI3IncidenceForward {R : Type*} [CommRing R] (o : R) : Fin 3→R :=
  ![4+o,-6+o,6-2*o]

private theorem w0_i3_opening_tape_map {K R : Type*} [CommRing K] [CommRing R]
    (m : K[X]→+*R) (z : K[X]) (width : ℕ) (nil : (m X)^width=0) (P : QuadraticTimeTapes) :
    m (quadraticTapeRead X z P)=quadraticTapeRead (m X) (m z) (quadraticTapePrefix width P) :=
  (quadratic_tape_map m X z P).trans (quadratic_tape_prefix_read_of_nil (m X) (m z) width P nil).symm

theorem actual_quadratic_W0_I3_incidence_opening_quotient {K : Type*} [Field K] [CharZero K]
    (h : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K h
    let t:=m X
    let z:=m (C (a+b))
    let o:=z^3-9*z
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let l:=C (quadraticW0R0SmallDen:K)
    let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let w:=quadraticI3IntegerSlotWeights l s
    let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
    let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
    let Q:=quadraticW0I3IncidenceOpeningQ (h+1) t z
    let P:=quadraticI3IncidenceOpeningDeck t o Q
    archiveMapPair m (p 0)=P 0 ∧ archiveMapPair m (p 1)=P 1 ∧
      archiveMapPair m (p 2)=P 2 ∧ archiveMapPair m (p 5)=P 5 ∧
      (fun i=>m (n i))=quadraticI3IncidenceOpeningNumerators o Q ∧
      (fun i=>m (2*archiveCleanForwardNumerator u i))=quadraticI3IncidenceForward o := by
  let m:=i38JetMk K h
  let t:=m (X:K[X])
  let z0:=C (a+b)
  let z:=m z0
  let o:=z^3-9*z
  let o0 : K[X]:=C ((a+b)^3-9*(a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l:=C (quadraticW0R0SmallDen:K)
  let s:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let w:=quadraticI3IntegerSlotWeights l s
  let p:=quadraticI3SlotScaledDeck w (quadraticI3ShortDeck u v q)
  let n:=quadraticI3SlotScaledOpenings w (quadraticI3ShortOpenings u q)
  let Q:=quadraticW0I3IncidenceOpeningQ (h+1) t z
  let P:=quadraticI3IncidenceOpeningDeck t o Q
  let Q0:=quadraticTapeRead (X:K[X]) z0 quadraticW0R0SmallTape
  let Q1:=13*quadraticTapeRead (X:K[X]) z0 quadraticW0R1SmallTape
  let Q2:=13*quadraticTapeRead (X:K[X]) z0 quadraticW0R2SmallTape
  have nil : (m (X:K[X]))^(h+1)=0 := i38_jet_mk_nil (K:=K) h
  have ho : m o0=o := by
    let F:=m.comp (C : K→+*K[X])
    change F ((a+b)^3-9*(a+b))=F (a+b)^3-9*F (a+b)
    simp only [map_sub,map_mul,map_ofNat,map_pow]
  have hQ0 : m Q0=Q 0 := w0_i3_opening_tape_map m z0 (h+1) nil _
  have hQ1 : m Q1=Q 1 := by
    change m (13*quadraticTapeRead X z0 quadraticW0R1SmallTape)=
      13*quadraticTapeRead t z (quadraticTapePrefix (h+1) quadraticW0R1SmallTape)
    rw [map_mul,map_ofNat,w0_i3_opening_tape_map m z0 (h+1) nil]
  have hQ2 : m Q2=Q 2 := by
    change m (13*quadraticTapeRead X z0 quadraticW0R2SmallTape)=
      13*quadraticTapeRead t z (quadraticTapePrefix (h+1) quadraticW0R2SmallTape)
    rw [map_mul,map_ofNat,w0_i3_opening_tape_map m z0 (h+1) nil]
  obtain ⟨H0,H1,H2,H5,Hn,Ha⟩:=actual_quadratic_W0_I3_integral_opening_reads a b ha hb
  have e0 : p 0=⟨X*(4+o0),2⟩ := H0
  have e1 : p 1=⟨X*(3+o0),1⟩ := H1
  have e2 : p 2=⟨X*Q1,Q0⟩ := H2
  have e5 : p 5=⟨Q0-X*Q2,Q0⟩ := H5
  have en : n=![4+o0,3+o0,Q1] := Hn
  have ea : (fun i=>2*archiveCleanForwardNumerator u i)=![4+o0,-6+o0,6-2*o0] := Ha
  change archiveMapPair m (p 0)=P 0 ∧ archiveMapPair m (p 1)=P 1 ∧
    archiveMapPair m (p 2)=P 2 ∧ archiveMapPair m (p 5)=P 5 ∧
    (fun i=>m (n i))=quadraticI3IncidenceOpeningNumerators o Q ∧
    (fun i=>m (2*archiveCleanForwardNumerator u i))=quadraticI3IncidenceForward o
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [e0]
    change (⟨m (X*(4+o0)),m 2⟩ : Pair _) = ⟨t*(4+o),2⟩
    simp only [map_mul,map_add,map_ofNat,ho,t]
  · rw [e1]
    change (⟨m (X*(3+o0)),m 1⟩ : Pair _) = ⟨t*(3+o),1⟩
    simp only [map_mul,map_add,map_ofNat,map_one,ho,t]
  · rw [e2]
    change (⟨m (X*Q1),m Q0⟩ : Pair _) = ⟨t*Q 1,Q 0⟩
    simp only [map_mul,hQ1,hQ0,t]
  · rw [e5]
    change (⟨m (Q0-X*Q2),m Q0⟩ : Pair _) = ⟨Q 0-t*Q 2,Q 0⟩
    simp only [map_sub,map_mul,hQ0,hQ2,t]
  · rw [en]
    funext i
    fin_cases i
    · change m (4+o0)=4+o
      rw [map_add,map_ofNat,ho]
    · change m (3+o0)=3+o
      rw [map_add,map_ofNat,ho]
    · exact hQ1
  · have ee := congrArg (fun b : Fin 3→K[X]=>fun i=>m (b i)) ea
    change (fun i=>m (2*archiveCleanForwardNumerator u i))=(fun i=>m ((![4+o0,-6+o0,6-2*o0] : Fin 3→K[X]) i)) at ee
    rw [ee]
    funext i
    fin_cases i
    · change m (4+o0)=4+o
      rw [map_add,map_ofNat,ho]
    · change m (-6+o0)= -6+o
      rw [map_add,map_neg,map_ofNat,ho]
    · change m (6-2*o0)=6-2*o
      simp only [map_sub,map_mul,map_ofNat,ho]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
