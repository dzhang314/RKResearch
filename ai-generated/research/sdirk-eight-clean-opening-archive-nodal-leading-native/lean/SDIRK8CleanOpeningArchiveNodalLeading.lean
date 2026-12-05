module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDeckLeading
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Each nodal row restores the cap of the omitted clock by
its front multiplier and uses the final clock once. This reads the
literal E/O words at cap 4d+15 for each of the first three rows. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord
open IntegralWord.CapLead
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

/-- Same filtered list as archivePairWord with a prescribed
cap attached to each marked pair. -/
def archiveCapPairWord (deck : Fin 6→Pair R[X]) (d : ℕ) (i : Fin 4) : Word R :=
  ((List.finRange 5).filter (fun j=>decide (j.val≠i.val))).map
    (fun j=>let k : Fin 6:=⟨j.val,by have h:=j.isLt;omega⟩
      some (archiveDeckDegreeBound d k,deck k))

theorem archive_cap_pair_word_source (deck : Fin 6→Pair R[X]) (d : ℕ) (i : Fin 4) :
    (archiveCapPairWord deck d i).map sourceLetter=archivePairWord deck i := by
  simp only [archiveCapPairWord,archivePairWord,List.map_map,Function.comp_def,sourceLetter]

theorem archive_cap_pair_word_top (deck : Fin 6→Pair R[X]) (r : Fin 6→Pair R) (d : ℕ)
    (h : ∀ j,PairAtCap (deck j) (archiveDeckDegreeBound d j) (r j)) (i : Fin 4) :
    (archiveCapPairWord deck d i).map topLetter=archivePairWord r i := by
  have read (j : Fin 6) : coefficientPair (archiveDeckDegreeBound d j) (deck j)=r j :=
    pair_coefficient (h j)
  simp only [archiveCapPairWord,archivePairWord,List.map_map,Function.comp_def,topLetter,read]

private theorem archive_cap_pair_word_paid (deck : Fin 6→Pair R[X]) (r : Fin 6→Pair R) (d : ℕ)
    (h : ∀ j,PairAtCap (deck j) (archiveDeckDegreeBound d j) (r j)) (i : Fin 3) :
    Paid (archiveCapPairWord deck d i.castSucc) := by
  have cap (j : Fin 6) := pair_markDegree (h j)
  fin_cases i
  · exact ⟨cap 1,cap 2,cap 3,cap 4,trivial⟩
  · exact ⟨cap 0,cap 2,cap 3,cap 4,trivial⟩
  · exact ⟨cap 0,cap 1,cap 3,cap 4,trivial⟩

theorem archive_cap_pair_word_budget (deck : Fin 6→Pair R[X]) (d : ℕ) (i : Fin 3) :
    archiveDeckDegreeBound d (archiveOpeningIndex i.castSucc)+
      capSum (archiveCapPairWord deck d i.castSucc)=3*d+12 := by
  fin_cases i
  · change 0+(0+(d+((d+6)+((d+6)+0))))=_
    omega
  · change 0+(0+(d+((d+6)+((d+6)+0))))=_
    omega
  · change d+(0+(0+((d+6)+((d+6)+0))))=_
    omega

def leadingArchiveE (g : R) (pairs : Fin 6→Pair R) (i : Fin 4) : R :=
  g*(pairs (archiveOpeningIndex i)).z*
    leadingSignedFlow g (some (pairs 5)::archivePairWord pairs i) 0

def leadingArchiveO (g : R) (pairs : Fin 6→Pair R) (i : Fin 4) : R :=
  let p:=pairs (archiveOpeningIndex i)
  let q:=pairs 5
  (p.x*q.z-p.z*q.x)*leadingSignedFlow g (archivePairWord pairs i++[none]) 0

theorem archive_nodal_top (g : R) (deck : Fin 6→Pair R[X]) (r : Fin 6→Pair R) (d : ℕ)
    (h : ∀ j,PairAtCap (deck j) (archiveDeckDegreeBound d j) (r j)) (i : Fin 3) :
    AtCap (archiveParameterE (C g) X deck i.castSucc) (4*d+15)
      (leadingArchiveE g r i.castSucc) ∧
    AtCap (archiveParameterO (C g) X deck i.castSucc) (4*d+15)
      (leadingArchiveO g r i.castSucc) := by
  let I:=i.castSucc
  let c:=archiveDeckDegreeBound d (archiveOpeningIndex I)
  let p:=deck (archiveOpeningIndex I)
  let p0:=r (archiveOpeningIndex I)
  let t:=deck 5
  let t0:=r 5
  let w:=archiveCapPairWord deck d I
  have hp : PairAtCap p c p0 := h (archiveOpeningIndex I)
  have ht : PairAtCap t d t0 := h 5
  have paid : Paid w := archive_cap_pair_word_paid deck r d h i
  have budget : c+capSum w=3*d+12 := archive_cap_pair_word_budget deck d i
  have src : w.map sourceLetter=archivePairWord deck I:=archive_cap_pair_word_source deck d I
  have top : w.map topLetter=archivePairWord r I:=archive_cap_pair_word_top deck r d h I
  have read (a : Word R) (ha : Paid a) :
      AtCap (signedArchiveFlow (C g) X (a.map sourceLetter) 0) (capSum a+3)
        (leadingSignedFlow g (a.map topLetter) 0) :=
    signed_archive_flow_top g a 0 ha
  have e:=read (some (d,t)::w) ⟨pair_markDegree ht,paid⟩
  change AtCap (signedArchiveFlow (C g) X (some t::w.map sourceLetter) 0)
    (d+capSum w+3) (leadingSignedFlow g (some (coefficientPair d t)::w.map topLetter) 0) at e
  rw [src,top,pair_coefficient ht] at e
  have ee:=mul (const_mul g hp.2) e
  have ecap : c+(d+capSum w+3)=4*d+15 := by omega
  rw [ecap] at ee
  have o:=read (w++[none]) ((paid_append _ _).2 ⟨paid,trivial⟩)
  have oc : capSum (w++[none])=capSum w := by
    simp only [capSum_append,capSum,Nat.add_zero]
  have os : (w++[none]).map sourceLetter=archivePairWord deck I++[none] := by
    simp only [List.map_append,List.map_cons,List.map_nil,sourceLetter,src]
  have ot : (w++[none]).map topLetter=archivePairWord r I++[none] := by
    simp only [List.map_append,List.map_cons,List.map_nil,topLetter,top]
  rw [oc,os,ot] at o
  have oo:=mul (sub (mul hp.1 ht.2) (mul hp.2 ht.1)) o
  have ocap : (c+d)+(capSum w+3)=4*d+15 := by omega
  rw [ocap] at oo
  exact ⟨ee,oo⟩

theorem archive_raw_nodal_top (g u : R) (i : Fin 3) :
    let deck:=archiveCofactorDeck (C g) (C u) X (archivedRawClockCofactors (C g) (C u) X)
    let top:=leadingArchiveCofactorDeck g u (leadingArchivedRawClockCofactors g u)
    AtCap (archiveParameterE (C g) X deck i.castSucc) 87 (leadingArchiveE g top i.castSucc) ∧
    AtCap (archiveParameterO (C g) X deck i.castSucc) 87 (leadingArchiveO g top i.castSucc) :=
  archive_nodal_top g _ _ 18 (archive_raw_deck_top g u) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
