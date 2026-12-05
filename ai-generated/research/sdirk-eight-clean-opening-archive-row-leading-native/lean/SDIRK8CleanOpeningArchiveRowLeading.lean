module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNodalLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRearLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGuardTransfer
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The ordinary three rows of the raw polynomial incidence
are homogeneous in the front selected pair. Every column of
each such row has the same prescribed cap b+5+4d. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

theorem archive_forward_P_top (a : Fin 3→R) (n q : R[X]) (N Q : R) (d : ℕ)
    (hn : AtCap n d N) (hq : AtCap q d Q) :
    AtCap (archiveForwardP (fun i=>C (a i)) n q) (3*d) (archiveForwardP a N Q) := by
  have a0 : AtCap (-6*C (a 0)) 0 (-6*a 0) := by
    simpa only [map_mul,map_neg,map_ofNat] using constant (-6*a 0)
  have a1 : AtCap (6*(C (a 0)-C (a 1))) 0 (6*(a 0-a 1)) := by
    simpa only [map_mul,map_sub,map_ofNat] using constant (6*(a 0-a 1))
  have a2 : AtCap (3*C (a 1)-6*C (a 2)) 0 (3*a 1-6*a 2) := by
    simpa only [map_mul,map_sub,map_ofNat] using constant (3*a 1-6*a 2)
  have a3 : AtCap (2*C (a 2)) 0 (2*a 2) := by
    simpa only [map_mul,map_ofNat] using constant (2*a 2)
  have h0:=reindex (mul a0 (pow hq 3)) (by omega : 0+3*d=3*d) rfl
  have h1:=reindex (mul (mul a1 hn) (pow hq 2)) (by omega : (0+d)+2*d=3*d) rfl
  have h2:=reindex (mul (mul a2 (pow hn 2)) hq) (by omega : (0+2*d)+d=3*d) rfl
  have h3:=reindex (mul a3 (pow hn 3)) (by omega : 0+3*d=3*d) rfl
  exact add (add (add h0 h1) h2) h3

def leadingArchiveOrdinaryRow (g : R) (a : Fin 3→R) (ε : R) (deck : Fin 6→Pair R)
    (i : Fin 4) : Fin 3→R :=
  let p:=deck (archiveOpeningIndex i)
  let q:=g*p.z
  let y:=p.z-p.x
  let e:=leadingArchiveE g deck i
  let f:=leadingArchiveO g deck i
  let be:=leadingArchiveBE q y e f
  let ze:=leadingArchiveZE q y e f
  ![archiveForwardP a p.x q*be,ε*q*ze,ε*y*ze]

theorem archive_ordinary_row_top (g : R) (a : Fin 3→R) (ε : R)
    (deck : Fin 6→Pair R[X]) (r : Fin 6→Pair R) (rho : Pair R[X]) (i j : Fin 3) (d b : ℕ)
    (hp : PairAtCap (deck (archiveOpeningIndex i.castSucc)) d (r (archiveOpeningIndex i.castSucc)))
    (he : AtCap (archiveParameterE (C g) X deck i.castSucc) b (leadingArchiveE g r i.castSucc))
    (hf : AtCap (archiveParameterO (C g) X deck i.castSucc) b (leadingArchiveO g r i.castSucc)) :
    AtCap (archiveParameterRow (C g) X (fun k=>C (a k)) (C ε) deck rho i.castSucc j)
      (b+5+4*d) (leadingArchiveOrdinaryRow g a ε r i.castSucc j) := by
  have hq:=const_mul g hp.2
  have hy:=sub hp.2 hp.1
  obtain ⟨hB,hZ⟩:=archive_bracket_top _ _ _ _ _ _ _ _ d b hq hy he hf
  have hP:=archive_forward_P_top a _ _ _ _ d hp.1 hq
  have no : i.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last i
  unfold archiveParameterRow leadingArchiveOrdinaryRow
  simp only [ite_eq_right no]
  fin_cases j
  · exact reindex (mul hP hB) (by omega) rfl
  · exact reindex (mul (const_mul ε hq) hZ) (by omega) rfl
  · exact reindex (mul (const_mul ε hy) hZ) (by omega) rfl

def leadingArchiveRawOrdinaryRow (g u : R) (i : Fin 3) : Fin 3→R :=
  leadingArchiveOrdinaryRow g (archiveCleanForwardNumerator u) (2+4*u)
    (leadingArchiveCofactorDeck g u (leadingArchivedRawClockCofactors g u)) i.castSucc

def archiveOrdinaryRowCap : Fin 3→ℕ := ![92,92,164]

/-- Applies only to the three ordinary rows (omitted fifth row).
It reads the actual raw polynomial row, with no guard division. -/
theorem archive_raw_ordinary_row_top (g u : R) (i j : Fin 3) :
    AtCap (archiveCleanPolynomialRow (C g) (C u) X i.castSucc j)
      (archiveOrdinaryRowCap i) (leadingArchiveRawOrdinaryRow g u i j) := by
  let a:=archiveCleanForwardNumerator u
  have A : archiveCleanForwardNumerator (C u)=fun k=>C (a k) := by
    funext k
    fin_cases k
    · change 1+C u=C (1+u)
      simp only [map_add,map_one]
    · change C u-4=C (u-4)
      simp only [map_sub,map_ofNat]
    · change 5-2*C u=C (5-2*u)
      simp only [map_sub,map_mul,map_ofNat]
  have eps : 2+4*C u=C (2+4*u) := by simp only [map_add,map_mul,map_ofNat]
  let Q:=archivedRawClockCofactors (C g) (C u) X
  let deck:=archiveCofactorDeck (C g) (C u) X Q
  let r:=leadingArchiveCofactorDeck g u (leadingArchivedRawClockCofactors g u)
  let d:=archiveDeckDegreeBound 18 (archiveOpeningIndex i.castSucc)
  have hp : PairAtCap (deck (archiveOpeningIndex i.castSucc)) d (r (archiveOpeningIndex i.castSucc)) :=
    archive_raw_deck_top g u (archiveOpeningIndex i.castSucc)
  obtain ⟨e,o⟩:=archive_raw_nodal_top g u i
  have read:=archive_ordinary_row_top g a (2+4*u) deck r
    (archiveCofactorFifth (C g) (C u) X Q) i j d 87 hp e o
  have cap : 87+5+4*d=archiveOrdinaryRowCap i := by fin_cases i <;> rfl
  unfold archiveCleanPolynomialRow
  rw [A,eps]
  exact reindex read cap rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
