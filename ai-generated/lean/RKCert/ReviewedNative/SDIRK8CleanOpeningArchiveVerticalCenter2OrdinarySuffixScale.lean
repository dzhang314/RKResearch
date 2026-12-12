module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only slot 4 is scaled here. It is a shared suffix mark, not
an ordinary opening clock and not the fifth-pair defect. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

def putFourth (p : Fin 6→Pair R) (q : Pair R) : Fin 6→Pair R :=
  fun j=>if j=4 then q else p j

private theorem suffix_fourth_scale (g s : R) (p : Fin 6→Pair R) (T : ℕ→R) (j : ℕ) :
    readSuffix g (putFourth p (archiveScalePair s (p 4))) T j=s*readSuffix g p T j := by
  let p':=putFourth p (archiveScalePair s (p 4))
  have p3 : p' 3=p 3 := rfl
  have p4 : p' 4=archiveScalePair s (p 4) := rfl
  change readSuffix g p' T j=_
  simp only [readSuffix,suffixWord,p3,p4,readTerminal,archiveScalePair]
  ring

private theorem word_fourth_scale (g s : R) (p : Fin 6→Pair R) (T : ℕ→R) (i : Fin 3) :
    let p':=putFourth p (archiveScalePair s (p 4))
    finishWord p' i (readSuffix g p' T)=s*finishWord p i (readSuffix g p T) := by
  let p':=putFourth p (archiveScalePair s (p 4))
  have m₁ : p' (firstMark i)=p (firstMark i) := by fin_cases i <;> rfl
  have m₂ : p' (secondMark i)=p (secondMark i) := by fin_cases i <;> rfl
  have read (j : ℕ) : readSuffix g p' T j=s*readSuffix g p T j :=
    suffix_fourth_scale g s p T j
  change finishWord p' i (readSuffix g p' T)=_
  simp only [finishWord,m₁,m₂,twoMarks,read]
  ring

theorem factored_ordinary_row_fourth_scale (c : Fin 3) (η g v : R) (a : Fin 3→R)
    (ε : R) (p : Fin 6→Pair R) (d s : R) (i j : Fin 3) :
    factoredOrdinaryRow c η g v a ε (putFourth p (archiveScalePair s (p 4))) d i j=
      s*factoredOrdinaryRow c η g v a ε p d i j := by
  let p':=putFourth p (archiveScalePair s (p 4))
  let P:=ordinaryPair p i
  let B:=factoredNodal c η g v p d i
  let B':=factoredNodal c η g v p' d i
  let q:=g*P.z
  let y:=P.z-P.x
  have clock : ordinaryPair p' i=P := by fin_cases i <;> rfl
  have p5 : p' 5=p 5 := rfl
  have word (T : ℕ→R) : finishWord p' i (readSuffix g p' T)=
      s*finishWord p i (readSuffix g p T) := word_fourth_scale g s p T i
  have e : B'=⟨s*B.main,s*B.eCorrection,s*B.oCorrection⟩ := by
    simp only [B',B,factoredNodal,p5,clock,word,P]
    congr 1 <;> ring
  have be : archiveCenterBE c v q y B'=s*archiveCenterBE c v q y B := by
    rw [e]
    simp only [archiveCenterBE,archiveDividedBE]
    ring
  have ze : archiveCenterZE c v q y B'=s*archiveCenterZE c v q y B := by
    rw [e]
    simp only [archiveCenterZE,archiveDividedZE]
    ring
  change factoredOrdinaryRow c η g v a ε p' d i j=_
  rw [factoredOrdinaryRow,clock]
  change (![archiveForwardP a P.x q*archiveCenterBE c v q y B',
    ε*q*archiveCenterZE c v q y B',ε*y*archiveCenterZE c v q y B'] : Fin 3→R) j=
    s*(![archiveForwardP a P.x q*archiveCenterBE c v q y B,
      ε*q*archiveCenterZE c v q y B,ε*y*archiveCenterZE c v q y B] : Fin 3→R) j
  rw [be,ze]
  fin_cases j <;> simp <;> ring

theorem factored_ordinary_det_fourth_scale (c : Fin 3) (η g v : R) (a : Fin 3→R)
    (ε : R) (p : Fin 6→Pair R) (d s : R) :
    incidenceDet (factoredOrdinaryRow c η g v a ε (putFourth p (archiveScalePair s (p 4))) d)=
      s^3*incidenceDet (factoredOrdinaryRow c η g v a ε p d) := by
  have rows : factoredOrdinaryRow c η g v a ε (putFourth p (archiveScalePair s (p 4))) d=
      fun i j=>s*factoredOrdinaryRow c η g v a ε p d i j := by
    funext i j
    exact factored_ordinary_row_fourth_scale c η g v a ε p d s i j
  rw [rows,incidenceDet_row_scale]
  ring

/-- Pull the exact peeled factor out of each of the three ordinary rows.
This is an equality of actual minors, not a nonzero leading read. -/
theorem actual_center_two_minor_fourth_peel (η g u v s : R) (p : Fin 6→Pair R)
    (q : Pair R) (fit : archiveRawReducedDeck g u v=rescaleDeck η p)
    (fourth : p 4=archiveScalePair (η*s) q) :
    archiveCenterMinor 2 g u v ((3:Fin 4).succAbove)=
      η^12*s^3*incidenceDet (factoredOrdinaryRow 2 η g v (archiveCleanForwardNumerator u)
        (2+4*u) (putFourth p q) (-g*verticalRest 2 v*archiveRawNormalizedR g u v 2)) := by
  let pp:=putFourth p q
  have back : putFourth pp (archiveScalePair (η*s) (pp 4))=p := by
    funext j
    by_cases same : j=4
    · subst j
      change archiveScalePair (η*s) q=p 4
      exact fourth.symm
    · simp only [pp,putFourth,ite_eq_right same]
  let d:=-g*verticalRest 2 v*archiveRawNormalizedR g u v 2
  let a:=archiveCleanForwardNumerator u
  have scale : incidenceDet (factoredOrdinaryRow 2 η g v a (2+4*u) p d)=
      (η*s)^3*incidenceDet (factoredOrdinaryRow 2 η g v a (2+4*u) pp d) := by
    have alg:=factored_ordinary_det_fourth_scale 2 η g v a (2+4*u) pp d (η*s)
    rwa [back] at alg
  rw [factor_actual_center_two η g u v p fit]
  change η^9*incidenceDet (factoredOrdinaryRow 2 η g v a (2+4*u) p d)=_
  rw [scale]
  change η^9*((η*s)^3*incidenceDet (factoredOrdinaryRow 2 η g v a (2+4*u) pp d))=
    η^12*s^3*incidenceDet (factoredOrdinaryRow 2 η g v a (2+4*u) pp d)
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
