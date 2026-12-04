module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHeadDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling
import Mathlib.Tactic.FinCases

@[expose] public section

/-! A central pair uses only an unmarked times a singly
marked cell. Tracking the two budgets separately avoids
paying for any doubly marked cell. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord Polynomial SmallProjectiveCubicCut GradedPathHeight.MiddlePencil

variable {R : Type*} [CommRing R]

private theorem sub_degree_same {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem archive_table_X_degree (g u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ r,(q r).natDegree≤d) (w : List (Option R[X]))
    (hc : ∀ i j,(archiveCells (C g) (C u) X w i j).natDegree≤3) :
    (archiveCofactorTable (C g) (C u) X q w false false).natDegree≤3 ∧
    (archiveCofactorTable (C g) (C u) X q w false true).natDegree≤d+3 ∧
    (archiveCofactorTable (C g) (C u) X q w true false).natDegree≤d+3 := by
  refine ⟨hc 0 0,?_ ,?_⟩
  · change (q 0*archiveCells (C g) (C u) X w 0 1 -
      q 1*archiveCells (C g) (C u) X w 0 2).natDegree≤d+3
    exact sub_degree_same (natDegree_mul_le_of_le (hq 0) (hc 0 1))
      (natDegree_mul_le_of_le (hq 1) (hc 0 2))
  · change (q 0*archiveCells (C g) (C u) X w 1 0 -
      q 2*archiveCells (C g) (C u) X w 2 0).natDegree≤d+3
    exact sub_degree_same (natDegree_mul_le_of_le (hq 0) (hc 1 0))
      (natDegree_mul_le_of_le (hq 2) (hc 2 0))

theorem archive_middle_X_degree_le (g u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ r,(q r).natDegree≤d) (front : Bool) :
    markDegree (archiveCofactorMiddle (C g) (C u) X q front)≤d+6 := by
  let m:=archiveCofactorTable (C g) (C u) X q []
  let c:=archiveCofactorTable (C g) (C u) X q [some 0]
  let t:=archiveCofactorTable (C g) (C u) X q [none]
  have caps := archive_table_X_degree g u q d hq
  obtain ⟨m0,mx,my⟩ := caps [] (fun i j=>(archive_calibration_X_degree_le g u i j).1)
  obtain ⟨c0,cx,cy⟩ := caps [some 0] (fun i j=>(archive_calibration_X_degree_le g u i j).2.1)
  obtain ⟨t0,tx,ty⟩ := caps [none] (fun i j=>(archive_calibration_X_degree_le g u i j).2.2)
  have cross {a b c e : R[X]} (ha : a.natDegree≤3) (hb : b.natDegree≤d+3)
      (hc : c.natDegree≤d+3) (he : e.natDegree≤3) : (a*b-c*e).natDegree≤d+6 :=
    sub_degree_same ((natDegree_mul_le_of_le ha hb).trans (by omega))
      ((natDegree_mul_le_of_le hc he).trans (by omega))
  cases front
  · change max (colCross t c).natDegree (colCross t m).natDegree≤d+6
    exact max_le (cross t0 cx tx c0) (cross t0 mx tx m0)
  · change max (rowCross t c).natDegree (rowCross t m).natDegree≤d+6
    exact max_le (cross t0 cy ty c0) (cross t0 my ty m0)

def archiveDeckDegreeBound (d : ℕ) : Fin 6→ℕ := ![0,0,d,d+6,d+6,d]

theorem archive_deck_X_degree_le (g u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ r,(q r).natDegree≤d) (i : Fin 6) :
    markDegree (archiveCofactorDeck (C g) (C u) X q i)≤archiveDeckDegreeBound d i := by
  have hg : (C g).natDegree≤0 := (natDegree_C g).le
  have hu : (C u).natDegree≤0 := (natDegree_C u).le
  have h1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have h2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  fin_cases i
  · change max (C g*(1+C u)).natDegree (1:R[X]).natDegree≤0
    exact max_le (natDegree_mul_le_of_le hg (natDegree_add_le_of_degree_le h1 hu)) h1
  · change max (C g*(1+2*C u)).natDegree (1:R[X]).natDegree≤0
    exact max_le (natDegree_mul_le_of_le hg
      (natDegree_add_le_of_degree_le h1 (natDegree_mul_le_of_le h2 hu))) h1
  · exact max_le (hq 1) (hq 0)
  · exact archive_middle_X_degree_le g u q d hq true
  · exact archive_middle_X_degree_le g u q d hq false
  · exact max_le (sub_degree_same (hq 0) (hq 2)) (hq 0)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
