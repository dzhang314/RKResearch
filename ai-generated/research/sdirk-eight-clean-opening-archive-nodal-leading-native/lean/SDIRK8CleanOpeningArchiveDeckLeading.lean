module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDeckDegree
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.PolynomialCapRead
open Polynomial SmallProjectiveCubicCut Graded.IntegralWord
open Graded.IntegralWord.CapLead

variable {R : Type*} [CommRing R]

def PairAtCap (p : Pair R[X]) (d : ℕ) (q : Pair R) : Prop :=
  AtCap p.x d q.x ∧ AtCap p.z d q.z

theorem pair_markDegree {p : Pair R[X]} {d : ℕ} {q : Pair R}
    (h : PairAtCap p d q) : markDegree p≤d :=
  max_le h.1.1 h.2.1

theorem pair_coefficient {p : Pair R[X]} {d : ℕ} {q : Pair R}
    (h : PairAtCap p d q) : coefficientPair d p=q := by
  cases p
  cases q
  unfold coefficientPair
  rw [h.1.2,h.2.2]

end RKResearch.Certified.PolynomialCapRead

/-! The two central clock pairs only read an unshifted times
singly shifted calibration cell. Their prescribed cap is d+6
when every supplied raw cofactor has prescribed cap d. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

def leadingArchiveCofactorTable (g u : R) (q : Fin 4→R)
    (w : List (Option R)) : Two R :=
  archivePairedShift (leadingArchiveCells g u w) ⟨q 1,q 0⟩ ⟨q 2,q 0⟩

theorem archive_cofactor_table_top (g u : R) (q : Fin 4→R[X]) (r : Fin 4→R) (d : ℕ)
    (hq : ∀ k,AtCap (q k) d (r k)) (w : List (Option R[X])) (z : List (Option R))
    (hc : NineAtCap (archiveCells (C g) (C u) X w) 3 (leadingArchiveCells g u z)) :
    let T:=archiveCofactorTable (C g) (C u) X q w
    let L:=leadingArchiveCofactorTable g u r z
    AtCap (T false false) 3 (L false false) ∧
      AtCap (T false true) (d+3) (L false true) ∧
      AtCap (T true false) (d+3) (L true false) :=
  ⟨hc 0 0,sub (mul (hq 0) (hc 0 1)) (mul (hq 1) (hc 0 2)),
    sub (mul (hq 0) (hc 1 0)) (mul (hq 2) (hc 2 0))⟩

private theorem middle_cross_top {a b c e : R[X]} {p q r s : R} {d : ℕ}
    (ha : AtCap a 3 p) (hb : AtCap b (d+3) q)
    (hc : AtCap c (d+3) r) (he : AtCap e 3 s) :
    AtCap (a*b-c*e) (d+6) (p*q-r*s) := by
  have h1 : AtCap (a*b) (d+6) (p*q) := by
    simpa only [show 3+(d+3)=d+6 by omega] using mul ha hb
  have h2 : AtCap (c*e) (d+6) (r*s) := by
    simpa only [show (d+3)+3=d+6 by omega] using mul hc he
  exact sub h1 h2

def leadingArchiveCofactorMiddle (g u : R) (q : Fin 4→R) (front : Bool) : Pair R :=
  let m:=leadingArchiveCofactorTable g u q []
  let c:=leadingArchiveCofactorTable g u q [some 0]
  let t:=leadingArchiveCofactorTable g u q [none]
  if front then ⟨rowCross t c,rowCross t m⟩ else ⟨colCross t c,colCross t m⟩

theorem archive_middle_top (g u : R) (q : Fin 4→R[X]) (r : Fin 4→R) (d : ℕ)
    (hq : ∀ k,AtCap (q k) d (r k)) (front : Bool) :
    PairAtCap (archiveCofactorMiddle (C g) (C u) X q front) (d+6)
      (leadingArchiveCofactorMiddle g u r front) := by
  obtain ⟨m0,mx,my⟩:=archive_cofactor_table_top g u q r d hq [] []
    (fun i j=>(archive_calibration_cells_top g u i j).1)
  obtain ⟨c0,cx,cy⟩:=archive_cofactor_table_top g u q r d hq [some 0] [some 0]
    (fun i j=>(archive_calibration_cells_top g u i j).2.1)
  obtain ⟨t0,tx,ty⟩:=archive_cofactor_table_top g u q r d hq [none] [none]
    (fun i j=>(archive_calibration_cells_top g u i j).2.2)
  cases front
  · exact ⟨middle_cross_top t0 cx tx c0,middle_cross_top t0 mx tx m0⟩
  · exact ⟨middle_cross_top t0 cy ty c0,middle_cross_top t0 my ty m0⟩

def leadingArchiveCofactorDeck (g u : R) (q : Fin 4→R) : Fin 6→Pair R :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,
    leadingArchiveCofactorMiddle g u q true,leadingArchiveCofactorMiddle g u q false,⟨q 0-q 2,q 0⟩]

/-- Use precisely the six original cap labels 0,0,d,d+6,d+6,d. -/
theorem archive_deck_top (g u : R) (q : Fin 4→R[X]) (r : Fin 4→R) (d : ℕ)
    (hq : ∀ k,AtCap (q k) d (r k)) (i : Fin 6) :
    PairAtCap (archiveCofactorDeck (C g) (C u) X q i) (archiveDeckDegreeBound d i)
      (leadingArchiveCofactorDeck g u r i) := by
  fin_cases i
  · change AtCap (C g*(1+C u)) 0 (g*(1+u)) ∧ AtCap (1:R[X]) 0 1
    exact ⟨by simpa only [map_mul,map_add,map_one] using constant (g*(1+u)),one⟩
  · change AtCap (C g*(1+2*C u)) 0 (g*(1+2*u)) ∧ AtCap (1:R[X]) 0 1
    exact ⟨by simpa only [map_mul,map_add,map_one,map_ofNat] using constant (g*(1+2*u)),one⟩
  · exact ⟨hq 1,hq 0⟩
  · exact archive_middle_top g u q r d hq true
  · exact archive_middle_top g u q r d hq false
  · exact ⟨sub (hq 0) (hq 2),hq 0⟩

theorem archive_raw_deck_top (g u : R) (i : Fin 6) :
    PairAtCap (archiveCofactorDeck (C g) (C u) X
      (archivedRawClockCofactors (C g) (C u) X) i) (archiveDeckDegreeBound 18 i)
      (leadingArchiveCofactorDeck g u (leadingArchivedRawClockCofactors g u) i) :=
  archive_deck_top g u _ _ 18 (archive_raw_cofactors_top g u) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
