module

public import RKCert.ReviewedNative.PolynomialFixedCapRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSignedLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCells
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The first-opening head is constant in the opposite variable.
Use its already-proved divided-head identity, then read the
signed opposite tail at its fixed coefficient cap. The actual
calibration tables use only constant clock letters and strict hops. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord
open IntegralWord.CapLead
open RKResearch.Certified.PolynomialCapRead (AtCap)

variable {R : Type*} [CommRing R]

def leadingBalancedFlow (g u : R) (w : List (Option (Pair R))) : R :=
  2*g^2*u^2*(u-1)*leadingSignedFlow g w 0-
  2*g*u*(2*u-1)*(u-2)*leadingSignedFlow g w 1+
  2*(u-1)^2*(u-2)*leadingSignedFlow g w 2

/-- Read the homogeneous balanced word at the sum of all mark
caps plus three, without dividing by a coefficient or cofactor. -/
theorem balanced_archive_flow_top (g u : R) (w : Word R) (paid : Paid w) :
    AtCap (balancedArchiveFlow (C g) (C u) X (w.map sourceLetter))
      (capSum w+3) (leadingBalancedFlow g u (w.map topLetter)) := by
  let z := w.map sourceLetter
  let a := 2*g^2*u^2*(u-1)
  let b := 2*g*u*(2*u-1)*(u-2)
  let c := 2*(u-1)^2*(u-2)
  have hd : balancedArchiveFlow (C g) (C u) X z=
      C a*signedArchiveFlow (C g) X z 0-
      C b*signedArchiveFlow (C g) X z 1+
      C c*signedArchiveFlow (C g) X z 2 := by
    rw [balanced_archive_divided_head]
    simp only [a,b,c,map_mul,map_sub,map_pow,map_one,map_ofNat]
  change AtCap (balancedArchiveFlow (C g) (C u) X z) (capSum w+3)
    (leadingBalancedFlow g u (w.map topLetter))
  rw [hd]
  have h (j : ℕ) : AtCap (signedArchiveFlow (C g) X z j) (capSum w+3)
      (leadingSignedFlow g (w.map topLetter) j) :=
    signed_archive_flow_top g w j paid
  exact PolynomialCapRead.add
    (PolynomialCapRead.sub (PolynomialCapRead.const_mul a (h 0))
      (PolynomialCapRead.const_mul b (h 1)))
    (PolynomialCapRead.const_mul c (h 2))

noncomputable def constantCapClockLetter : Option R→Letter R
  | none=>none
  | some x=>some (0,⟨C x,1⟩)

noncomputable def constantCapClockWord (w : List (Option R)) : Word R :=
  w.map constantCapClockLetter

/-- The cap-zero markings retain exactly the clock words
used by the archive calibration, at the image of C. -/
theorem constant_clock_word_spec (w : List (Option R)) :
    Paid (constantCapClockWord w) ∧ capSum (constantCapClockWord w)=0 ∧
    (constantCapClockWord w).map sourceLetter=(w.map (Option.map C)).map affine ∧
    (constantCapClockWord w).map topLetter=w.map affine := by
  induction w with
  | nil=>exact ⟨trivial,rfl,rfl,rfl⟩
  | cons x w ih=>
    obtain ⟨hp,hcap,hs,ht⟩:=ih
    cases x with
    | none=>
      refine ⟨hp,hcap,?_,?_⟩
      · change none::(constantCapClockWord w).map sourceLetter=
          none::(w.map (Option.map C)).map affine
        rw [hs]
      · change none::(constantCapClockWord w).map topLetter=none::w.map affine
        rw [ht]
    | some x=>
      refine ⟨?_,?_,?_,?_⟩
      · exact ⟨max_le (natDegree_C x).le natDegree_one.le,hp⟩
      · change 0+capSum (constantCapClockWord w)=0
        rw [hcap]
      · change some ⟨C x,1⟩::(constantCapClockWord w).map sourceLetter=
          some ⟨C x,1⟩::(w.map (Option.map C)).map affine
        rw [hs]
      · change some (coefficientPair 0 (⟨C x,1⟩ : Pair R[X]))::
          (constantCapClockWord w).map topLetter=some ⟨x,1⟩::w.map affine
        rw [ht]
        simp only [coefficientPair,coeff_C_zero,AddMonoidAlgebra.coeff_one_zero]

private theorem clock_slot_C_map (i : Fin 3) :
    (archiveClockSlot (R:=R) i).map (Option.map C)=archiveClockSlot (R:=R[X]) i := by
  fin_cases i <;> simp [archiveClockSlot]

def leadingArchiveRawCells (g u : R) (w : List (Option R)) : RegularClock.NineCells R :=
  fun i j=>leadingBalancedFlow g u ((archiveClockSlot j++(w++archiveClockSlot i)).map affine)

def leadingArchiveCells (g u : R) (w : List (Option R)) : RegularClock.NineCells R :=
  RegularClock.reflected (leadingArchiveRawCells g u w)

theorem archive_raw_cells_top (g u : R) (w : List (Option R)) (i j : Fin 3) :
    AtCap (archiveRawCells (C g) (C u) X (w.map (Option.map C)) i j) 3
      (leadingArchiveRawCells g u w i j) := by
  let z := archiveClockSlot j++(w++archiveClockSlot i)
  obtain ⟨hp,hcap,hs,ht⟩:=constant_clock_word_spec z
  have top:=balanced_archive_flow_top g u (constantCapClockWord z) hp
  rw [hcap,hs,ht] at top
  simpa only [Nat.zero_add,archiveRawCells,leadingArchiveRawCells,z,List.map_append,
    clock_slot_C_map] using top

/-- The reflection changes the marked output row by subtraction,
so the same cap read applies to the actual reflected cells. -/
theorem archive_cells_top (g u : R) (w : List (Option R)) (i j : Fin 3) :
    AtCap (archiveCells (C g) (C u) X (w.map (Option.map C)) i j) 3
      (leadingArchiveCells g u w i j) := by
  unfold archiveCells leadingArchiveCells RegularClock.reflected
  by_cases hi : i=1
  · simp only [ite_eq_left hi]
    exact PolynomialCapRead.sub (archive_raw_cells_top g u w 2 j)
      (archive_raw_cells_top g u w 1 j)
  · simp only [ite_eq_right hi]
    exact archive_raw_cells_top g u w i j

theorem archive_calibration_cells_top (g u : R) (i j : Fin 3) :
    AtCap (archiveCells (C g) (C u) X [] i j) 3
      (leadingArchiveCells g u [] i j) ∧
    AtCap (archiveCells (C g) (C u) X [some 0] i j) 3
      (leadingArchiveCells g u [some 0] i j) ∧
    AtCap (archiveCells (C g) (C u) X [none] i j) 3
      (leadingArchiveCells g u [none] i j) := by
  refine ⟨archive_cells_top g u [] i j,?_,archive_cells_top g u [none] i j⟩
  simpa using archive_cells_top g u [some 0] i j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
