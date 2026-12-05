module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawLeading
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only the diagonal variable is now free; the opposite-leading
evaluator has already removed the opposite variable. Each strict hop
costs one diagonal degree. This ledger uses no numerical sample. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord RegularClock
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

private theorem same_sub_degree {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

theorem leading_signed_diagonal_degree (w : List (Option (Pair R[X]))) (j : ℕ) :
    (leadingSignedFlow (X:R[X]) w j).natDegree≤wordDegree 1 w+2 := by
  have h:=flow_natDegree_le (X:R[X]) 1 natDegree_X_le (w++[none,none]) j
  rw [wordDegree_append] at h
  change (flow (X:R[X]) (w++[none,none]) j).natDegree≤wordDegree 1 w+2 at h
  unfold leadingSignedFlow
  simpa only [Nat.zero_add] using natDegree_mul_le_of_le (natDegree_ofNat 2).le h

theorem leading_balanced_diagonal_degree (u : R) (w : List (Option (Pair R[X]))) :
    (leadingBalancedFlow (X:R[X]) (C u) w).natDegree≤wordDegree 1 w+4 := by
  have hu : (C u).natDegree≤0 := (natDegree_C u).le
  have h1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have h2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  have hx : (X:R[X]).natDegree≤1 := natDegree_X_le
  have ux :=same_sub_degree hu h1
  have uy :=same_sub_degree hu h2
  have uz :=same_sub_degree (natDegree_mul_le_of_le h2 hu) h1
  have sqx : ((X:R[X])^2).natDegree≤2 := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le 2 hx
  have sqU : ((C u)^2).natDegree≤0 := by
    simpa only [Nat.mul_zero] using natDegree_pow_le_of_le 2 hu
  have sqUx : ((C u-1)^2).natDegree≤0 := by
    simpa only [Nat.mul_zero] using natDegree_pow_le_of_le 2 ux
  have a :=natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le h2 sqx) sqU) ux
  have b :=natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le h2 hx) hu) uz) uy
  have c :=natDegree_mul_le_of_le (natDegree_mul_le_of_le h2 sqUx) uy
  unfold leadingBalancedFlow
  exact natDegree_add_le_of_degree_le
    (same_sub_degree
      ((natDegree_mul_le_of_le a (leading_signed_diagonal_degree w 0)).trans (by omega))
      ((natDegree_mul_le_of_le b (leading_signed_diagonal_degree w 1)).trans (by omega)))
    ((natDegree_mul_le_of_le c (leading_signed_diagonal_degree w 2)).trans (by omega))

private theorem diagonal_slot_degree (i : Fin 3) :
    wordDegree 1 ((archiveClockSlot (R:=R[X]) i).map affine)≤1 := by
  fin_cases i <;> simp [archiveClockSlot,affine,wordDegree,letterDegree,markDegree]

theorem leading_cells_diagonal_degree (u : R) (w : List (Option R[X])) (d : ℕ)
    (hd : wordDegree 1 (w.map affine)≤d) (i j : Fin 3) :
    (leadingArchiveCells (X:R[X]) (C u) w i j).natDegree≤d+6 := by
  have raw (i j : Fin 3) :
      (leadingArchiveRawCells (X:R[X]) (C u) w i j).natDegree≤d+6 := by
    unfold leadingArchiveRawCells
    refine (leading_balanced_diagonal_degree u _).trans ?_
    simp only [List.map_append,wordDegree_append]
    have hi:=diagonal_slot_degree (R:=R) i
    have hj:=diagonal_slot_degree (R:=R) j
    omega
  unfold leadingArchiveCells reflected
  split
  · exact same_sub_degree (raw 2 j) (raw 1 j)
  · exact raw i j

theorem leading_calibration_diagonal_degree (u : R) (i j : Fin 3) :
    (leadingArchiveCells (X:R[X]) (C u) [] i j).natDegree≤6 ∧
    (leadingArchiveCells (X:R[X]) (C u) [some 0] i j).natDegree≤6 ∧
    (leadingArchiveCells (X:R[X]) (C u) [none] i j).natDegree≤7 := by
  refine ⟨leading_cells_diagonal_degree u [] 0 ?_ i j,
    leading_cells_diagonal_degree u [some 0] 0 ?_ i j,
    leading_cells_diagonal_degree u [none] 1 ?_ i j⟩
  all_goals simp [affine,wordDegree,letterDegree,markDegree]

/-- The uniform cell cap seven gives a simple common raw cofactor
diagonal cap 42. A later exact cofactor match can sharpen this cap. -/
theorem leading_raw_cofactors_diagonal_degree (u : R) (i : Fin 4) :
    (leadingArchivedRawClockCofactors (X:R[X]) (C u) i).natDegree≤42 := by
  let M:=leadingArchiveCells (X:R[X]) (C u) []
  let Cc:=leadingArchiveCells (X:R[X]) (C u) [some 0]
  let T:=leadingArchiveCells (X:R[X]) (C u) [none]
  let mt : NineCells R:=fun i j=>(M i j).coeff 7
  let ct : NineCells R:=fun i j=>(Cc i j).coeff 7
  let tt : NineCells R:=fun i j=>(T i j).coeff 7
  have hm : NineAtCap M 7 mt :=
    fun i j=>⟨(leading_calibration_diagonal_degree u i j).1.trans (by decide),rfl⟩
  have hc : NineAtCap Cc 7 ct :=
    fun i j=>⟨(leading_calibration_diagonal_degree u i j).2.1.trans (by decide),rfl⟩
  have ht : NineAtCap T 7 tt :=
    fun i j=>⟨(leading_calibration_diagonal_degree u i j).2.2,rfl⟩
  let rows : Fin 3→Bi R:=![strictForm tt,mixedForm mt tt,mixedForm ct tt]
  have read (j : Fin 3) : BiAtCap (leadingArchiveBilinearRows (X:R[X]) (C u) j) 14 (rows j) := by
    fin_cases j
    · exact strictForm_read ht
    · exact mixedForm_read hm ht
    · exact mixedForm_read hc ht
  exact (archive_deleted_columns_top _ rows 14 read i).1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
