module

public import RKCert.ReviewedNative.IntegralWordPolynomialDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCells
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Fix the diagonal and first opening as base coefficients.
The signed tail increases the opposite degree by at most
three, and the reflected calibration words are constant
apart from that tail. No cofactor is canceled here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord Polynomial SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

private theorem degree_sub_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem degree_constant_times {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤0) (hq : q.natDegree≤d) : (p*q).natDegree≤d := by
  simpa only [zero_add] using natDegree_mul_le_of_le hp hq

theorem signed_archive_X_degree_le (g : R) (w : List (Option (Pair R[X]))) (j : ℕ) :
    (signedArchiveFlow (C g) X w j).natDegree≤wordDegree 0 w+3 := by
  have g0 : (C g).natDegree≤0 := (natDegree_C g).le
  have x1 : (X:R[X]).natDegree≤1 := natDegree_X_le
  have c1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have c2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  have c3 : (3:R[X]).natDegree≤0 := (natDegree_ofNat 3).le
  have c4 : (4:R[X]).natDegree≤0 := (natDegree_ofNat 4).le
  have leftCoef : ((-2*(3*X-2):R[X])).natDegree≤1 :=
    degree_constant_times (natDegree_neg_le_of_le c2)
      (degree_sub_bound (degree_constant_times c3 x1) (c2.trans (by decide)))
  have betaCap : ((1+2*X-X^2):R[X]).natDegree≤2 := by
    have b1 : ((1+2*X):R[X]).natDegree≤1 :=
      natDegree_add_le_of_degree_le (c1.trans (by decide)) (degree_constant_times c2 x1)
    have b2 : ((X:R[X])^2).natDegree≤2 := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le 2 x1
    exact degree_sub_bound (b1.trans (by decide)) b2
  have rearCap : ((2-X):R[X]).natDegree≤1 :=
    degree_sub_bound (c2.trans (by decide)) x1
  have rightCoef : ((2*(4*X-(1+2*X-X^2)*(2-X)):R[X])).natDegree≤3 :=
    degree_constant_times c2
      (degree_sub_bound ((degree_constant_times c4 x1).trans (by decide))
        (natDegree_mul_le_of_le betaCap rearCap))
  let m : Pair R[X] := ⟨1-C g-C g*X,1⟩
  have hm : markDegree m≤1 := by
    change max (1-C g-C g*X).natDegree (1:R[X]).natDegree≤1
    exact max_le (degree_sub_bound ((degree_sub_bound c1 g0).trans (by decide))
      (degree_constant_times g0 x1)) (c1.trans (by decide))
  have mk : (flow (C g) (w++[some m,none]) j).natDegree≤wordDegree 0 w+1 := by
    have h := flow_natDegree_le (C g) 0 g0 (w++[some m,none]) j
    rw [wordDegree_append] at h
    have tail : wordDegree 0 ([some m,none] : List (Option (Pair R[X])))≤1 := by
      simpa only [wordDegree,letterDegree,Nat.add_zero] using hm
    exact h.trans (Nat.add_le_add_left tail _)
  have hp : (flow (C g) (w++[none,none]) j).natDegree≤wordDegree 0 w := by
    have h := flow_natDegree_le (C g) 0 g0 (w++[none,none]) j
    rw [wordDegree_append] at h
    simpa only [wordDegree,letterDegree,Nat.add_zero] using h
  change ((-2*(3*X-2))*flow (C g) (w++[some m,none]) j -
    (2*(4*X-(1+2*X-X^2)*(2-X)))*flow (C g) (w++[none,none]) j).natDegree≤_
  exact degree_sub_bound
    ((natDegree_mul_le_of_le leftCoef mk).trans (by omega))
    ((natDegree_mul_le_of_le rightCoef hp).trans (by omega))

theorem balanced_archive_X_degree_le (g u : R) (w : List (Option (Pair R[X]))) :
    (balancedArchiveFlow (C g) (C u) X w).natDegree≤wordDegree 0 w+3 := by
  rw [balanced_archive_divided_head]
  have g0 : (C g).natDegree≤0 := (natDegree_C g).le
  have u0 : (C u).natDegree≤0 := (natDegree_C u).le
  have c1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have c2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  have u1 := degree_sub_bound u0 c1
  have u2 := degree_sub_bound u0 c2
  have u21 := degree_sub_bound (degree_constant_times c2 u0) c1
  have sq {p : R[X]} (hp : p.natDegree≤0) : (p^2).natDegree≤0 := by
    simpa only [Nat.mul_zero] using natDegree_pow_le_of_le 2 hp
  have a := degree_constant_times (degree_constant_times (degree_constant_times c2 (sq g0)) (sq u0)) u1
  have b := degree_constant_times
    (degree_constant_times (degree_constant_times (degree_constant_times c2 g0) u0) u21) u2
  have c := degree_constant_times (degree_constant_times c2 (sq u1)) u2
  exact natDegree_add_le_of_degree_le
    (degree_sub_bound (degree_constant_times a (signed_archive_X_degree_le g w 0))
      (degree_constant_times b (signed_archive_X_degree_le g w 1)))
    (degree_constant_times c (signed_archive_X_degree_le g w 2))

private theorem archive_slot_X_degree_zero (i : Fin 3) :
    wordDegree 0 ((archiveClockSlot (R:=R[X]) i).map affine)=0 := by
  fin_cases i <;> simp [archiveClockSlot,affine,wordDegree,letterDegree,markDegree]

theorem archive_cells_X_degree_le (g u : R) (w : List (Option R[X])) (d : ℕ)
    (h : wordDegree 0 (w.map affine)≤d) (i j : Fin 3) :
    (archiveCells (C g) (C u) X w i j).natDegree≤d+3 := by
  have raw (i j : Fin 3) : (archiveRawCells (C g) (C u) X w i j).natDegree≤d+3 := by
    unfold archiveRawCells
    refine (balanced_archive_X_degree_le g u _).trans ?_
    simp only [List.map_append,wordDegree_append,archive_slot_X_degree_zero,Nat.zero_add,Nat.add_zero]
    omega
  unfold archiveCells RegularClock.reflected
  split
  · exact degree_sub_bound (raw 2 j) (raw 1 j)
  · exact raw i j

theorem archive_calibration_X_degree_le (g u : R) (i j : Fin 3) :
    (archiveCells (C g) (C u) X [] i j).natDegree≤3 ∧
    (archiveCells (C g) (C u) X [some 0] i j).natDegree≤3 ∧
    (archiveCells (C g) (C u) X [none] i j).natDegree≤3 := by
  refine ⟨archive_cells_X_degree_le g u [] 0 ?_ i j,
    archive_cells_X_degree_le g u [some 0] 0 ?_ i j,
    archive_cells_X_degree_le g u [none] 0 ?_ i j⟩
  all_goals simp [wordDegree,letterDegree,markDegree,affine]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
