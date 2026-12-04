module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveBrackets
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Over the opposite polynomial variable the rear bracket
coefficients consume at most five degrees. Their homogeneous
clock factors have degree one and three, respectively. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial

variable {R : Type*} [CommRing R]

private theorem nat0 (n : ℕ) : ((n:R[X])).natDegree≤0 := (natDegree_natCast n).le

private theorem plus_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p+q).natDegree≤d :=
  natDegree_add_le_of_degree_le hp hq

private theorem minus_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem constant_times {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤0) (hq : q.natDegree≤d) : (p*q).natDegree≤d := by
  simpa only [zero_add] using natDegree_mul_le_of_le hp hq

theorem archive_rear_scalar_X_degrees :
    (archiveBeta (X:R[X])).natDegree≤2 ∧ (archiveFeed (X:R[X])).natDegree≤3 ∧
      ∀ i,(archiveSignedCoefficients (X:R[X]) i).natDegree≤3 := by
  have x1 : (X:R[X]).natDegree≤1 := natDegree_X_le
  have one1 : (1:R[X]).natDegree≤1 := natDegree_one.le.trans (by decide)
  have two1 : (2:R[X]).natDegree≤1 := (nat0 2).trans (by decide)
  have b2 : (archiveBeta (X:R[X])).natDegree≤2 := by
    change ((1+2*X-X^2):R[X]).natDegree≤2
    have h := plus_bound one1 (constant_times (nat0 2) x1)
    have hx : ((X:R[X])^2).natDegree≤2 := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le 2 x1
    exact minus_bound (h.trans (by decide)) hx
  have k3 : (archiveFeed (X:R[X])).natDegree≤3 := by
    change ((4*X-archiveBeta X*(2-X)):R[X]).natDegree≤3
    exact minus_bound ((constant_times (nat0 4) x1).trans (by decide))
      (natDegree_mul_le_of_le b2 (minus_bound two1 x1))
  have a : ((3*X-2):R[X]).natDegree≤1 :=
    minus_bound (constant_times (nat0 3) x1) two1
  refine ⟨b2,k3,?_⟩
  intro i
  fin_cases i
  · change ((2*(3*X-2)*(1+X)-2*archiveFeed X):R[X]).natDegree≤3
    exact minus_bound ((natDegree_mul_le_of_le (constant_times (nat0 2) a)
      (plus_bound one1 x1)).trans (by decide)) (constant_times (nat0 2) k3)
  · change ((-2*(3*X-2)*(2+X)+4*archiveFeed X):R[X]).natDegree≤3
    exact plus_bound ((natDegree_mul_le_of_le
      (constant_times (natDegree_neg_le_of_le (nat0 2)) a)
      (plus_bound two1 x1)).trans (by decide)) (constant_times (nat0 4) k3)
  · change ((2*(3*X-2)-archiveFeed X):R[X]).natDegree≤3
    exact minus_bound ((constant_times (nat0 2) a).trans (by decide)) k3

theorem archive_rear_X_degree_le (q y : R[X]) (d : ℕ)
    (hq : q.natDegree≤d) (hy : y.natDegree≤d) :
    (archiveRearD X q y).natDegree≤5+d ∧
      (archiveRearT X q y).natDegree≤3+2*d ∧
      (archiveRearP X q y).natDegree≤5+3*d := by
  let B := archiveBeta (X:R[X])
  let k := archiveFeed (X:R[X])
  let t := archiveSignedCoefficients (X:R[X])
  obtain ⟨hb,hk,ht⟩ := archive_rear_scalar_X_degrees (R:=R)
  have m : (B-1).natDegree≤2 := minus_bound hb (natDegree_one.le.trans (by decide))
  have p : (B+1).natDegree≤2 := plus_bound hb (natDegree_one.le.trans (by decide))
  have neg6 : (-6:R[X]).natDegree≤0 := natDegree_neg_le_of_le (nat0 6)
  have Da : (-6*k-3*B*t 1-2*t 2*(B-1)).natDegree≤5 :=
    minus_bound (minus_bound ((constant_times neg6 hk).trans (by decide))
      (natDegree_mul_le_of_le (constant_times (nat0 3) hb) (ht 1)))
      ((natDegree_mul_le_of_le (constant_times (nat0 2) (ht 2)) m).trans (by decide))
  have Db : (6*k-2*t 2*(B+1)).natDegree≤5 :=
    minus_bound ((constant_times (nat0 6) hk).trans (by decide))
      ((natDegree_mul_le_of_le (constant_times (nat0 2) (ht 2)) p).trans (by decide))
  have q2 := natDegree_pow_le_of_le 2 hq
  have q3 := natDegree_pow_le_of_le 3 hq
  have y2 := natDegree_pow_le_of_le 2 hy
  have y3 := natDegree_pow_le_of_le 3 hy
  have Pa : (-6*B*t 0).natDegree≤5 :=
    natDegree_mul_le_of_le (constant_times neg6 hb) (ht 0)
  have Pb : (6*B*(t 0-t 1)).natDegree≤5 :=
    natDegree_mul_le_of_le (constant_times (nat0 6) hb) (minus_bound (ht 0) (ht 1))
  have Pc : (3*B*t 1-6*B*t 2).natDegree≤5 :=
    minus_bound (natDegree_mul_le_of_le (constant_times (nat0 3) hb) (ht 1))
      (natDegree_mul_le_of_le (constant_times (nat0 6) hb) (ht 2))
  have Pd : (2*B*t 2).natDegree≤5 :=
    natDegree_mul_le_of_le (constant_times (nat0 2) hb) (ht 2)
  refine ⟨?_,?_,?_⟩
  · change ((-6*k-3*B*t 1-2*t 2*(B-1))*q+(6*k-2*t 2*(B+1))*y).natDegree≤_
    exact plus_bound (natDegree_mul_le_of_le Da hq) (natDegree_mul_le_of_le Db hy)
  · change (t 0*q^2+t 1*q*y+t 2*y^2).natDegree≤_
    exact plus_bound (plus_bound (natDegree_mul_le_of_le (ht 0) q2)
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le (ht 1) hq) hy).trans (by omega)))
      (natDegree_mul_le_of_le (ht 2) y2)
  · change ((-6*B*t 0)*q^3+(6*B*(t 0-t 1))*q^2*y+
      (3*B*t 1-6*B*t 2)*q*y^2+2*B*t 2*y^3).natDegree≤_
    exact plus_bound (plus_bound (plus_bound (natDegree_mul_le_of_le Pa q3)
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le Pb q2) hy).trans (by omega)))
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le Pc hq) y2).trans (by omega)))
      (natDegree_mul_le_of_le Pd y3)

theorem archive_bracket_X_degree_le (q y e f : R[X]) (d b : ℕ)
    (hq : q.natDegree≤d) (hy : y.natDegree≤d) (he : e.natDegree≤b) (hf : f.natDegree≤b) :
    (archivedBE X q y e f).natDegree≤b+5+d ∧
      (archivedZE X q y e f).natDegree≤b+5+3*d := by
  obtain ⟨hB,hK,_⟩ := archive_rear_scalar_X_degrees (R:=R)
  obtain ⟨hD,hT,hP⟩ := archive_rear_X_degree_le q y d hq hy
  let B := archiveBeta (X:R[X])
  let k := archiveFeed (X:R[X])
  have S : (6*B*k*q).natDegree≤5+d :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (constant_times (nat0 6) hB) hK) hq
  have T : (6*B*q*archiveRearT X q y).natDegree≤5+3*d :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (constant_times (nat0 6) hB) hq) hT).trans (by omega)
  constructor
  · change (6*B*k*q*f-archiveRearD X q y*e).natDegree≤_
    exact minus_bound ((natDegree_mul_le_of_le S hf).trans (by omega))
      ((natDegree_mul_le_of_le hD he).trans (by omega))
  · change (6*B*q*archiveRearT X q y*f-archiveRearP X q y*e).natDegree≤_
    exact minus_bound ((natDegree_mul_le_of_le T hf).trans (by omega))
      ((natDegree_mul_le_of_le hP he).trans (by omega))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
