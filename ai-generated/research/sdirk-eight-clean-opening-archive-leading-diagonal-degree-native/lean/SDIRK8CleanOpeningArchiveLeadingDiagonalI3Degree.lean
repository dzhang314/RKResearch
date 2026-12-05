module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingDiagonalDeckDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Leading
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Degree bounds for the one-variable opposite-leading incidence.
The original leading rear scalar formulas are homogeneous in the
selected pair; no exact degree after cancellation is presumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

private theorem same_sub_degree {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem constant_times_degree {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤0) (hq : q.natDegree≤d) : (p*q).natDegree≤d := by
  simpa only [Nat.zero_add] using natDegree_mul_le_of_le hp hq

theorem leading_rear_diagonal_degree (q y : R[X]) (d : ℕ)
    (hq : q.natDegree≤d) (hy : y.natDegree≤d) :
    (leadingArchiveRearD q y).natDegree≤d ∧
    (leadingArchiveRearT q y).natDegree≤2*d ∧
    (leadingArchiveRearP q y).natDegree≤3*d := by
  have c2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  have c4 : (4:R[X]).natDegree≤0 := (natDegree_ofNat 4).le
  have c10 : (10:R[X]).natDegree≤0 := (natDegree_ofNat 10).le
  have c12 : (12:R[X]).natDegree≤0 := (natDegree_ofNat 12).le
  have c18 : (18:R[X]).natDegree≤0 := (natDegree_ofNat 18).le
  have c36 : (36:R[X]).natDegree≤0 := (natDegree_ofNat 36).le
  have q2:=natDegree_pow_le_of_le 2 hq
  have y2:=natDegree_pow_le_of_le 2 hy
  have q3:=natDegree_pow_le_of_le 3 hq
  have y3:=natDegree_pow_le_of_le 3 hy
  have tq : (4*q*y).natDegree≤2*d :=
    (natDegree_mul_le_of_le (constant_times_degree c4 hq) hy).trans (by omega)
  have p1 : (36*q^2*y).natDegree≤3*d :=
    (natDegree_mul_le_of_le (constant_times_degree c36 q2) hy).trans (by omega)
  have p2 : (18*q*y^2).natDegree≤3*d :=
    (natDegree_mul_le_of_le (constant_times_degree c18 hq) y2).trans (by omega)
  exact ⟨natDegree_add_le_of_degree_le (constant_times_degree (natDegree_neg_le_of_le c10) hq)
      (constant_times_degree c2 hy),
    natDegree_add_le_of_degree_le (same_sub_degree (constant_times_degree c2 q2) tq) y2,
    same_sub_degree (natDegree_add_le_of_degree_le
      (same_sub_degree (constant_times_degree c12 q3) p1) p2) (constant_times_degree c2 y3)⟩

theorem leading_bracket_diagonal_degree (q y e f : R[X]) (d b : ℕ)
    (hq : q.natDegree≤d) (hy : y.natDegree≤d) (he : e.natDegree≤b) (hf : f.natDegree≤b) :
    (leadingArchiveBE q y e f).natDegree≤b+d ∧
    (leadingArchiveZE q y e f).natDegree≤b+3*d := by
  obtain ⟨hD,hT,hP⟩:=leading_rear_diagonal_degree q y d hq hy
  have c6 : (6:R[X]).natDegree≤0 := (natDegree_ofNat 6).le
  exact ⟨same_sub_degree
      ((natDegree_mul_le_of_le (constant_times_degree c6 hq) hf).trans (by omega))
      ((natDegree_mul_le_of_le hD he).trans (by omega)),
    same_sub_degree
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le
        (constant_times_degree (natDegree_neg_le_of_le c6) hq) hT) hf).trans (by omega))
      ((natDegree_mul_le_of_le hP he).trans (by omega))⟩

theorem leading_ordinary_row_diagonal_degree (a : Fin 3→R) (ε : R)
    (deck : Fin 6→Pair R[X]) (i j : Fin 3) (c b : ℕ)
    (hp : markDegree (deck (archiveOpeningIndex i.castSucc))≤c)
    (he : (leadingArchiveE (X:R[X]) deck i.castSucc).natDegree≤b)
    (hf : (leadingArchiveO (X:R[X]) deck i.castSucc).natDegree≤b) :
    (leadingArchiveOrdinaryRow (X:R[X]) (fun k=>C (a k)) (C ε) deck i.castSucc j).natDegree
      ≤b+4*(c+1) := by
  let p:=deck (archiveOpeningIndex i.castSucc)
  let q:=(X:R[X])*p.z
  let y:=p.z-p.x
  let e:=leadingArchiveE (X:R[X]) deck i.castSucc
  let f:=leadingArchiveO (X:R[X]) deck i.castSucc
  have pn : p.x.natDegree≤c := (le_max_left _ _).trans hp
  have pz : p.z.natDegree≤c := (le_max_right _ _).trans hp
  have hq : q.natDegree≤c+1 :=
    (natDegree_mul_le_of_le natDegree_X_le pz).trans (by omega)
  have hy : y.natDegree≤c+1 := (same_sub_degree pz pn).trans (by omega)
  have hn : p.x.natDegree≤c+1 := pn.trans (by omega)
  obtain ⟨hB,hZ⟩:=leading_bracket_diagonal_degree q y e f (c+1) b hq hy he hf
  have hP:=(archive_forward_P_top a p.x q (p.x.coeff (c+1)) (q.coeff (c+1))
    (c+1) ⟨hn,rfl⟩ ⟨hq,rfl⟩).1
  have hε : (C ε).natDegree≤0 := (natDegree_C ε).le
  fin_cases j
  · exact (natDegree_mul_le_of_le hP hB).trans (by omega)
  · exact (natDegree_mul_le_of_le (constant_times_degree hε hq) hZ).trans (by omega)
  · exact (natDegree_mul_le_of_le (constant_times_degree hε hy) hZ).trans (by omega)

/-- Supply the already-read raw cofactor deck rather than
recomputing it. This form is useful for scalar interpolation
with separately certified small cofactor polynomials. -/
def leadingArchiveI3FromQ (g u : R) (q : Fin 4→R) : R :=
  incidenceDet (fun i=>leadingArchiveOrdinaryRow g (archiveCleanForwardNumerator u) (2+4*u)
    (leadingArchiveCofactorDeck g u q) i.castSucc)

def leadingRowDiagonalCap (d : ℕ) : Fin 3→ℕ := ![4*d+39,4*d+39,8*d+35]

private theorem leading_row_cap_eq (d : ℕ) (i : Fin 3) :
    (4*d+31)+4*(leadingDeckDiagonalCap d (archiveOpeningIndex i.castSucc)+1)=
      leadingRowDiagonalCap d i := by
  fin_cases i
  · change (4*d+31)+4*(1+1)=4*d+39
    omega
  · change (4*d+31)+4*(1+1)=4*d+39
    omega
  · change (4*d+31)+4*(d+1)=8*d+35
    omega

/-- The diagonal cap is well below 1031 even with the coarse
raw cofactor cap 42. No modular sample is part of this lemma. -/
theorem leading_I3_diagonal_degree_of_q (u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ k,(q k).natDegree≤d) :
    (leadingArchiveI3FromQ (X:R[X]) (C u) q).natDegree≤16*d+113 := by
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
  let deck:=leadingArchiveCofactorDeck (X:R[X]) (C u) q
  let M (i j : Fin 3):=leadingArchiveOrdinaryRow (X:R[X]) (fun k=>C (a k))
    (C (2+4*u)) deck i.castSucc j
  have hdeck (i : Fin 6) : markDegree (deck i)≤leadingDeckDiagonalCap d i:=
    leading_deck_diagonal_degree u q d hq i
  have hM (i j : Fin 3) : (M i j).natDegree≤leadingRowDiagonalCap d i := by
    obtain ⟨he,hf⟩:=leading_nodal_diagonal_degree deck d hdeck i
    have h:=leading_ordinary_row_diagonal_degree a (2+4*u) deck i j
      (leadingDeckDiagonalCap d (archiveOpeningIndex i.castSucc)) (4*d+31)
      (hdeck (archiveOpeningIndex i.castSucc)) he hf
    rw [leading_row_cap_eq d i] at h
    exact h
  let N (i j : Fin 3):=(M i j).coeff (leadingRowDiagonalCap d i)
  have h:=incidence_det_read (N:=N) (leadingRowDiagonalCap d)
    (fun i j=>⟨hM i j,rfl⟩)
  have budget : leadingRowDiagonalCap d 0+(leadingRowDiagonalCap d 1+leadingRowDiagonalCap d 2)=
      16*d+113 := by
    change (4*d+39)+((4*d+39)+(8*d+35))=16*d+113
    omega
  unfold leadingArchiveI3FromQ
  rw [A,eps]
  exact h.1.trans budget.le

theorem leading_raw_I3_diagonal_degree (u : R) :
    (leadingArchiveRawI3 (X:R[X]) (C u)).natDegree≤785 :=
  leading_I3_diagonal_degree_of_q u _ 42 (leading_raw_cofactors_diagonal_degree u)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
