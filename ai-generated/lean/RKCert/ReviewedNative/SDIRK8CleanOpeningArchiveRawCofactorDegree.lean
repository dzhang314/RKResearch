module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHeadDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Degree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The calibration cells have opposite degree at most three.
Track degree through the bilinear rows and their signed deleted
columns first; only then use the exact six-degree common factor
in a domain with a nonzero diagonal and first-opening guard. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open ArchiveQ0

variable {R : Type*} [CommRing R]

private theorem add_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p+q).natDegree≤d :=
  natDegree_add_le_of_degree_le hp hq

private theorem sub_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem const_mul_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤0) (hq : q.natDegree≤d) : (p*q).natDegree≤d := by
  simpa only [zero_add] using natDegree_mul_le_of_le hp hq

private def BiCap (r : Bi R[X]) (d : ℕ) : Prop :=
  r.zz.natDegree≤d ∧ r.xz.natDegree≤d ∧ r.zx.natDegree≤d ∧ r.xx.natDegree≤d

private def ColCap (r : Segre.Col R[X]) (d : ℕ) : Prop :=
  r.a.natDegree≤d ∧ r.b.natDegree≤d ∧ r.c.natDegree≤d

private theorem shifted_cap (m : NineCells R[X]) (d : ℕ)
    (hm : ∀ i j,(m i j).natDegree≤d) (a b : R[X])
    (ha : a.natDegree≤0) (hb : b.natDegree≤0) (i j : Bool) :
    (shifted m a b i j).natDegree≤d := by
  cases i <;> cases j
  · exact hm 0 0
  · exact sub_bound (hm 0 1) (const_mul_bound ha (hm 0 2))
  · exact sub_bound (hm 1 0) (const_mul_bound hb (hm 2 0))
  · exact add_bound (sub_bound
      (sub_bound (hm 1 1) (const_mul_bound ha (hm 1 2)))
      (const_mul_bound hb (hm 2 1)))
      (const_mul_bound (natDegree_mul_le_of_le ha hb) (hm 2 2))

private theorem det_two_cap (m : Two R[X]) (d : ℕ)
    (hm : ∀ i j,(m i j).natDegree≤d) : (detTwo m).natDegree≤d+d :=
  sub_bound (natDegree_mul_le_of_le (hm false false) (hm true true))
    (natDegree_mul_le_of_le (hm false true) (hm true false))

private theorem polar_cap (m t : Two R[X]) (d : ℕ)
    (hm : ∀ i j,(m i j).natDegree≤d) (ht : ∀ i j,(t i j).natDegree≤d) :
    (polar m t).natDegree≤d+d :=
  sub_bound (sub_bound (add_bound
    (natDegree_mul_le_of_le (hm false false) (ht true true))
    (natDegree_mul_le_of_le (ht false false) (hm true true)))
    (natDegree_mul_le_of_le (hm false true) (ht true false)))
    (natDegree_mul_le_of_le (ht false true) (hm true false))

private theorem corners_cap (f : R[X]→R[X]→R[X]) (d : ℕ)
    (a : (f 0 0).natDegree≤d) (b : (f 1 0).natDegree≤d)
    (c : (f 0 1).natDegree≤d) (e : (f 1 1).natDegree≤d) :
    BiCap (RegularClock.corners f) d :=
  ⟨a,sub_bound b a,sub_bound c a,add_bound (sub_bound (sub_bound e b) c) a⟩

private theorem strict_form_cap (m : NineCells R[X]) (d : ℕ)
    (hm : ∀ i j,(m i j).natDegree≤d) : BiCap (strictForm m) (d+d) := by
  have z0 : (0:R[X]).natDegree≤0 := natDegree_zero.le
  have z1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have h (a b : R[X]) (ha : a.natDegree≤0) (hb : b.natDegree≤0) :
      (detTwo (shifted m a b)).natDegree≤d+d :=
    det_two_cap _ d (shifted_cap m d hm a b ha hb)
  exact corners_cap _ _ (h 0 0 z0 z0) (h 1 0 z1 z0) (h 0 1 z0 z1) (h 1 1 z1 z1)

private theorem mixed_form_cap (m t : NineCells R[X]) (d : ℕ)
    (hm : ∀ i j,(m i j).natDegree≤d) (ht : ∀ i j,(t i j).natDegree≤d) :
    BiCap (mixedForm m t) (d+d) := by
  have z0 : (0:R[X]).natDegree≤0 := natDegree_zero.le
  have z1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have h (a b : R[X]) (ha : a.natDegree≤0) (hb : b.natDegree≤0) :
      (polar (shifted m a b) (shifted t a b)).natDegree≤d+d :=
    polar_cap _ _ d (shifted_cap m d hm a b ha hb) (shifted_cap t d ht a b ha hb)
  exact corners_cap _ _ (h 0 0 z0 z0) (h 1 0 z1 z0) (h 0 1 z0 z1) (h 1 1 z1 z1)

private theorem det_col_cap (a b c : Segre.Col R[X]) (d : ℕ)
    (ha : ColCap a d) (hb : ColCap b d) (hc : ColCap c d) :
    (Segre.det a b c).natDegree≤d+(d+d) := by
  obtain ⟨aa,ab,ac⟩:=ha
  obtain ⟨ba,bb,bc⟩:=hb
  obtain ⟨ca,cb,cc⟩:=hc
  exact add_bound (sub_bound
    (natDegree_mul_le_of_le aa (sub_bound
      (natDegree_mul_le_of_le bb cc) (natDegree_mul_le_of_le bc cb)))
    (natDegree_mul_le_of_le ba (sub_bound
      (natDegree_mul_le_of_le ab cc) (natDegree_mul_le_of_le ac cb))))
    (natDegree_mul_le_of_le ca (sub_bound
      (natDegree_mul_le_of_le ab bc) (natDegree_mul_le_of_le ac bb)))

private theorem deleted_columns_cap (r : Fin 3→Bi R[X]) (d : ℕ)
    (hr : ∀j,BiCap (r j) d) (i : Fin 4) :
    (archiveDeletedColumns r i).natDegree≤d+(d+d) := by
  let col (f : Bi R[X]→R[X]) := Segre.get f (r 0) (r 1) (r 2)
  have a : ColCap (col Bi.zz) d := ⟨(hr 0).1,(hr 1).1,(hr 2).1⟩
  have b : ColCap (col Bi.xz) d := ⟨(hr 0).2.1,(hr 1).2.1,(hr 2).2.1⟩
  have c : ColCap (col Bi.zx) d := ⟨(hr 0).2.2.1,(hr 1).2.2.1,(hr 2).2.2.1⟩
  have e : ColCap (col Bi.xx) d := ⟨(hr 0).2.2.2,(hr 1).2.2.2,(hr 2).2.2.2⟩
  fin_cases i
  · exact det_col_cap _ _ _ d b c e
  · exact natDegree_neg_le_of_le (det_col_cap _ _ _ d a c e)
  · exact det_col_cap _ _ _ d a b e
  · exact natDegree_neg_le_of_le (det_col_cap _ _ _ d a b c)

/-- No cancellation or domain hypothesis is needed for the
degree of any actual signed raw cofactor. -/
theorem archive_raw_clock_cofactors_X_degree_le (g u : R) (i : Fin 4) :
    (archivedRawClockCofactors (C g) (C u) (X:R[X]) i).natDegree≤18 := by
  let m:=archiveCells (C g) (C u) (X:R[X]) []
  let c:=archiveCells (C g) (C u) (X:R[X]) [some 0]
  let t:=archiveCells (C g) (C u) (X:R[X]) [none]
  have hm (i j : Fin 3) : (m i j).natDegree≤3 := (archive_calibration_X_degree_le g u i j).1
  have hc (i j : Fin 3) : (c i j).natDegree≤3 := (archive_calibration_X_degree_le g u i j).2.1
  have ht (i j : Fin 3) : (t i j).natDegree≤3 := (archive_calibration_X_degree_le g u i j).2.2
  have rows (j : Fin 3) : BiCap (archiveBilinearRows (C g) (C u) (X:R[X]) j) 6 := by
    fin_cases j
    · exact strict_form_cap t 3 ht
    · exact mixed_form_cap m t 3 hm ht
    · exact mixed_form_cap c t 3 hc ht
  exact deleted_columns_cap _ 6 rows i

variable [IsDomain R]

/-- The common guard removes exactly six degrees in the
opposite opening, only when the two base factors are nonzero. -/
theorem archive_section_guard_X_degree (g u : R) (hg : g≠0) (hu : rearGuard u≠0) :
    (archiveSectionGuard (C g) (C u) (X:R[X])).natDegree=6 := by
  have h1 : ((X:R[X])-1)≠0 := by
    simpa only [C_1] using X_sub_C_ne_zero (1:R)
  have h2 : ((X:R[X])-2)≠0 := by
    simpa only [C_ofNat] using X_sub_C_ne_zero (2:R)
  have d1 : ((X:R[X])-1).natDegree=1 := by
    simpa only [C_1] using natDegree_X_sub_C (1:R)
  have d2 : ((X:R[X])-2).natDegree=1 := by
    simpa only [C_ofNat] using natDegree_X_sub_C (2:R)
  have x3 : ((X:R[X])^3)≠0 := pow_ne_zero 3 X_ne_zero
  have x12 : ((X:R[X])-1)^2≠0 := pow_ne_zero 2 h1
  have live : rearGuard (X:R[X])≠0 := mul_ne_zero (mul_ne_zero x3 x12) h2
  have deg : (rearGuard (X:R[X])).natDegree=6 := by
    unfold rearGuard
    rw [natDegree_mul (mul_ne_zero x3 x12) h2,natDegree_mul x3 x12,
      natDegree_pow (X:R[X]) 3,natDegree_pow ((X:R[X])-1) 2,natDegree_X,d1,d2]
  have rearC : rearGuard (C u)=C (rearGuard u) := by
    simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat]
  have g4 : ((C g:R[X])^4)≠0 := pow_ne_zero 4 (C_ne_zero.mpr hg)
  have uC : rearGuard (C u)≠0 := by rw [rearC]; exact C_ne_zero.mpr hu
  unfold archiveSectionGuard
  rw [natDegree_mul (mul_ne_zero g4 uC) live,natDegree_mul g4 uC,
    natDegree_pow (C g) 4,natDegree_C,rearC,natDegree_C,deg]

theorem archive_section_cofactors_X_degree_le (g u : R) (hg : g≠0) (hu : rearGuard u≠0)
    (i : Fin 4) : (archiveSectionCofactors (C g) (C u) (X:R[X]) i).natDegree≤12 := by
  let G:=archiveSectionGuard (C g) (C u) (X:R[X])
  let Q:=archiveSectionCofactors (C g) (C u) (X:R[X]) i
  have deg : G.natDegree=6 := archive_section_guard_X_degree g u hg hu
  have live : G≠0 := by
    intro h
    rw [h,natDegree_zero] at deg
    exact (show (0:ℕ)≠6 by decide) deg
  by_cases zero : Q=0
  · change Q.natDegree≤12
    rw [zero,natDegree_zero]
    decide
  · have h := archive_raw_clock_cofactors_X_degree_le g u i
    rw [archive_section_factor] at h
    change (G*Q).natDegree≤18 at h
    rw [natDegree_mul live zero,deg] at h
    change Q.natDegree≤12
    omega

theorem archive_opposite_I3_X_degree_le (g u : R) (hg : g≠0) (hu : rearGuard u≠0) :
    (archiveOppositeI3 g u).natDegree≤252 :=
  archive_primitive_I3_X_degree_le g u (archiveSectionCofactors (C g) (C u) X) 12
    (archive_section_cofactors_X_degree_le g u hg hu)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
