module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingDiagonalCalibrationDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNodalLeading
import Mathlib.Tactic.FinCases

@[expose] public section

/-! With a supplied raw-cofactor diagonal cap d, the six leading
clock-pair caps are 1,1,d,d+13,d+13,d. The ordinary leading
nodal E/O words use every pair cap once, plus three strict/
diagonal factors. No exact cofactor degree is inferred. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord GradedPathHeight.MiddlePencil

variable {R : Type*} [CommRing R]

private theorem same_sub_degree {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem leading_table_diagonal_degree (u : R) (q : Fin 4→R[X]) (d c : ℕ)
    (hq : ∀ k,(q k).natDegree≤d) (w : List (Option R[X]))
    (hw : ∀ i j,(leadingArchiveCells (X:R[X]) (C u) w i j).natDegree≤c) :
    let T:=leadingArchiveCofactorTable (X:R[X]) (C u) q w
    (T false false).natDegree≤c ∧ (T false true).natDegree≤d+c ∧
      (T true false).natDegree≤d+c :=
  ⟨hw 0 0,same_sub_degree (natDegree_mul_le_of_le (hq 0) (hw 0 1))
    (natDegree_mul_le_of_le (hq 1) (hw 0 2)),
    same_sub_degree (natDegree_mul_le_of_le (hq 0) (hw 1 0))
    (natDegree_mul_le_of_le (hq 2) (hw 2 0))⟩

theorem leading_middle_diagonal_degree (u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ k,(q k).natDegree≤d) (front : Bool) :
    markDegree (leadingArchiveCofactorMiddle (X:R[X]) (C u) q front)≤d+13 := by
  obtain ⟨m0,mx,my⟩:=leading_table_diagonal_degree u q d 6 hq []
    (fun i j=>(leading_calibration_diagonal_degree u i j).1)
  obtain ⟨c0,cx,cy⟩:=leading_table_diagonal_degree u q d 6 hq [some 0]
    (fun i j=>(leading_calibration_diagonal_degree u i j).2.1)
  obtain ⟨t0,tx,ty⟩:=leading_table_diagonal_degree u q d 7 hq [none]
    (fun i j=>(leading_calibration_diagonal_degree u i j).2.2)
  have cross {a b c e : R[X]} (ha : a.natDegree≤7) (hb : b.natDegree≤d+6)
      (hc : c.natDegree≤d+7) (he : e.natDegree≤6) : (a*b-c*e).natDegree≤d+13 :=
    same_sub_degree ((natDegree_mul_le_of_le ha hb).trans (by omega))
      ((natDegree_mul_le_of_le hc he).trans (by omega))
  cases front
  · exact max_le (cross t0 cx tx c0) (cross t0 mx tx m0)
  · exact max_le (cross t0 cy ty c0) (cross t0 my ty m0)

def leadingDeckDiagonalCap (d : ℕ) : Fin 6→ℕ := ![1,1,d,d+13,d+13,d]

theorem leading_deck_diagonal_degree (u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ k,(q k).natDegree≤d) (i : Fin 6) :
    markDegree (leadingArchiveCofactorDeck (X:R[X]) (C u) q i)≤leadingDeckDiagonalCap d i := by
  have hu : (C u).natDegree≤0 := (natDegree_C u).le
  have h1 : (1:R[X]).natDegree≤0 := natDegree_one.le
  have h2 : (2:R[X]).natDegree≤0 := (natDegree_ofNat 2).le
  have hx : (X:R[X]).natDegree≤1 := natDegree_X_le
  fin_cases i
  · change max (X*(1+C u)).natDegree (1:R[X]).natDegree≤1
    exact max_le (natDegree_mul_le_of_le hx (natDegree_add_le_of_degree_le h1 hu))
      (h1.trans (by decide))
  · change max (X*(1+2*C u)).natDegree (1:R[X]).natDegree≤1
    exact max_le (natDegree_mul_le_of_le hx (natDegree_add_le_of_degree_le h1
      (natDegree_mul_le_of_le h2 hu))) (h1.trans (by decide))
  · exact max_le (hq 1) (hq 0)
  · exact leading_middle_diagonal_degree u q d hq true
  · exact leading_middle_diagonal_degree u q d hq false
  · exact max_le (same_sub_degree (hq 0) (hq 2)) (hq 0)

private theorem leading_front_word_diagonal_degree (deck : Fin 6→Pair R[X]) (d : ℕ)
    (h : ∀ i,markDegree (deck i)≤leadingDeckDiagonalCap d i) (i : Fin 3) :
    markDegree (deck (archiveOpeningIndex i.castSucc))+
      wordDegree 1 (archivePairWord deck i.castSucc)≤3*d+28 := by
  have h0 : markDegree (deck 0)≤1 := h 0
  have h1 : markDegree (deck 1)≤1 := h 1
  have h2 : markDegree (deck 2)≤d := h 2
  have h3 : markDegree (deck 3)≤d+13 := h 3
  have h4 : markDegree (deck 4)≤d+13 := h 4
  fin_cases i
  · change markDegree (deck 0)+wordDegree 1
      [some (deck 1),some (deck 2),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega
  · change markDegree (deck 1)+wordDegree 1
      [some (deck 0),some (deck 2),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega
  · change markDegree (deck 2)+wordDegree 1
      [some (deck 0),some (deck 1),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega

theorem leading_nodal_diagonal_degree (deck : Fin 6→Pair R[X]) (d : ℕ)
    (h : ∀ j,markDegree (deck j)≤leadingDeckDiagonalCap d j) (i : Fin 3) :
    (leadingArchiveE (X:R[X]) deck i.castSucc).natDegree≤4*d+31 ∧
    (leadingArchiveO (X:R[X]) deck i.castSucc).natDegree≤4*d+31 := by
  let p:=deck (archiveOpeningIndex i.castSucc)
  let r:=deck 5
  let w:=archivePairWord deck i.castSucc
  have front : markDegree p+wordDegree 1 w≤3*d+28 :=
    leading_front_word_diagonal_degree deck d h i
  have last : markDegree r≤d := h 5
  have px : p.x.natDegree≤markDegree p := le_max_left _ _
  have pz : p.z.natDegree≤markDegree p := le_max_right _ _
  have rx : r.x.natDegree≤markDegree r := le_max_left _ _
  have rz : r.z.natDegree≤markDegree r := le_max_right _ _
  constructor
  · change (X*p.z*leadingSignedFlow (X:R[X]) (some r::w) 0).natDegree≤_
    have e:=leading_signed_diagonal_degree (some r::w) 0
    change (leadingSignedFlow (X:R[X]) (some r::w) 0).natDegree≤
      markDegree r+wordDegree 1 w+2 at e
    exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le natDegree_X_le pz) e).trans (by omega)
  · change ((p.x*r.z-p.z*r.x)*leadingSignedFlow (X:R[X]) (w++[none]) 0).natDegree≤_
    have c :=same_sub_degree (natDegree_mul_le_of_le px rz) (natDegree_mul_le_of_le pz rx)
    have o:=leading_signed_diagonal_degree (w++[none]) 0
    rw [wordDegree_append] at o
    change (leadingSignedFlow (X:R[X]) (w++[none]) 0).natDegree≤wordDegree 1 w+1+2 at o
    exact (natDegree_mul_le_of_le c o).trans (by omega)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
