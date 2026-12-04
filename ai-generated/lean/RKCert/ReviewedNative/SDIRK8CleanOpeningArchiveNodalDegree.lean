module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDeckDegree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Both nodal reads use each of the six clock pair budgets
once: the omitted clock is restored by the multiplier.
Only the first three ordinary rows are used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord Polynomial SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

private theorem front_word_degree_le (deck : Fin 6→Pair R[X]) (d : ℕ)
    (h : ∀ i,markDegree (deck i)≤archiveDeckDegreeBound d i) (i : Fin 3) :
    markDegree (deck (archiveOpeningIndex i.castSucc)) +
      wordDegree 0 (archivePairWord deck i.castSucc)≤3*d+12 := by
  have h0 : markDegree (deck 0)≤0 := h 0
  have h1 : markDegree (deck 1)≤0 := h 1
  have h2 : markDegree (deck 2)≤d := h 2
  have h3 : markDegree (deck 3)≤d+6 := h 3
  have h4 : markDegree (deck 4)≤d+6 := h 4
  fin_cases i
  · change markDegree (deck 0)+wordDegree 0
      [some (deck 1),some (deck 2),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega
  · change markDegree (deck 1)+wordDegree 0
      [some (deck 0),some (deck 2),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega
  · change markDegree (deck 2)+wordDegree 0
      [some (deck 0),some (deck 1),some (deck 3),some (deck 4)]≤_
    simp only [wordDegree,letterDegree,Nat.add_zero]
    omega

theorem archive_nodal_X_degree_le (g u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ r,(q r).natDegree≤d) (i : Fin 3) :
    let deck:=archiveCofactorDeck (C g) (C u) X q
    (archiveParameterE (C g) X deck i.castSucc).natDegree≤4*d+15 ∧
      (archiveParameterO (C g) X deck i.castSucc).natDegree≤4*d+15 := by
  let deck:=archiveCofactorDeck (C g) (C u) X q
  let p:=deck (archiveOpeningIndex i.castSucc)
  let r:=deck 5
  let w:=archivePairWord deck i.castSucc
  have h : markDegree p+wordDegree 0 w≤3*d+12 :=
    front_word_degree_le deck d (archive_deck_X_degree_le g u q d hq) i
  have last : markDegree r≤d := archive_deck_X_degree_le g u q d hq 5
  have hx : p.x.natDegree≤markDegree p := le_max_left _ _
  have hz : p.z.natDegree≤markDegree p := le_max_right _ _
  have rx : r.x.natDegree≤markDegree r := le_max_left _ _
  have rz : r.z.natDegree≤markDegree r := le_max_right _ _
  constructor
  · change (C g*p.z*signedArchiveFlow (C g) X (some r::w) 0).natDegree≤4*d+15
    have e := signed_archive_X_degree_le g (some r::w) 0
    change (signedArchiveFlow (C g) X (some r::w) 0).natDegree≤
      markDegree r+wordDegree 0 w+3 at e
    have z := natDegree_mul_le_of_le (natDegree_C g).le hz
    exact (natDegree_mul_le_of_le z e).trans (by omega)
  · change ((p.x*r.z-p.z*r.x)*signedArchiveFlow (C g) X (w++[none]) 0).natDegree≤4*d+15
    have b : (p.x*r.z-p.z*r.x).natDegree≤markDegree p+markDegree r := by
      simpa only [max_self] using natDegree_sub_le_of_le
        (natDegree_mul_le_of_le hx rz) (natDegree_mul_le_of_le hz rx)
    have o := signed_archive_X_degree_le g (w++[none]) 0
    rw [wordDegree_append] at o
    simp only [wordDegree,letterDegree,Nat.add_zero] at o
    exact (natDegree_mul_le_of_le b o).trans (by omega)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
