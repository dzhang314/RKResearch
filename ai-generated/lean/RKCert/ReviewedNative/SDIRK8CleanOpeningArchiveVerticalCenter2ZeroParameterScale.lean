module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
import Mathlib.Tactic.FinCases

@[expose] public section

/-! All ordinary factored rows are original divided rows after
weighting just slot 5. This gives naturality immediately, and at
parameter zero reuses the exact existing [2,2,5] scaling ledger. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R S : Type*} [CommRing R] [CommRing S]

omit [CommRing R] in
def putFifth (p : Fin 6→Pair R) (q : Pair R) : Fin 6→Pair R :=
  fun j=>if j=5 then q else p j

def weightFifth (s : R) (p : Fin 6→Pair R) : Fin 6→Pair R :=
  putFifth p (archiveScalePair s (p 5))

def eraseFifth (p : Fin 6→Pair R) : Fin 6→Pair R := putFifth p ⟨0,0⟩

omit [CommRing R] in
private theorem fifth_clock (p : Fin 6→Pair R) (q : Pair R) (i : Fin 3) :
    ordinaryPair (putFifth p q) i=ordinaryPair p i := by fin_cases i <;> rfl

private theorem fifth_terminal (g : R) (p : Fin 6→Pair R) (q : Pair R) (T : ℕ→R) :
    readSuffix g (putFifth p q) T=readSuffix g p T := rfl

private theorem fifth_word (g : R) (p : Fin 6→Pair R) (q : Pair R) (T : ℕ→R) (i : Fin 3) :
    finishWord (putFifth p q) i (readSuffix g (putFifth p q) T)=
      finishWord p i (readSuffix g p T) := by
  rw [fifth_terminal]
  fin_cases i <;> rfl

private theorem weight_zero (p : Fin 6→Pair R) : weightFifth (0:R) p=eraseFifth p := by
  have eq : archiveScalePair (0:R) (p 5)=(⟨0,0⟩ : Pair R) := by
    simp only [archiveScalePair,zero_mul]
  rw [weightFifth,eraseFifth,eq]

private theorem weight_erase (s : R) (p : Fin 6→Pair R) :
    weightFifth s (eraseFifth p)=eraseFifth p := by
  have eq : archiveScalePair s (eraseFifth p 5)=(⟨0,0⟩ : Pair R) := by
    change archiveScalePair s ⟨0,0⟩=_
    simp only [archiveScalePair,mul_zero]
  rw [weightFifth,eq]
  funext j
  by_cases same : j=5
  · subst j
    rfl
  · simp only [eraseFifth,putFifth,ite_eq_right same]

private theorem erase_rescale (s : R) (p : Fin 6→Pair R) :
    eraseFifth (rescaleDeck s p)=rescaleDeck s (eraseFifth p) := by
  funext j
  by_cases same : j=5
  · subst j
    change (⟨0,0⟩ : Pair R)=archiveScalePair (s^markOrder (5:Fin 6)) ⟨0,0⟩
    simp only [archiveScalePair,mul_zero]
  · simp only [eraseFifth,putFifth,rescaleDeck,ite_eq_right same]

theorem weighted_fifth_ordinary_read (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (q : Pair R) (d : R) (i : Fin 3) :
    archiveDividedCenterRow c g v a ε (weightFifth η p) q d (omitThree i)=
      factoredOrdinaryRow c η g v a ε p d i := by
  have e : (putFifth p (archiveScalePair η (p 5)) 5).z=η*(p 5).z := rfl
  have n : archiveCenterNodal c g v (putFifth p (archiveScalePair η (p 5))) d (omitThree i)=
      factoredNodal c η g v p d i := by
    rw [ordinary_nodal_suffix]
    simp only [factoredNodal,e,fifth_clock,fifth_word]
  rw [ordinary_center_row]
  simp only [ordinaryA,ordinaryZ,weightFifth,fifth_clock,n,factoredOrdinaryRow]

private theorem weight_fifth_map (f : R→+*S) (η : R) (p : Fin 6→Pair R) :
    (fun i=>archiveMapPair f (weightFifth η p i))=
      weightFifth (f η) (fun i=>archiveMapPair f (p i)) := by
  funext i
  by_cases same : i=5
  · subst i
    change archiveMapPair f (archiveScalePair η (p 5))=
      archiveScalePair (f η) (archiveMapPair f (p 5))
    simp only [archiveMapPair,archiveScalePair,map_mul]
  · simp only [weightFifth,putFifth,ite_eq_right same]

theorem factored_ordinary_row_map (f : R→+*S) (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (d : R) (i j : Fin 3) :
    f (factoredOrdinaryRow c η g v a ε p d i j)=
      factoredOrdinaryRow c (f η) (f g) (f v) (fun k=>f (a k)) (f ε)
        (fun k=>archiveMapPair f (p k)) (f d) i j := by
  let q : Pair R:=⟨0,0⟩
  have h:=archive_divided_center_row_map f c g v a ε (weightFifth η p) q d (omitThree i) j
  rw [weight_fifth_map] at h
  simpa only [weighted_fifth_ordinary_read] using h

theorem factored_ordinary_det_map (f : R→+*S) (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (d : R) :
    f (incidenceDet (factoredOrdinaryRow c η g v a ε p d))=
      incidenceDet (factoredOrdinaryRow c (f η) (f g) (f v) (fun k=>f (a k)) (f ε)
        (fun k=>archiveMapPair f (p k)) (f d)) := by
  simp only [incidenceDet,map_add,map_sub,map_mul,factored_ordinary_row_map]

theorem factored_ordinary_erase_read (c : Fin 3) (s g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (d : R) :
    factoredOrdinaryRow c s g v a ε (eraseFifth p) d=factoredOrdinaryRow c 0 g v a ε p d := by
  let q : Pair R:=⟨0,0⟩
  funext i
  have h:=weighted_fifth_ordinary_read c s g v a ε (eraseFifth p) q d i
  have h0:=weighted_fifth_ordinary_read c (0:R) g v a ε p q d i
  rw [weight_erase] at h
  rw [weight_zero] at h0
  exact h.symm.trans h0

theorem factored_ordinary_det_zero_rescale (c : Fin 3) (s g v : R) (a : Fin 3→R)
    (ε : R) (p : Fin 6→Pair R) (d : R) :
    incidenceDet (factoredOrdinaryRow c 0 g v a ε (rescaleDeck s p) d)=
      s^9*incidenceDet (factoredOrdinaryRow c 0 g v a ε p d) := by
  let q : Pair R:=⟨0,0⟩
  have rd : (fun i=>archiveDividedCenterRow c g v a ε (rescaleDeck s (eraseFifth p)) q d (omitThree i))=
      factoredOrdinaryRow c 0 g v a ε (rescaleDeck s p) d := by
    rw [←erase_rescale]
    funext i
    have h:=weighted_fifth_ordinary_read c (0:R) g v a ε (rescaleDeck s p) q d i
    rwa [weight_zero] at h
  have e:=factor_ordinary_det c s g v a ε (eraseFifth p) q d
  rwa [rd,factored_ordinary_erase_read] at e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
