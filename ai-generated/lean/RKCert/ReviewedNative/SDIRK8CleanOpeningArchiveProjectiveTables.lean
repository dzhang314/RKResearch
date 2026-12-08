module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorMiddleScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
public import RKCert.ReviewedNative.GradedTwoClockProjectiveTransport
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHomogeneousDeck
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal six-clock deck with two independent projective fourth
pairs and arbitrary ordered middle cross choices. The same factorial
word table and homogeneous ordinary determinant are used in every
residue chart, including infinity and a limiting strict direction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective

open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ReducedDeck
open Moment

variable {R S : Type*} [CommRing R] [CommRing S]

def projectiveArchiveTable (g u v : R) (p q : Pair R) (w : List (Option R)) : Two R :=
  archivePairedShift (archiveCells g u v w) p q

private theorem projective_slot_entry (g u v : R) (w : List (Option R))
    (budget : w.length≤1) (i j : Fin 3) :
    archiveCells g u v w i j=entry (wordBasis g w) (frontForm g u j) (frontForm g v i) := by
  have h : slotRead g u w j=fun k=>dotFour (frontForm g u j) (fun l=>wordBasis g w l k) :=
    funext (front_slot_read g u w j)
  obtain ⟨h0,h1,h2⟩:=rear_slot_read g u v w budget j
  rw [h] at h0 h1 h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- This is the direct division-free table of the arithmetic replay. -/
theorem projective_table_word_read (g u v : R) (p q : Pair R) (w : List (Option R))
    (budget : w.length≤1) :
    projectiveArchiveTable g u v p q w=
      pairTable (wordBasis g w) (homogeneousForms g u p.x p.z)
        (homogeneousForms g v q.x q.z) := by
  funext i j
  cases i <;> cases j <;>
    simp only [projectiveArchiveTable,archivePairedShift,projective_slot_entry g u v w budget,
      pairTable,homogeneousForms,frontForm,entry,dotFour] <;> ring

theorem projective_table_map (f : R →+* S) (g u v : R) (p q : Pair R)
    (w : List (Option R)) :
    twoMap f (projectiveArchiveTable g u v p q w)=
      projectiveArchiveTable (f g) (f u) (f v) (archiveMapPair f p) (archiveMapPair f q)
        (w.map (Option.map f)) := by
  funext i j
  cases i <;> cases j <;>
    simp [twoMap,projectiveArchiveTable,archivePairedShift,archiveMapPair,archive_cells_map]

def sideWeight (s : R) (i : Bool) : R := if i then s else 1

theorem projective_table_scale (g u v a d : R) (p q : Pair R) (w : List (Option R)) :
    projectiveArchiveTable g u v (scaleProjectivePair a p) (scaleProjectivePair d q) w =
      orderedScaleTable 1 (sideWeight d) (sideWeight a) (projectiveArchiveTable g u v p q w) := by
  funext i j
  cases i <;> cases j <;>
    simp [projectiveArchiveTable,archivePairedShift,scaleProjectivePair,orderedScaleTable,sideWeight] <;> ring

/-- The affine corners are an exact homogeneous bilinear form at
every pair, not merely at points having nonzero second coordinate. -/
theorem projective_strict_form (g u v : R) (p q : Pair R) :
    (strictForm (archiveCells g u v [none])).eval p q =
      detTwo (projectiveArchiveTable g u v p q [none]) := by
  simp only [strictForm,corners,Bi.eval,detTwo,shifted,projectiveArchiveTable,archivePairedShift]
  ring

theorem projective_mixed_form (g u v : R) (p q : Pair R) (w : List (Option R)) :
    (mixedForm (archiveCells g u v w) (archiveCells g u v [none])).eval p q =
      polar (projectiveArchiveTable g u v p q w) (projectiveArchiveTable g u v p q [none]) := by
  simp only [mixedForm,corners,Bi.eval,polar,shifted,projectiveArchiveTable,archivePairedShift]
  ring

def projectiveDeck (g u : R) (p q : Pair R) (m c t : Two R)
    (i j h k : Bool) : Fin 6→HomPair R :=
  ![(g*(1+u),1),(g*(1+2*u),1),(p.x,p.z),
    (rowCrossAt t c i j,rowCrossAt t m i j),
    (colCrossAt t c h k,colCrossAt t m h k),(q.z-q.x,q.z)]

theorem projective_deck_map (f : R →+* S) (g u : R) (p q : Pair R) (m c t : Two R)
    (i j h k : Bool) :
    (fun l=>homMapPair f (projectiveDeck g u p q m c t i j h k l)) =
      projectiveDeck (f g) (f u) (archiveMapPair f p) (archiveMapPair f q)
        (twoMap f m) (twoMap f c) (twoMap f t) i j h k := by
  funext l
  fin_cases l <;>
    simp [projectiveDeck,homMapPair,archiveMapPair,twoMap,rowCrossAt,colCrossAt,map_ofNat]

theorem projective_deck_minor_map (f : R →+* S) (g u v : R) (p q : Pair R)
    (m c t : Two R) (i j h k : Bool) :
    f (homDeckMinor g u v (projectiveDeck g u p q m c t i j h k)) =
      homDeckMinor (f g) (f u) (f v)
        (projectiveDeck (f g) (f u) (archiveMapPair f p) (archiveMapPair f q)
          (twoMap f m) (twoMap f c) (twoMap f t) i j h k) := by
  rw [homDeckMinor_map,projective_deck_map]

def projectiveDeckScale (a d κ : R) (i j h k : Bool) : Fin 6→R :=
  ![1,1,a,κ*d*sideWeight a i*sideWeight a j,
    κ*a*sideWeight d h*sideWeight d k,d]

/-- Ordinary mass and clock have only the fourth-pair row/column
rescalings; a normalized strict direction may have its own common
multiplier. Every middle pair receives exactly a common factor. -/
theorem projective_deck_scale (g u a d κ : R) (p q : Pair R) (m c t : Two R)
    (i j h k : Bool) :
    projectiveDeck g u (scaleProjectivePair a p) (scaleProjectivePair d q)
      (orderedScaleTable 1 (sideWeight d) (sideWeight a) m)
      (orderedScaleTable 1 (sideWeight d) (sideWeight a) c)
      (orderedScaleTable κ (sideWeight d) (sideWeight a) t) i j h k =
      fun l=>homScalePair (projectiveDeckScale a d κ i j h k l)
        (projectiveDeck g u p q m c t i j h k l) := by
  funext l
  fin_cases l <;> apply Prod.ext <;>
    simp [projectiveDeck,projectiveDeckScale,homScalePair,scaleProjectivePair,
      rowCrossAt_scale,colCrossAt_scale,sideWeight] <;> ring

private theorem projective_deck_scale_live [IsDomain R] (a d κ : R)
    (na : a≠0) (nd : d≠0) (nκ : κ≠0) (i j h k : Bool) :
    ∀ l,projectiveDeckScale a d κ i j h k l≠0 := by
  have live (z : R) (nz : z≠0) (b : Bool) : sideWeight z b≠0 := by
    cases b <;> simp [sideWeight,nz]
  intro l
  fin_cases l
  · exact one_ne_zero
  · exact one_ne_zero
  · exact na
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero nκ nd) (live a na i)) (live a na j)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero nκ na) (live d nd h)) (live d nd k)
  · exact nd

private theorem hom_row_scale_live [IsDomain R] (s : Fin 6→R)
    (live : ∀ i,s i≠0) (i : Fin 3) : homRowScale s i≠0 := by
  unfold homRowScale homOtherScale
  apply mul_ne_zero
  · apply List.prod_ne_zero
    intro e
    obtain ⟨l,_,hl⟩:=List.mem_map.mp e
    exact live l hl
  · exact pow_ne_zero 4 (live (ordinarySite i))

theorem scaled_projective_minor_ne [IsDomain R] (g u v a d κ : R)
    (p q : Pair R) (m c t : Two R) (i j h k : Bool)
    (na : a≠0) (nd : d≠0) (nκ : κ≠0)
    (nonzero : homDeckMinor g u v (projectiveDeck g u p q m c t i j h k)≠0) :
    homDeckMinor g u v
      (projectiveDeck g u (scaleProjectivePair a p) (scaleProjectivePair d q)
        (orderedScaleTable 1 (sideWeight d) (sideWeight a) m)
        (orderedScaleTable 1 (sideWeight d) (sideWeight a) c)
        (orderedScaleTable κ (sideWeight d) (sideWeight a) t) i j h k)≠0 := by
  rw [projective_deck_scale,homDeckMinor_pair_scale]
  let s:=projectiveDeckScale a d κ i j h k
  have live : ∀ l,s l≠0 := projective_deck_scale_live a d κ na nd nκ i j h k
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hom_row_scale_live s live 0) (hom_row_scale_live s live 1)) (hom_row_scale_live s live 2)) nonzero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
