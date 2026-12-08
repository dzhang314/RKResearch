module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectiveFactorCover
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! Exact unit witnesses in the finite coefficient quotient are
transported to every actual residue field via its root map. No
irreducibility assertion about that quotient is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil Moment

variable {D F : Type*} [CommRing D] [Field F]

def pairUnit (p : Pair D) : Prop := IsUnit p.x ∨ IsUnit p.z

theorem pair_unit_map_active (f : D→+*F) (p : Pair D) (h : pairUnit p) :
    pairActive (archiveMapPair f p) := by
  rcases h with x|z
  · exact Or.inl (x.map f).ne_zero
  · exact Or.inr (z.map f).ne_zero

theorem cofactor_front_pair_map (f : D→+*F) (r : Fin 4→D) (side : Bool) :
    archiveMapPair f (cofactorFrontPair r side)=cofactorFrontPair (fun i=>f (r i)) side := by
  cases side <;> rfl

theorem cofactor_rear_pair_map (f : D→+*F) (r : Fin 4→D) (side : Bool) :
    archiveMapPair f (cofactorRearPair r side)=cofactorRearPair (fun i=>f (r i)) side := by
  cases side <;> rfl

theorem row_cross_map (f : D→+*F) (t m : Two D) (i j : Bool) :
    f (rowCrossAt t m i j)=rowCrossAt (twoMap f t) (twoMap f m) i j := by
  simp only [rowCrossAt,twoMap,map_mul,map_sub]

theorem table_live_of_row_cross_ne (t m : Two F) (i j : Bool)
    (live : rowCrossAt t m i j≠0) : ∃ a b,t a b≠0 := by
  by_cases e : t false i=0
  · by_cases h : t true i=0
    · exact False.elim (live (by simp [rowCrossAt,e,h]))
    · exact ⟨true,i,h⟩
  · exact ⟨false,i,e⟩

theorem projective_literal_strict_live (f : D→+*F) (g u v : D) (p q : Pair D)
    (i j : Bool)
    (unit : IsUnit (rowCrossAt (projectiveArchiveTable g u v p q [none])
      (projectiveArchiveTable g u v p q [some 0]) i j) ∨
      IsUnit (rowCrossAt (projectiveArchiveTable g u v p q [none])
        (projectiveArchiveTable g u v p q []) i j)) :
    ∃ a b,projectiveArchiveTable (f g) (f u) (f v)
      (archiveMapPair f p) (archiveMapPair f q) [none] a b≠0 := by
  have live (w : List (Option D))
      (h : IsUnit (rowCrossAt (projectiveArchiveTable g u v p q [none])
        (projectiveArchiveTable g u v p q w) i j)) :
      ∃ a b,projectiveArchiveTable (f g) (f u) (f v)
        (archiveMapPair f p) (archiveMapPair f q) [none] a b≠0 := by
    have e:=(h.map f).ne_zero
    rw [row_cross_map,projective_table_map,projective_table_map] at e
    simpa only [List.map_cons,List.map_nil,Option.map_none] using
      table_live_of_row_cross_ne _ _ i j e
  rcases unit with h|h
  · exact live [some 0] h
  · exact live [] h

theorem projective_direction_unit_cut_map (f : D→+*F) (g u v : D) (p q : Pair D)
    (t : Two D) (i j h k : Bool)
    (unit : IsUnit (homDeckMinor g u v (projectiveDeck g u p q
      (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
      t i j h k))) :
    homDeckMinor (f g) (f u) (f v)
      (projectiveDeck (f g) (f u) (archiveMapPair f p) (archiveMapPair f q)
        (projectiveArchiveTable (f g) (f u) (f v) (archiveMapPair f p) (archiveMapPair f q) [])
        (projectiveArchiveTable (f g) (f u) (f v) (archiveMapPair f p) (archiveMapPair f q) [some 0])
        (twoMap f t) i j h k)≠0 := by
  have z:=(unit.map f).ne_zero
  rw [projective_deck_minor_map,projective_table_map,projective_table_map] at z
  simpa only [List.map_nil,List.map_cons,Option.map_some,map_zero] using z

theorem projective_literal_unit_cut_map (f : D→+*F) (g u v : D) (p q : Pair D)
    (i j h k : Bool)
    (unit : IsUnit (homDeckMinor g u v (projectiveDeck g u p q
      (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
      (projectiveArchiveTable g u v p q [none]) i j h k))) :
    let p0:=archiveMapPair f p
    let q0:=archiveMapPair f q
    homDeckMinor (f g) (f u) (f v) (projectiveDeck (f g) (f u) p0 q0
      (projectiveArchiveTable (f g) (f u) (f v) p0 q0 [])
      (projectiveArchiveTable (f g) (f u) (f v) p0 q0 [some 0])
      (projectiveArchiveTable (f g) (f u) (f v) p0 q0 [none]) i j h k)≠0 := by
  have z:=projective_direction_unit_cut_map f g u v p q
    (projectiveArchiveTable g u v p q [none]) i j h k unit
  rw [projective_table_map] at z
  simpa only [List.map_cons,List.map_nil,Option.map_none] using z

theorem projective_outer_map (f : D→+*F) (x y : Pair D) :
    twoMap f (projectiveOuter x y)=projectiveOuter (archiveMapPair f x) (archiveMapPair f y) := by
  funext i j
  cases i <;> cases j <;> simp only [twoMap,projectiveOuter,pairCoordinate,archiveMapPair,map_mul]

/-- A finite regular fibre needs only the two selected active
cofactor pairs, one available strict cross and its ordinary unit
determinant. The actual field map may specialize a reducible quotient. -/
theorem regular_witness_of_model_units (f : D→+*F) (g u v : D) (r : Fin 4→D)
    (W : FibreWitness (f g) (f u) (f v) (fun i=>f (r i))) (aSide dSide : Bool)
    (af : pairUnit (cofactorFrontPair r aSide))
    (df : pairUnit (cofactorRearPair r dSide)) (i j h k : Bool)
    (live : let p:=cofactorFrontPair r aSide
      let q:=cofactorRearPair r dSide
      IsUnit (rowCrossAt (projectiveArchiveTable g u v p q [none])
        (projectiveArchiveTable g u v p q [some 0]) i j) ∨
      IsUnit (rowCrossAt (projectiveArchiveTable g u v p q [none])
        (projectiveArchiveTable g u v p q []) i j))
    (cut : let p:=cofactorFrontPair r aSide
      let q:=cofactorRearPair r dSide
      IsUnit (homDeckMinor g u v (projectiveDeck g u p q
        (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
        (projectiveArchiveTable g u v p q [none]) i j h k))) : False := by
  let p:=cofactorFrontPair r aSide
  let q:=cofactorRearPair r dSide
  have pmap : archiveMapPair f p=cofactorFrontPair (fun i=>f (r i)) aSide:=
    cofactor_front_pair_map f r aSide
  have qmap : archiveMapPair f q=cofactorRearPair (fun i=>f (r i)) dSide:=
    cofactor_rear_pair_map f r dSide
  have ap:=pair_unit_map_active f p af
  have aq:=pair_unit_map_active f q df
  have strict:=projective_literal_strict_live f g u v p q i j live
  have bad:=projective_literal_unit_cut_map f g u v p q i j h k cut
  dsimp only at bad
  rw [pmap] at ap strict bad
  rw [qmap] at aq strict bad
  exact regular_witness_false (f g) (f u) (f v) _ W aSide dSide ap aq strict i j h k bad

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
