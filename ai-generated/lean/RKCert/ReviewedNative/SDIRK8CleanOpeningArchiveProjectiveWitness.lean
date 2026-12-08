module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectiveTables
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil Moment

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The cofactor tensor is ordered as (1,a,d,a*d). These are
polynomial pair fits; they remain meaningful even if every cofactor
or either homogenizing coordinate becomes zero. -/
structure CofactorPairFits (r : Fin 4→R) (p q : Pair R) : Prop where
  front0 : p.x*r 0=p.z*r 1
  front1 : p.x*r 2=p.z*r 3
  rear0 : q.x*r 0=q.z*r 2
  rear1 : q.x*r 1=q.z*r 3

theorem CofactorPairFits.map (f : R→+*S) {r : Fin 4→R} {p q : Pair R}
    (h : CofactorPairFits r p q) :
    CofactorPairFits (fun i=>f (r i)) (archiveMapPair f p) (archiveMapPair f q) := by
  constructor
  · simpa only [archiveMapPair,map_mul] using congrArg f h.front0
  · simpa only [archiveMapPair,map_mul] using congrArg f h.front1
  · simpa only [archiveMapPair,map_mul] using congrArg f h.rear0
  · simpa only [archiveMapPair,map_mul] using congrArg f h.rear1

def cofactorFrontPair (r : Fin 4→R) : Bool→Pair R
  | false=>⟨r 1,r 0⟩
  | true=>⟨r 3,r 2⟩

def cofactorRearPair (r : Fin 4→R) : Bool→Pair R
  | false=>⟨r 2,r 0⟩
  | true=>⟨r 3,r 1⟩

theorem CofactorPairFits.front_scale {F : Type*} [Field F]
    {r : Fin 4→F} {p q : Pair F} (h : CofactorPairFits r p q)
    (live : pairActive p) (side : Bool) (unit : pairActive (cofactorFrontPair r side)) :
    ∃ k : F,k≠0 ∧ p=scaleProjectivePair k (cofactorFrontPair r side) := by
  cases side
  · exact pair_cross_scale live unit h.front0
  · exact pair_cross_scale live unit h.front1

theorem CofactorPairFits.rear_scale {F : Type*} [Field F]
    {r : Fin 4→F} {p q : Pair F} (h : CofactorPairFits r p q)
    (live : pairActive q) (side : Bool) (unit : pairActive (cofactorRearPair r side)) :
    ∃ k : F,k≠0 ∧ q=scaleProjectivePair k (cofactorRearPair r side) := by
  cases side
  · exact pair_cross_scale live unit h.rear0
  · exact pair_cross_scale live unit h.rear1

/-- The complete residue data forced by the physical projective
construction. If the literal strict table survives, use it. Otherwise
the active limiting strict direction still satisfies both polar gates
and every ordered ordinary incidence. -/
structure FibreWitness (g u v : R) (r : Fin 4→R) where
  front : Pair R
  rear : Pair R
  strict : Two R
  frontLive : pairActive front
  rearLive : pairActive rear
  strictLive : ∃ i j,strict i j≠0
  literalGates : Gates
    (projectiveArchiveTable g u v front rear [])
    (projectiveArchiveTable g u v front rear [some 0])
    (projectiveArchiveTable g u v front rear [none])
  strictGates : Gates
    (projectiveArchiveTable g u v front rear [])
    (projectiveArchiveTable g u v front rear [some 0]) strict
  strictChart : strict=projectiveArchiveTable g u v front rear [none] ∨
    ∀ i j,projectiveArchiveTable g u v front rear [none] i j=0
  cofactorFit : CofactorPairFits r front rear
  ordinary : ∀ i j h k : Bool,
    homDeckMinor g u v (projectiveDeck g u front rear
      (projectiveArchiveTable g u v front rear [])
      (projectiveArchiveTable g u v front rear [some 0]) strict i j h k)=0

variable {F : Type*} [Field F]

/-- A certified candidate direction pays every homogeneous
representative of the same fourth pairs and strict direction. -/
theorem witness_direction_false (g u v : F) (r : Fin 4→F)
    (W : FibreWitness g u v r) (p q : Pair F) (z : Two F) (a d κ : F)
    (na : a≠0) (nd : d≠0) (nκ : κ≠0)
    (pf : W.front=scaleProjectivePair a p) (qf : W.rear=scaleProjectivePair d q)
    (tf : W.strict=orderedScaleTable κ (sideWeight d) (sideWeight a) z)
    (i j h k : Bool)
    (cut : homDeckMinor g u v (projectiveDeck g u p q
      (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
      z i j h k)≠0) : False := by
  have gone:=W.ordinary i j h k
  rw [pf,qf,tf,projective_table_scale g u v a d p q [],
    projective_table_scale g u v a d p q [some 0]] at gone
  exact scaled_projective_minor_ne g u v a d κ p q _ _ z i j h k na nd nκ cut gone

theorem witness_literal_false (g u v : F) (r : Fin 4→F)
    (W : FibreWitness g u v r) (p q : Pair F) (a d : F) (na : a≠0) (nd : d≠0)
    (pf : W.front=scaleProjectivePair a p) (qf : W.rear=scaleProjectivePair d q)
    (strict : ∃ i j,projectiveArchiveTable g u v p q [none] i j≠0)
    (i j h k : Bool)
    (cut : homDeckMinor g u v (projectiveDeck g u p q
      (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
      (projectiveArchiveTable g u v p q [none]) i j h k)≠0) : False := by
  have tf : W.strict=orderedScaleTable 1 (sideWeight d) (sideWeight a)
      (projectiveArchiveTable g u v p q [none]) := by
    rcases W.strictChart with eq|zero
    · rw [eq,pf,qf,projective_table_scale]
    · obtain ⟨ii,jj,live⟩:=strict
      have gone:=zero ii jj
      rw [pf,qf,projective_table_scale] at gone
      change (1:F)*sideWeight d ii*sideWeight a jj*
        projectiveArchiveTable g u v p q [none] ii jj=0 at gone
      have nr : sideWeight d ii≠0 := by cases ii <;> simp [sideWeight,nd]
      have nc : sideWeight a jj≠0 := by cases jj <;> simp [sideWeight,na]
      exact False.elim (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero nr) nc) live gone)
  exact witness_direction_false g u v r W p q _ a d 1 na nd one_ne_zero pf qf tf i j h k cut

/-- The regular branch needs just an available cofactor pair on
each side, a live literal strict table and the selected ordinary cut.
No residue nonzero assumption on the first cofactor is used. -/
theorem regular_witness_false (g u v : F) (r : Fin 4→F)
    (W : FibreWitness g u v r) (aSide dSide : Bool)
    (af : pairActive (cofactorFrontPair r aSide))
    (df : pairActive (cofactorRearPair r dSide))
    (strict : ∃ i j,projectiveArchiveTable g u v (cofactorFrontPair r aSide)
      (cofactorRearPair r dSide) [none] i j≠0)
    (i j h k : Bool)
    (cut : let p:=cofactorFrontPair r aSide
      let q:=cofactorRearPair r dSide
      homDeckMinor g u v (projectiveDeck g u p q
        (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
        (projectiveArchiveTable g u v p q [none]) i j h k)≠0) : False := by
  obtain ⟨a,na,pf⟩:=W.cofactorFit.front_scale W.frontLive aSide af
  obtain ⟨d,nd,qf⟩:=W.cofactorFit.rear_scale W.rearLive dSide df
  exact witness_literal_false g u v r W _ _ a d na nd pf qf strict i j h k cut

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
