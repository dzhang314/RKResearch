module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveProjectiveWitness
public import RKCert.ReviewedNative.ProjectiveBilinearCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact finite projective fibre reductions. The regular branch
may use either cofactor-pair chart. The singular branch keeps the full
bilinear fibre, and the literal-zero strict table reduces to its own
two-bilinear projective rank-one direction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil Moment
open ProjectiveBilinearCover

variable {R : Type*} [CommRing R]

theorem cofactor_fit_cancel_scale [IsDomain R] (r : Fin 4→R) (p q : Pair R)
    (k : R) (nk : k≠0) (h : CofactorPairFits (fun i=>k*r i) p q) :
    CofactorPairFits r p q := by
  constructor
  · apply mul_left_cancel₀ nk
    linear_combination h.front0
  · apply mul_left_cancel₀ nk
    linear_combination h.front1
  · apply mul_left_cancel₀ nk
    linear_combination h.rear0
  · apply mul_left_cancel₀ nk
    linear_combination h.rear1

/-- On the unit-diagonal residue chart the common g² cofactor
factor may be removed; no individual cofactor is cancelled. -/
def FibreWitness.cancelCofactorScale [IsDomain R] {g u v : R} {r : Fin 4→R}
    (k : R) (nk : k≠0) (W : FibreWitness g u v (fun i=>k*r i)) :
    FibreWitness g u v r :=
  ⟨W.front,W.rear,W.strict,W.frontLive,W.rearLive,W.strictLive,
    W.literalGates,W.strictGates,W.strictChart,
    cofactor_fit_cancel_scale r W.front W.rear k nk W.cofactorFit,W.ordinary⟩

theorem witness_bilinear_rows_zero (g u v : R) (r : Fin 4→R)
    (W : FibreWitness g u v r) (i : Fin 3) :
    (archiveBilinearRows g u v i).eval W.front W.rear=0 := by
  fin_cases i
  · exact (projective_strict_form g u v W.front W.rear).trans W.literalGates.strict
  · exact (projective_mixed_form g u v W.front W.rear []).trans W.literalGates.mixedMass
  · exact (projective_mixed_form g u v W.front W.rear [some 0]).trans W.literalGates.mixedClock

/-- With outer product ordered by (z,x), the polar gate is the
literal row (M11,-M01,-M10,M00) used in the limiting-T replay. -/
def directionForm (m : Two R) : Bi R :=
  ⟨m true true,-m false true,-m true false,m false false⟩

theorem direction_form_eval (m : Two R) (p q : Pair R) :
    (directionForm m).eval p q=polar m (projectiveOuter p q) := by
  unfold directionForm Bi.eval polar projectiveOuter pairCoordinate
  ring

variable {F : Type*} [Field F]

/-- Descale a strict witness by the nonzero fourth-pair row/column
factors. The remaining active rank-one direction has the precise
two bilinear equations of the limiting strict fibre. -/
theorem witness_limiting_outer (g u v : F) (r : Fin 4→F)
    (W : FibreWitness g u v r) (p q : Pair F) (a d : F) (na : a≠0) (nd : d≠0)
    (pf : W.front=scaleProjectivePair a p) (qf : W.rear=scaleProjectivePair d q) :
    ∃ x y : Pair F,pairActive x ∧ pairActive y ∧
      W.strict=orderedScaleTable 1 (sideWeight d) (sideWeight a) (projectiveOuter x y) ∧
      (directionForm (projectiveArchiveTable g u v p q [])).eval x y=0 ∧
      (directionForm (projectiveArchiveTable g u v p q [some 0])).eval x y=0 := by
  let z : Two F:=fun i j=>W.strict i j/(sideWeight d i*sideWeight a j)
  have nr (i : Bool) : sideWeight d i≠0 := by cases i <;> simp [sideWeight,nd]
  have nc (j : Bool) : sideWeight a j≠0 := by cases j <;> simp [sideWeight,na]
  have tf : W.strict=orderedScaleTable 1 (sideWeight d) (sideWeight a) z := by
    funext i j
    change W.strict i j=(1:F)*sideWeight d i*sideWeight a j*
      (W.strict i j/(sideWeight d i*sideWeight a j))
    rw [one_mul,mul_comm (sideWeight d i*sideWeight a j),div_mul_cancel₀ _ (mul_ne_zero (nr i) (nc j))]
  have gates:=W.strictGates
  rw [pf,qf,tf,projective_table_scale g u v a d p q [],
    projective_table_scale g u v a d p q [some 0]] at gates
  have base:=gates_of_ordered_scale one_ne_zero one_ne_zero nr nc gates
  have live : ∃i j,z i j≠0 := by
    obtain ⟨i,j,nz⟩:=W.strictLive
    refine ⟨i,j,?_⟩
    intro gone
    apply nz
    rw [tf]
    change (1:F)*sideWeight d i*sideWeight a j*z i j=0
    rw [gone,mul_zero]
  obtain ⟨x,y,xlive,ylive,outer⟩:=rank_one_outer z base.strict live
  rw [outer] at tf base
  exact ⟨x,y,xlive,ylive,tf,
    (direction_form_eval _ x y).trans base.mixedMass,
    (direction_form_eval _ x y).trans base.mixedClock⟩

/-- Scaling the two factors of an outer direction just gives one
additional nonzero strict multiplier for the entire ordinary deck. -/
theorem outer_scale (x y : Pair R) (a d : R) :
    projectiveOuter (scaleProjectivePair a x) (scaleProjectivePair d y)=
      fun i j=>(a*d)*projectiveOuter x y i j := by
  funext i j
  cases i <;> cases j <;>
    simp only [projectiveOuter,pairCoordinate,scaleProjectivePair] <;> ring

theorem witness_outer_candidate_false (g u v : F) (r : Fin 4→F)
    (W : FibreWitness g u v r) (p q x y X Y : Pair F) (a d e f : F)
    (na : a≠0) (nd : d≠0) (ne' : e≠0) (nf : f≠0)
    (pf : W.front=scaleProjectivePair a p) (qf : W.rear=scaleProjectivePair d q)
    (tf : W.strict=orderedScaleTable 1 (sideWeight d) (sideWeight a) (projectiveOuter X Y))
    (xf : X=scaleProjectivePair e x) (yf : Y=scaleProjectivePair f y)
    (i j h k : Bool)
    (cut : homDeckMinor g u v (projectiveDeck g u p q
      (projectiveArchiveTable g u v p q []) (projectiveArchiveTable g u v p q [some 0])
      (projectiveOuter x y) i j h k)≠0) : False := by
  have eq : W.strict=orderedScaleTable (e*f) (sideWeight d) (sideWeight a)
      (projectiveOuter x y) := by
    rw [tf,xf,yf,outer_scale]
    funext i j
    unfold orderedScaleTable
    ring
  exact witness_direction_false g u v r W p q (projectiveOuter x y) a d (e*f)
    na nd (mul_ne_zero ne' nf) pf qf eq i j h k cut

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
