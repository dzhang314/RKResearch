module

public import RKCert.ReviewedNative.QuadraticPairStageMatrices
public import RKCert.ReviewedNative.RootedTreeHalfBankActual
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

@[expose] public section

/-! Evaluating the split stage algebra gives a physical realization of the
reviewed two-sided rooted-tree bank. The affine coordinate is multiplied
but never sent through the ordinary stage matrix. -/
namespace RKResearch.Certified.QuadraticPairStage
open RootedTreeHalfBank BlockStrictConjugation
open scoped Matrix

variable {S D F : Type*} [Fintype S] [Fintype D] [DecidableEq S] [DecidableEq D] [Field F]
abbrev SlotState (S D F : Type*) := (Slot S D→F)×F

def seed : SlotState S D F := (unitSlots,1)

def stageRead (A : Matrix (Slot S D) (Slot S D) F) : SlotState S D F→ₗ[F](Slot S D→F) where
  toFun x := A *ᵥ x.1
  map_add' x y := Matrix.mulVec_add A x.1 y.1
  map_smul' r x := Matrix.mulVec_smul A r x.1

def joined (p s : D→F) (A : Matrix (Slot S D) (Slot S D) F) (n : Nat) :
    Join F (SlotState S D F) :=
  LinearMap.mk₂ F (fun x y => (timesSlots p s x.1 ((n:F) • (A *ᵥ y.1)),x.2*y.2))
    (fun x y z => Prod.ext (times_add_left p s x.1 y.1 _) (add_mul _ _ _))
    (fun r x y => Prod.ext (times_smul_left p s r x.1 _) (mul_assoc _ _ _))
    (fun x y z => by
      apply Prod.ext
      · change timesSlots p s x.1 ((n:F) • (A *ᵥ (y.1+z.1)))=_
        rw [Matrix.mulVec_add,smul_add,times_add_right]
        rfl
      · exact mul_add _ _ _)
    (fun r x y => by
      apply Prod.ext
      · change timesSlots p s x.1 ((n:F) • (A *ᵥ (r • y.1)))=_
        rw [Matrix.mulVec_smul,smul_comm (n:F) r,times_smul_right]
        rfl
      · exact (mul_left_comm r x.2 y.2).symm)

theorem intertwine (u v : D→F) (live : ∀ d,u d≠v d) (g : F) (N : Matrix (Slot S D) (Slot S D) F)
    (y : Slot S D→F) :
    evaluation u v *ᵥ ((g • (1 : Matrix (Slot S D) (Slot S D) F)+N) *ᵥ y)=
      tableau g (evaluation u v) N (interpolation u v) *ᵥ (evaluation u v *ᵥ y) := by
  rw [tableau,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [interpolation_action,evaluation_action u v y,interp_eval u v live]

def physical (u v p s : D→F) (live : ∀ d,u d≠v d) (hp : ∀ d,u d*v d=p d) (hs : ∀ d,u d+v d=s d)
    (g : F) (N : Matrix (Slot S D) (Slot S D) F) :
    Physical (tableau g (evaluation u v) N (interpolation u v)) seed
      (joined p s (g • (1 : Matrix (Slot S D) (Slot S D) F)+N)) where
  stage := stageRead (evaluation u v)
  mass := LinearMap.snd F (Slot S D→F) F
  stage_leaf := (evaluation_action u v unitSlots).trans (eval_unit u v)
  mass_leaf := rfl
  stage_join n x y := by
    change evaluation u v *ᵥ (timesSlots p s x.1 ((n:F) • ((g • (1 : Matrix (Slot S D) (Slot S D) F)+N) *ᵥ y.1)))=
      (evaluation u v *ᵥ x.1)*((n:F) • (tableau g (evaluation u v) N (interpolation u v) *ᵥ (evaluation u v *ᵥ y.1)))
    rw [evaluation_action,eval_times p s u v hp hs,← evaluation_action,← evaluation_action,
      Matrix.mulVec_smul,intertwine u v live]
  mass_join _ _ _ := rfl

def modelOut (w : Slot S D→F) (n : Nat) : Row F (SlotState S D F) where
  toFun x := (n:F)*(w ⬝ᵥ x.1)-x.2
  map_add' x y := by
    change (n:F)*(w ⬝ᵥ (x.1+y.1))-(x.2+y.2)=_
    rw [dotProduct_add]
    ring
  map_smul' r x := by
    change (n:F)*(w ⬝ᵥ (r • x.1))-r*x.2=r*((n:F)*(w ⬝ᵥ x.1)-x.2)
    rw [dotProduct_smul,smul_eq_mul]
    ring

theorem physical_row (u v p s : D→F) (live : ∀ d,u d≠v d) (hp : ∀ d,u d*v d=p d) (hs : ∀ d,u d+v d=s d)
    (g : F) (N : Matrix (Slot S D) (Slot S D) F) (w : Slot S D→F) (n : Nat) :
    (physical u v p s live hp hs g N).residual (w ᵥ* interpolation u v) n=modelOut w n := by
  apply LinearMap.ext
  intro x
  change (n:F)*((w ᵥ* interpolation u v) ⬝ᵥ (evaluation u v *ᵥ x.1))-x.2=(n:F)*(w ⬝ᵥ x.1)-x.2
  rw [← Matrix.dotProduct_mulVec,interpolation_action,evaluation_action,interp_eval u v live]

end RKResearch.Certified.QuadraticPairStage
