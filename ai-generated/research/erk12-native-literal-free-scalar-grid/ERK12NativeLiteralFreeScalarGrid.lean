module
public import ERK12NativeAnchoredScalarAdvance
public import ERK12NativeAnchoredQuinticModelEquality
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Preserve independent values on the actual free model set.
The ordinary degree-bounded coordinates belong only to the
weighted reads off that set. -/
def literalFreeModelFlagRead (M F : Finset K) (z : K→K) (s : ℕ) :
    (degreeLT K (s+1) × (F→K)) →ₗ[K] (M→K) :=
  LinearMap.pi fun x : M=> if hx : (x:K)∈F then
    (LinearMap.proj (R:=K) ⟨(x:K),hx⟩).comp (LinearMap.snd K (degreeLT K (s+1)) (F→K))
  else ((z (x:K)) • (Polynomial.leval (x:K))).comp
    ((degreeLT K (s+1)).subtype.comp (LinearMap.fst K (degreeLT K (s+1)) (F→K)))

theorem literal_free_model_flag_read_at
    (M F : Finset K) (z : K→K) (s : ℕ) (v : degreeLT K (s+1) × (F→K)) (x : M) :
    literalFreeModelFlagRead M F z s v x=
      if hx : (x:K)∈F then v.2 ⟨(x:K),hx⟩ else z (x:K)*(v.1:K[X]).eval (x:K) := by
  unfold literalFreeModelFlagRead
  rw [LinearMap.pi_apply]
  by_cases hx : (x:K)∈F
  · rw [dite_eq_left hx,dite_eq_left hx] <;> rfl
  · rw [dite_eq_right hx,dite_eq_right hx] <;> rfl

def explicitModelRead (M : Finset K) (v : M→K) (x : K) : K :=
  if hx : x∈M then v ⟨x,hx⟩ else 0

private theorem anchored_model_read_interpolation_eval
    (M : Finset K) (v : M→K) {x : K} (xm : x∈M) (x0 : x≠0) :
    (anchoredGridInput M (explicitModelRead M v) 1).eval x=v ⟨x,xm⟩ := by
  rw [anchored_grid_input_val M _ _ xm x0,explicitModelRead,dite_eq_left xm,eval_one,mul_one]

/-- Literal inverse of fixed-model evaluation for anchored quintics. -/
def literalAnchoredReadInterpolation (M : Finset K) (five : M.card=5)
    (x0 : ∀ x∈M,x≠0) : (M→K) →ₗ[K] K[X] where
  toFun v := anchoredGridInput M (explicitModelRead M v) 1
  map_add' u v := by
    apply anchored_quintics_equal_of_five_model_reads M five x0
      (anchored_grid_input_degree M five _ _)
      (natDegree_add_le_of_degree_le
        (anchored_grid_input_degree M five _ _) (anchored_grid_input_degree M five _ _))
      (anchored_grid_input_zero M _ _) (by simp only [eval_add,anchored_grid_input_zero,add_zero])
    intro x xm
    simp only [eval_add,anchored_model_read_interpolation_eval M _ xm (x0 x xm)] <;> rfl
  map_smul' k u := by
    apply anchored_quintics_equal_of_five_model_reads M five x0
      (anchored_grid_input_degree M five _ _)
      ((natDegree_smul_le _ _).trans (anchored_grid_input_degree M five _ _))
      (anchored_grid_input_zero M _ _) (by rw [eval_smul,anchored_grid_input_zero,smul_zero])
    intro x xm
    simp only [eval_smul,anchored_model_read_interpolation_eval M _ xm (x0 x xm)] <;> rfl

theorem literal_anchored_read_interpolation_degree
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0) (v : M→K) :
    (literalAnchoredReadInterpolation M five x0 v).natDegree≤5 :=
  anchored_grid_input_degree M five _ _

theorem literal_anchored_read_interpolation_zero
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0) (v : M→K) :
    (literalAnchoredReadInterpolation M five x0 v).eval 0=0 :=
  anchored_grid_input_zero M _ _

theorem literal_anchored_read_interpolation_eval
    (M : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0) (v : M→K) {x : K} (xm : x∈M) :
    (literalAnchoredReadInterpolation M five x0 v).eval x=v ⟨x,xm⟩ :=
  anchored_model_read_interpolation_eval M v xm (x0 x xm)

#print axioms literal_free_model_flag_read_at
#print axioms literal_anchored_read_interpolation_eval
end
end RKResearch.Certified.Graded.ERK12
end
