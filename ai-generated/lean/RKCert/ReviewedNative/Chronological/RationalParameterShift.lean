module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Taylor

public section

/-! # Translations of the rational-function parameter -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

variable {K : Type*} [Field K]

/-- Translate the rational-function parameter by a ground-field constant. -/
noncomputable def parameterShift (a : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.taylorEquiv a)

theorem parameterShift_polynomial (a : K) (p : Polynomial K) :
    parameterShift a (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) (p.comp (X + C a)) := by
  rw [parameterShift, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl

@[simp] theorem parameterShift_X (a : K) :
    parameterShift a (RatFunc.X : RatFunc K) = RatFunc.X + algebraMap K (RatFunc K) a := by
  rw [RatFunc.X, parameterShift_polynomial, X_comp, map_add, RatFunc.algebraMap_C]
  rfl

@[simp] theorem parameterShift_symm (a : K) : (parameterShift a).symm = parameterShift (-a) := by
  simp [parameterShift]


theorem parameterShift_add (a b : K) (f : RatFunc K) :
    parameterShift a (parameterShift b f) = parameterShift (a+b) f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, parameterShift_polynomial, comp_assoc, add_comp, X_comp, C_comp,
    ← add_assoc, map_add]

/-- Translation acting on a vector of rational functions. -/
noncomputable def parameterShiftVec (ι : Type*) (a : K) :
    (ι → RatFunc K) →ₛₗ[((parameterShift a).toRingEquiv : RatFunc K →+* RatFunc K)]
      (ι → RatFunc K) where
  toFun v i := parameterShift a (v i)
  map_add' v w := funext fun i => map_add (parameterShift a) (v i) (w i)
  map_smul' c v := funext fun i => map_mul (parameterShift a) c (v i)

@[simp] theorem parameterShiftVec_apply {ι : Type*} (a : K) (v : ι → RatFunc K) (i : ι) :
    parameterShiftVec ι a v i = parameterShift a (v i) := by rw [parameterShiftVec]; rfl

theorem parameterShiftVec_add {ι : Type*} (a b : K) (v : ι → RatFunc K) :
    parameterShiftVec ι a (parameterShiftVec ι b v) = parameterShiftVec ι (a+b) v :=
  funext fun i => parameterShift_add a b (v i)

@[simp] theorem parameterShift_zero (f : RatFunc K) : parameterShift (0 : K) f = f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, parameterShift_polynomial, map_zero, add_zero, comp_X]

@[simp] theorem parameterShiftVec_zero {ι : Type*} (v : ι → RatFunc K) :
    parameterShiftVec ι (0 : K) v = v :=
  funext fun i => parameterShift_zero (v i)

end RKResearch.Certified.Graded.Chronological
