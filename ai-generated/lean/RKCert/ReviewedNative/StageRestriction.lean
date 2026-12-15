module

public import RKResearch.OrderConditions

public section

/-! Principal restriction preserves rooted outputs on any input-closed set
of stages containing the nonzero output weights. -/
namespace RKResearch.Certified.StageRestriction

open scoped Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
variable {A : Matrix ι ι R} (e : κ ↪ ι)
variable (closed : ∀ i : κ, ∀ j ∉ Set.range e, A (e i) j = 0)
include closed

/-- Restriction intertwines the action when omitted inputs have zero taps. -/
theorem mulVec_principal (v : ι → R) :
    A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply]
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [closed i j hj, zero_mul]) (fun _ => rfl)

theorem Φ_principal (t : FiniteRootedTree) :
    Φ t (A.submatrix e e) = Φ t A ∘ e := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    rw [Φ, Φ, ht, hu, mulVec_principal e closed]
    rfl

theorem scalar_principal (b : ι → R) (zero : ∀ i ∉ Set.range e, b i = 0) (t : FiniteRootedTree) :
    (b ∘ e) ⬝ᵥ Φ t (A.submatrix e e) = b ⬝ᵥ Φ t A := by
  rw [Φ_principal e closed]
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi => by rw [zero i hi, zero_mul]) (fun _ => rfl)

end RKResearch.Certified.StageRestriction
