module

public import RKCert.ReviewedNative.RootedTreeHalfBankFit
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! Coordinate interfaces for a finite primal/dual fit. A right attachment
uses a fixed matrix, while a left attachment may also require the graded
stage action. Pullbacks are read in their genuine transpose order. -/
namespace RKResearch.Certified.RootedTreeHalfBank
open scoped Matrix BigOperators

variable {R ι : Type*} [CommRing R] [Fintype ι]

def rowMap (w : ι→R) : Row R (ι→R) where
  toFun x := w ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' a x := by simp only [dotProduct_smul,smul_eq_mul,RingHom.id_apply]

def rowsLinear : (ι→R) →ₗ[R] Row R (ι→R) where
  toFun := rowMap
  map_add' a b := LinearMap.ext (fun x => add_dotProduct _ _ _)
  map_smul' a b := LinearMap.ext (fun x => by
    change (a • b) ⬝ᵥ x=a*(b ⬝ᵥ x)
    rw [smul_dotProduct,smul_eq_mul])

omit [Fintype ι] in
theorem coordinate_fit {τ : Type*} [Fintype τ] (B : τ→ι→R) (v : ι→R) (c : τ→R)
    (h : ∀ j,v j=∑ i,c i*B i j) : Fits (R:=R) B v := by
  refine ⟨c,?_⟩
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h j

theorem fitted_rows {τ : Type*} [Fintype τ] (B : τ→ι→R) (v : ι→R) (c : τ→R)
    (h : ∀ j,v j=∑ i,c i*B i j) : Fits (R:=R) (fun i=>rowMap (B i)) (rowMap v) :=
  (coordinate_fit B v c h).map rowsLinear

theorem rowMap_mulVec (w : ι→R) (M : Matrix ι ι R) (v : ι→R) :
    rowMap w (M *ᵥ v)=rowMap (w ᵥ* M) v :=
  Matrix.dotProduct_mulVec _ _ _

end RKResearch.Certified.RootedTreeHalfBank
