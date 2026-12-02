module

public import ERKAffineStrictConjugation
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The exact dual weights and their next rooted elementary error -/
namespace RKResearch.Certified.Graded
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- The change is dual to the actual one-coordinate affine
interpolation, not a change of the quadrature moments by fiat. -/
def affineConjugateWeights (a d : ι) (μ : K) (b : ι → K) : ι → K :=
  b+((1-μ⁻¹)*b d) • coordinate a+((μ⁻¹-1)*b d) • coordinate d

private theorem mix_eq_add_coordinate (a d : ι) (μ : K) (u : ι → K) :
    affineCoordinateMix a d μ u =
      u+((μ-1)*(u d-u a)) • coordinate d := by
  classical
  funext i
  by_cases e : i=d
  · subst i
    have atD : coordinate (K:=K) d d=1 := by simp [coordinate]
    simp only [affineCoordinateMix_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,atD,mul_one]
    ring
  · have ats : coordinate (K:=K) d i=0 := by simp [coordinate,e]
    simp only [affineCoordinateMix_off a d μ _ e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      ats,mul_zero,add_zero]

theorem affineConjugateWeights_at_second {a d : ι} (ad : a≠d) (μ : K) (b : ι → K) :
    affineConjugateWeights a d μ b d=μ⁻¹*b d := by
  classical
  have a0 : coordinate (K:=K) a d=0 := by simp [coordinate,ad.symm]
  have d1 : coordinate (K:=K) d d=1 := by simp [coordinate]
  simp only [affineConjugateWeights,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a0,d1,mul_zero,add_zero,mul_one]
  ring

/-- The new row with the new affine column reads the old pairing
exactly on every column, including arbitrary row-defect columns. -/
theorem affineConjugateWeights_dual {a d : ι} (ad : a≠d) {μ : K} (nz : μ≠0)
    (b u : ι → K) : row (affineConjugateWeights a d μ b) (affineCoordinateMix a d μ u)=row b u := by
  let v := affineCoordinateMix a d μ u
  have sym (w z : ι → K) : row w z=row z w := by simp only [row_apply,dotProduct_comm]
  have uv : row b v=row b u+(μ-1)*(u d-u a)*b d := by
    rw [show v=u+((μ-1)*(u d-u a)) • coordinate d from mix_eq_add_coordinate a d μ u,
      map_add,map_smul,row_coordinate,smul_eq_mul]
  have va : v a=u a := affineCoordinateMix_off a d μ u ad
  have vd : v d=u a+μ*(u d-u a) := affineCoordinateMix_at a d μ u
  have prod : μ*μ⁻¹=1 := mul_inv_cancel₀ nz
  calc
    row (affineConjugateWeights a d μ b) v = row v (affineConjugateWeights a d μ b) := sym _ _
    _ = row v b+((1-μ⁻¹)*b d)*v a+((μ⁻¹-1)*b d)*v d := by
      rw [affineConjugateWeights,map_add,map_add,map_smul,map_smul,row_coordinate,row_coordinate,
        smul_eq_mul,smul_eq_mul]
    _ = row b u := by
      rw [sym v b,uv,va,vd]
      linear_combination ((u d-u a)*b d)*prod

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) K} {a d : Fin n} {μ : K}

/-- The elementary weight is unaltered through the exact doubled
anchor match, for the literal strict-conjugate pairing. -/
theorem affineConjugate_elementary_weight
    (ad : a≠d) (nz : μ≠0) (b : Fin n → K)
    (q : ℕ) (matched : ∀ t : FiniteRootedTree,
      (t.order : ℕ)≤q → Φ t A a=Φ t A d)
    (t : FiniteRootedTree) (ht : (t.order : ℕ)≤2*q) :
    row (affineConjugateWeights a d μ b) (Φ t (affineConjugate A a d μ))=
      row b (Φ t A) := by
  rw [affineConjugate_tree_transport ad nz q matched t ht]
  exact affineConjugateWeights_dual ad nz _ _

/-- At the one further tree size the correction in the output pairing
is exactly (μ−1)b_d times the two untransformed anchor differences.
Actual strictness and unchanged nodes are supplied by the companion theorem. -/
theorem affineConjugate_next_elementary_defect
    (ad : a≠d) (nz : μ≠0) (b : Fin n → K)
    (q : ℕ) (matched : ∀ t : FiniteRootedTree,
      (t.order : ℕ)≤q → Φ t A a=Φ t A d)
    (left right : FiniteRootedTree)
    (ht : ((left ◂ right).order : ℕ)≤2*q+1) :
    row (affineConjugateWeights a d μ b) (Φ (left ◂ right) (affineConjugate A a d μ))-
      row b (Φ (left ◂ right) A)=
      ((μ-1)*b d)*(Φ left A d-Φ left A a)*
        (mat A (Φ right A) d-mat A (Φ right A) a) := by
  have g := affine_similarity_next_tree_defect (affineConjugate_intertwines ad nz)
    q matched left right ht
  have gOut := congrArg (row (affineConjugateWeights a d μ b)) g
  rw [map_sub,affineConjugateWeights_dual ad nz,map_smul,row_coordinate,
    smul_eq_mul,affineConjugateWeights_at_second ad] at gOut
  rw [gOut]
  have prod : μ*μ⁻¹=1 := mul_inv_cancel₀ nz
  linear_combination ((μ-1)*b d*(Φ left A d-Φ left A a)*
    (mat A (Φ right A) d-mat A (Φ right A) a))*prod

#print axioms affineConjugateWeights_at_second
#print axioms affineConjugateWeights_dual
#print axioms affineConjugate_elementary_weight
#print axioms affineConjugate_next_elementary_defect

end
end RKResearch.Certified.Graded
