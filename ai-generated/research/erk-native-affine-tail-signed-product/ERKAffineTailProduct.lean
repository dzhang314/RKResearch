module

public import ERKLinearTailFold
public import ERKAffineConjugateWeights

@[expose] public section

/-! # Exact quadratic factors of two physical linear readbacks -/
namespace RKResearch.Certified.Graded.Reverse
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- The original two physical anchors with affine parameter α.
No ordering or field sign condition is implicit in this linear row. -/
def affineReadbackRow (a d : Fin n) (α : K) : Fin n→K :=
  (1-α) • coordinate a+α • coordinate d

private theorem row_swap (u v : Fin n→K) : row u v=row v u := by
  simp only [row_apply,dotProduct_comm]

theorem affineReadbackRow_at (a d : Fin n) (α : K) (u : Fin n→K) :
    row (affineReadbackRow a d α) u=u a+α*(u d-u a) := by
  rw [row_swap,affineReadbackRow,map_add,map_smul,map_smul,row_coordinate,row_coordinate,smul_eq_mul,
    smul_eq_mul]
  ring

/-- The literal terminal readback can either be an exact earlier copy,
or one more affine evaluation using the same two physical anchors. -/
def affineTailTerminalReadback (a d : Fin n) (choice : Sum (Fin n) K) : Fin n→K :=
  match choice with
  | .inl x => coordinate x
  | .inr α => affineReadbackRow a d α

def affineTailTerminalQuadratic (choice : Sum (Fin n) K) : K :=
  match choice with
  | .inl _ => 0
  | .inr α => α*(α-1)

def affineTailQuadraticCoefficient (θ : K) (choice : Sum (Fin n) K) (b : Fin (n+2)→K) : K :=
  b (pairPenult n)*θ*(θ-1)+b (pairLast n)*affineTailTerminalQuadratic choice

private theorem affine_read_mismatch (a d : Fin n) (θ : K) (u v : Fin n→K) :
    row (affineReadbackRow a d θ) u*row (affineReadbackRow a d θ) v-
      row (affineReadbackRow a d θ) (u*v)=
    θ*(θ-1)*(u d-u a)*(v d-v a) := by
  simp only [affineReadbackRow_at,Pi.mul_apply]
  ring

private theorem terminal_read_mismatch (a d : Fin n) (choice : Sum (Fin n) K) (u v : Fin n→K) :
    let R := affineTailTerminalReadback a d choice
    row R u*row R v-row R (u*v)=affineTailTerminalQuadratic choice*(u d-u a)*(v d-v a) := by
  cases choice with
  | inl x =>
    change row (coordinate x) u*row (coordinate x) v-row (coordinate x) (u*v)=0*_*_
    have read (z : Fin n→K) : row (coordinate x) z=z x :=
      (row_swap _ _).trans (row_coordinate z x)
    simp only [read,Pi.mul_apply,sub_self,zero_mul]
  | inr α => exact affine_read_mismatch a d α u v

/-- The product discrepancy of the full original tail is a single
quadratic form in the two retained anchor differences. Both raw and
signed physical weights and repeated terminal phases are allowed. -/
theorem affine_tail_weighted_product_defect
    (a d : Fin n) (θ : K) (choice : Sum (Fin n) K)
    (b : Fin (n+2)→K) (u v : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    row b ((linearTailCopy P T u)*(linearTailCopy P T v)) -
      row (linearTailFold P T b) (u*v) =
        affineTailQuadraticCoefficient θ choice b*(u d-u a)*(v d-v a) := by
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let z := (linearTailCopy P T u)*(linearTailCopy P T v)
  have pre : prefixRestrict (pairPrefixBound n) z=u*v := by
    funext i
    simp only [z,prefixRestrict_apply,Pi.mul_apply,linearTailCopy_left]
  have err := linearTailFold_error P T b z
  change row b z-row (linearTailFold P T b) (prefixRestrict (pairPrefixBound n) z)=
    b (pairPenult n)*(z (pairPenult n)-row P (prefixRestrict (pairPrefixBound n) z))+
    b (pairLast n)*(z (pairLast n)-row T (prefixRestrict (pairPrefixBound n) z)) at err
  rw [pre] at err
  simp only [z,Pi.mul_apply,linearTailCopy_penult,linearTailCopy_last] at err
  change row b z-row (linearTailFold P T b) (u*v)=_
  rw [err,show row P u*row P v-row P (u*v)=_ from affine_read_mismatch a d θ u v,
    show row T u*row T v-row T (u*v)=_ from terminal_read_mismatch a d choice u v]
  unfold affineTailQuadraticCoefficient
  ring

/-- The exact dual conjugation adds just the signed one-coordinate
quadratic correction, on arbitrary columns, not only trees. -/
theorem affine_conjugated_product_row_defect {a d : Fin n} (ad : a≠d) {μ : K} (nz : μ≠0)
    (w u v : Fin n→K) :
    row (affineConjugateWeights a d μ w)
      ((affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)) - row w (u*v) =
      (μ-1)*w d*(u d-u a)*(v d-v a) := by
  have e := congrArg (row (affineConjugateWeights a d μ w))
    (affineCoordinateMix_mul_defect a d μ u v)
  rw [map_sub,affineConjugateWeights_dual ad nz,map_smul,row_coordinate,smul_eq_mul,
    affineConjugateWeights_at_second ad] at e
  rw [e]
  have inverse : μ*μ⁻¹=1 := mul_inv_cancel₀ nz
  linear_combination ((μ-1)*w d*(u d-u a)*(v d-v a))*inverse

/-- Once the two scalar corrections agree, the full signed
bilinear pairing of arbitrary retained columns is transported
exactly between the original and the strictly conjugated prefix. -/
theorem affine_tail_conjugate_product_pairing {a d : Fin n} (ad : a≠d) {μ : K} (nz : μ≠0)
    (θ : K) (choice : Sum (Fin n) K) (b : Fin (n+2)→K)
    (pay : (μ-1)*linearTailFold (affineReadbackRow a d θ)
      (affineTailTerminalReadback a d choice) b d=affineTailQuadraticCoefficient θ choice b)
    (u v : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    let w := linearTailFold P T b
    row b ((linearTailCopy P T u)*(linearTailCopy P T v))=
      row (affineConjugateWeights a d μ w)
        ((affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)) := by
  have e := affine_tail_weighted_product_defect a d θ choice b u v
  have f := affine_conjugated_product_row_defect ad nz
    (linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b) u v
  rw [pay] at f
  have same := e.trans f.symm
  linear_combination same

#print axioms affineReadbackRow_at
#print axioms affine_tail_weighted_product_defect
#print axioms affine_conjugated_product_row_defect
#print axioms affine_tail_conjugate_product_pairing

end
end RKResearch.Certified.Graded.Reverse
