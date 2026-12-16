module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingPrimitiveHeadLine
public import RKCert.ReviewedNative.Chronological.AnchoredBlockCoupling
import Lean.Elab.Tactic.Omega

public section

/-! # The actual corrected coupling detects the pivot-zero head -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

/-- In the full-visible preceding allocation, the exact primitive
coupling detects the original head primitive kernel modulo the
invisible error line. Consequently it detects every primitive-kernel
head with its eventual deleted pivot coordinate equal to zero. -/
theorem ResidualBand.first_deficient_early_pivot_zero_coupling_detect_of_two
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) a
    let J := PhysicalInterval (d+1) a b
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let A₀ : Matrix J I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let A₁ : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∀ E : (I → K) →ₗ[K] (PhysicalPrefix (d+1) b → K),
    (∀ v, E v∈prefixErrors P.W b) →
    (∀ v∈prefixErrors P.W a, physicalPrefixRestriction ab (E v)=v) →
    let F := E.toMatrix'.submatrix (physicalIntervalInclusion a0) id
    let M := A₀-F*A₁
    let D := prefixPrimitive P.primitiveMatrix P.W a
    let read := (LinearMap.proj p : (I → K) →ₗ[K] K)
    Disjoint (D.ker ⊓ read.ker) (L*M).mulVecLin.ker := by
  intro T C e ha hb short rankA rankB invis live I J L A₀ A₁ E into sec F M D read
  let wA : I → K := fun i => w i.val
  have nw : wA≠0 := fun eq => live (congrFun eq p)
  have eq := P.first_deficient_preceding_primitive_head_line_of_two origin top tri large near a b ab w hw
    ha hb short rankA rankB invis nw
  obtain ⟨full,_,_⟩ := P.first_deficient_preceding_full_of_equal_errors_of_two origin top tri large near a b
    ha hb short (rankA.trans rankB.symm)
  apply Submodule.disjoint_def.mpr
  rintro u ⟨du,pu⟩ cu
  have lifted : ∃ v∈(prefixPrimitive P.primitiveMatrix P.W b).ker,
      physicalPrefixRestriction ab v=u :=
    physicalPrefix_coupled_kernel_has_lift P.primitiveMatrix tri P.W ab a0 E into sec full u du cu
  obtain ⟨v,hv,rfl⟩ := lifted
  let r := physicalPrefixRestriction (K := K) (n := d+1) ab
  have h : r v∈K ∙ wA := eq ▸ (Submodule.mem_map_of_mem hv :
    r v∈(prefixPrimitive P.primitiveMatrix P.W b).ker.map r)
  obtain ⟨z,zu⟩ := Submodule.mem_span_singleton.mp h
  have atP := LinearMap.mem_ker.mp pu
  change (r v) p=0 at atP
  rw [← zu,Pi.smul_apply,smul_eq_mul] at atP
  have zero : z=0 := (mul_eq_zero.mp atP).resolve_right live
  rw [← zu,zero,zero_smul]

theorem ResidualBand.first_deficient_early_pivot_zero_coupling_detect
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) a
    let J := PhysicalInterval (d+1) a b
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let A₀ : Matrix J I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let A₁ : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∀ E : (I → K) →ₗ[K] (PhysicalPrefix (d+1) b → K),
    (∀ v, E v∈prefixErrors P.W b) →
    (∀ v∈prefixErrors P.W a, physicalPrefixRestriction ab (E v)=v) →
    let F := E.toMatrix'.submatrix (physicalIntervalInclusion a0) id
    let M := A₀-F*A₁
    let D := prefixPrimitive P.primitiveMatrix P.W a
    let read := (LinearMap.proj p : (I → K) →ₗ[K] K)
    Disjoint (D.ker ⊓ read.ker) (L*M).mulVecLin.ker := by
  exact P.first_deficient_early_pivot_zero_coupling_detect_of_two origin top tri (by omega : 2≤g) near a b ab a0 w hw p

end RKResearch.Certified.Graded.Chronological
