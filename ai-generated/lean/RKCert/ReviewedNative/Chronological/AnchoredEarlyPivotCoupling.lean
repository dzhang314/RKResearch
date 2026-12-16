module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingPrimitiveHeadLine
public import RKCert.ReviewedNative.Chronological.AnchoredBlockCoupling
import Lean.Elab.Tactic.Omega

public section

/-! # The actual corrected coupling detects the pivot-zero head -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

/-- A full preceding block and its invisible head line detect
the kernel of the primitive coupling on the kept head. -/
theorem early_pivot_zero_coupling_detect_of_head_line
    {K : Type*} [Field K] {n a b : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (W : Submodule K (Fin n → K)) (ab : a≤b) (a0 : 0<a)
    (p : PhysicalPrefix n a) (wA : PhysicalPrefix n a → K) (live : wA p≠0) :
    let I := PhysicalPrefix (n) a
    let J := PhysicalInterval (n) a b
    let L : Matrix J J K := M.submatrix Subtype.val Subtype.val
    let A₀ : Matrix J I K := M.submatrix Subtype.val Subtype.val
    let A₁ : Matrix I I K := M.submatrix Subtype.val Subtype.val
    let R := physicalPrefixRestriction (K := K) (n := n) ab
    (prefixPrimitive M W b).ker.map R=K ∙ wA →
    L.mulVecLin.ker=LinearMap.range L.mulVecLin →
    ∀ E : (I → K) →ₗ[K] (PhysicalPrefix (n) b → K),
    (∀ v, E v∈prefixErrors W b) →
    (∀ v∈prefixErrors W a, physicalPrefixRestriction ab (E v)=v) →
    let F := E.toMatrix'.submatrix (physicalIntervalInclusion a0) id
    let coupling := A₀-F*A₁
    let D := prefixPrimitive M W a
    let read := (LinearMap.proj p : (I → K) →ₗ[K] K)
    Disjoint (D.ker ⊓ read.ker) (L*coupling).mulVecLin.ker := by
  intro I J L A₀ A₁ R eq full E into sec F coupling D read
  apply Submodule.disjoint_def.mpr
  rintro u ⟨du,pu⟩ cu
  have lifted : ∃ v∈(prefixPrimitive M W b).ker,
      physicalPrefixRestriction ab v=u :=
    physicalPrefix_coupled_kernel_has_lift M tri W ab a0 E into sec full u du cu
  obtain ⟨v,hv,rfl⟩ := lifted
  have h : R v∈K ∙ wA := eq ▸ (Submodule.mem_map_of_mem hv :
    R v∈(prefixPrimitive M W b).ker.map R)
  obtain ⟨z,zu⟩ := Submodule.mem_span_singleton.mp h
  have atP := LinearMap.mem_ker.mp pu
  change (R v) p=0 at atP
  rw [← zu,Pi.smul_apply,smul_eq_mul] at atP
  have zero : z=0 := (mul_eq_zero.mp atP).resolve_right live
  rw [← zu,zero,zero_smul]

/-- The kept early head has no unobserved primitive coupling on the actual paid equal-error block. -/
theorem ResidualBand.first_deficient_early_pivot_zero_coupling_detect_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) a) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g → e (g+1)=g*g+5*g →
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
  intro T C e ha hb short cut rankA rankB invis live I J L A₀ A₁ E into sec F M D read
  let wA : I → K := fun i => w i.val
  have nw : wA≠0 := fun eq => live (congrFun eq p)
  have eq := P.first_deficient_preceding_primitive_head_line_at_terminal_cut origin top tri large a b ab w hw
    ha hb short cut rankA rankB invis nw
  obtain ⟨full,_,_⟩ := P.first_deficient_preceding_full_of_equal_errors_at_terminal_cut origin top tri large a b
    ha hb short cut (rankA.trans rankB.symm)
  exact early_pivot_zero_coupling_detect_of_head_line P.primitiveMatrix tri P.W ab a0 p wA live
    eq full E into sec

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
  intro T C e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_early_pivot_zero_coupling_detect_at_terminal_cut origin top tri large a b ab a0 w hw p ha hb short cut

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
