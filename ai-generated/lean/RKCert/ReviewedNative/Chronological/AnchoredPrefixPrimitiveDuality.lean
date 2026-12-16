module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixErrorWidth
import Lean.Elab.Tactic.Omega

public section

/-! # Exact physical primitive kernels from the anchored row graph -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {d g c : ℕ}

/-- A physical primitive followed by quotienting the errors has
kernel equal to the annihilator of the primitive image of the
error-annihilating source rows. -/
private theorem primitive_kernel_duality {I : Type*} [Fintype I]
    (M : Matrix I I K) (W : Submodule K (I → K)) :
    (W.mkQ.comp M.mulVecLin).ker=annih ((annih W).map M.vecMulLinear) := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hv
    apply mem_annih.mpr
    rintro _ ⟨r,hr,rfl⟩
    rw [row_apply,dotProduct_comm,Matrix.vecMulLinear_apply,← Matrix.dotProduct_mulVec,
      ← Matrix.mulVecLin_apply,← row_apply]
    exact mem_annih.mp hr _ hv
  · intro hv
    have a : M.mulVecLin v∈annih (annih W) := by
      apply mem_annih.mpr
      intro r hr
      have e := mem_annih.mp hv _ (Submodule.mem_map_of_mem hr :
        M.vecMulLinear r∈(annih W).map M.vecMulLinear)
      rw [row_apply,dotProduct_comm,Matrix.vecMulLinear_apply,← Matrix.dotProduct_mulVec,
        ← Matrix.mulVecLin_apply,← row_apply] at e
      rw [row_apply,dotProduct_comm,← row_apply]
      exact e
    rwa [annih_annih] at a

/-- At every positive physical cut the retained anchored graph is
the exact dual read of the original primitive modulo prefix errors.
This uses the literal physical primitive, not a chosen shortened
matrix or a rank lower bound. -/
theorem ResidualBand.anchored_prefix_primitive_duality (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (last : c≤d+1) :
    let I := PhysicalPrefix (d+1) c
    let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let A := rowGraph T 0 c ⊓ C
    let Q := prefixPrimitive P.primitiveMatrix P.W c
    Q.ker=annih (A.map ρ) ∧
      finrank K Q.ker=finrank K (prefixErrors P.W c) ∧ Function.Surjective Q := by
  classical
  intro I ρ T C A Q
  let U := rowPrefix K (d+1) c ⊓ annih P.primitiveSpace
  let W := prefixErrors P.W c
  let M : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let h := P.anchored_rows (e := 0) tri origin top
  have src : U.map ρ=annih W := (P.anchored_prefix_source_duality origin top tri start).1
  have image : A=U.map P.primitiveMatrix.vecMulLinear := h.image c
  have localRead : A.map ρ=(annih W).map M.vecMulLinear := by
    rw [image,← src]
    apply le_antisymm
    · rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
      exact ⟨ρ r,⟨r,hr,rfl⟩,(physical_row_local P.primitiveMatrix tri r hr.1).symm⟩
    · rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
      exact ⟨_,⟨r,hr,rfl⟩,physical_row_local P.primitiveMatrix tri r hr.1⟩
  have kernel : Q.ker=annih (A.map ρ) :=
    (primitive_kernel_duality M W).trans (congrArg annih localRead).symm
  have inj : Function.Injective (ρ.domRestrict A) := by
    intro u v eq
    apply Subtype.ext
    exact physical_restrict_injective (show A≤C from inf_le_right)
      (show A≤rowPrefix K (d+1) c from inf_le_left.trans inf_le_left)
      h.anchor u.property v.property eq
  have rank : finrank K (A.map ρ)=rowKappa T C 0 c := by
    have dim := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict] at dim
  have paid : rowKappa T C 0 c+finrank K W=c-1 :=
    P.anchored_prefix_error_width origin top tri start last
  have card : Fintype.card I=c-1 := physical_block_card start last
  have co := finrank_annih (A.map ρ)
  rw [rank,card,← kernel] at co
  have size : finrank K Q.ker=finrank K W := Nat.add_left_cancel (co.trans paid.symm)
  have qt := W.finrank_quotient_add_finrank
  have rk := Q.finrank_range_add_finrank_ker
  rw [size] at rk
  refine ⟨kernel,size,LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top ?_)⟩
  rw [finrank_top]
  exact (Nat.add_right_cancel (qt.trans rk.symm)).le

/-- A primitive-invisible actual error lies in the whole-prefix
primitive kernel at a covered cut. In particular the primitive
takes its literal physical restriction back into the errors. -/
theorem ResidualBand.anchored_prefix_primitive_of_invisible
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (last : c≤d+1)
    (w : Fin (d+1) → K) (hw : w∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let I := PhysicalPrefix (d+1) c
    let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
    w∈annih (rowGraph T 0 c) → ρ w ∈ (prefixPrimitive P.primitiveMatrix P.W c).ker := by
  intro T I ρ invisible
  rw [(P.anchored_prefix_primitive_duality origin top tri start last).1]
  apply mem_annih.mpr
  rintro _ ⟨l,hl,rfl⟩
  have e := mem_annih.mp invisible l hl.1
  have w₀ (i : Fin (d+1)) (eq : i.val=0) : w i=0 := by
    rw [show i=0 from Fin.ext eq]
    exact origin w hw
  rw [row_apply,dotProduct_comm,← row_apply]
  change row (fun i : PhysicalPrefix (d+1) c => l i.val) (fun i => w i.val)=0
  rw [← prefix_pairing_omit_origin l w hl.1.1 w₀,row_apply,dotProduct_comm,← row_apply]
  exact e

end RKResearch.Certified.Graded.Chronological
