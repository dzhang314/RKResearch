module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingErrorDimensions
public import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The equal-error preceding allocation is already a full block -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

/-- In the equal-error preceding block the physical primitive row
image is the exact projected plateau graph plus the earlier prefix.
The earlier-graph-plus-annihilator decomposition is kept explicitly. -/
theorem ResidualBand.first_deficient_preceding_row_image_of_equal_errors_of_two
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a) = finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let y : J → K := fun i => P.x i.val
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let U := (rowGraph T 0 b ⊔ rowPrefix K (d+1) a).map ρ
    a≤b ∧ rowGraph T 0 b ≤ rowGraph T 0 a ⊔ Y ∧
      B.vecMulLinear.ker=U ∧ LinearMap.range B.vecMulLinear=U ∧ finrank K U=g-1 ∧
      ∀ v, B.vecMulLinear (y*v)=y*B.vecMulLinear v := by
  classical
  intro T C Y e ha hb short equal J y B ρ U
  have lg : 2≤g := large
  let h := P.anchored_rows (e := 0) tri origin top
  obtain ⟨_,qa,qb,ingress,_,_,_,_,_,_,_,_⟩ := h.first_deficient lg near short
  change rowKappa T C 0 (e (g-2)+1)=(g-1)*(g-1) at qa
  change rowKappa T C 0 (e (g-1))=g*g-1 at qb
  change rowIngress T 0 (e (g-2)+1) (e (g-1))=g-1 at ingress
  rw [← ha] at qa
  rw [← hb] at qb
  rw [← ha,← hb] at ingress
  obtain ⟨_,_,_,_,_,size⟩ := P.first_deficient_preceding_error_dimensions_of_two origin top tri large near short
  change e (g-1)=(e (g-2)+1)+2*(g-1)+
    (finrank K (prefixErrors P.W (e (g-1)))-finrank K (prefixErrors P.W (e (g-2)+1))) at size
  rw [← ha,← hb,equal,Nat.sub_self,add_zero] at size
  have beforeLevel : g-2<2*g := by omega
  have present : e (g-2)<e (g-2+1) := (h.weak_two_slack beforeLevel near).1
  have ⟨la,lb,_,_,_,_,_⟩ := h.weak_block present
  change rowLevel T Y 0 (e (g-2)+1)=g-2+1 at la
  change rowLevel T Y 0 (e (g-2+1))=g-2+1 at lb
  have ge : g-2+1=g-1 := by omega
  rw [ge] at la lb
  rw [← ha] at la
  rw [← hb] at lb
  have flat : rowLevel T Y 0 a=rowLevel T Y 0 b := la.trans lb.symm
  have start : 0<a := by rw [ha]; exact Nat.succ_pos _
  have ad : a≤b := by rw [size]; exact Nat.le_add_right _ _
  have endCut : b≤d+1 := by rw [hb]; exact rowEnd_le _
  have sq : (g-1)*(g-1)+2*(g-1)+1=g*g := by
    calc
      _ = ((g-1)+1)*((g-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  have dense : rowKappa T C 0 b=rowKappa T C 0 a+2*(g-1) := by
    rw [qa,qb,← sq,Nat.add_sub_cancel]
  have topDim : finrank K (⊤ : Submodule K (J → K))=2*(g-1) := by
    have card : Fintype.card J=b-a := physical_block_card ad endCut
    rw [finrank_top,finrank_fintype_fun_eq_card,card,size,Nat.add_sub_cancel_left]
  obtain ⟨_,img,kernel,dim,comm⟩ := AnchoredRows.full_block_in_carrier P.x T P.primitiveMatrix
    h tri start ad endCut flat dense ingress.le ⊤ le_top le_top topDim
  rw [Submodule.map_top] at img
  rw [top_inf_eq] at kernel
  refine ⟨ad,(h.plateau start ad endCut flat).1,kernel,img,dim,fun v => ?_⟩
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (comm (show v∈(⊤ : Submodule K (J → K)) from Submodule.mem_top)))

theorem ResidualBand.first_deficient_preceding_row_image_of_equal_errors
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a) = finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let y : J → K := fun i => P.x i.val
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let U := (rowGraph T 0 b ⊔ rowPrefix K (d+1) a).map ρ
    a≤b ∧ rowGraph T 0 b ≤ rowGraph T 0 a ⊔ Y ∧
      B.vecMulLinear.ker=U ∧ LinearMap.range B.vecMulLinear=U ∧ finrank K U=g-1 ∧
      ∀ v, B.vecMulLinear (y*v)=y*B.vecMulLinear v := by
  exact P.first_deficient_preceding_row_image_of_equal_errors_of_two origin top tri (by omega : 2≤g) near a b

/-- When the error count is unchanged across the actual preceding
plateau, its literal block already has the full clock-commuting
primitive structure. Only the differing-error allocation needs
quotient shortening of the block itself. -/
theorem ResidualBand.first_deficient_preceding_full_of_equal_errors_of_two
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a) = finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let y : J → K := fun i => P.x i.val
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    B.mulVecLin.ker=LinearMap.range B.mulVecLin ∧ finrank K B.mulVecLin.ker=g-1 ∧
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v := by
  intro T C Y e ha hb short equal J y B
  obtain ⟨_,_,kernel,img,dim,clock⟩ :=
    P.first_deficient_preceding_row_image_of_equal_errors_of_two origin top tri large near a b ha hb short equal
  exact full_block_columns B y ⟨kernel.trans img.symm,kernel ▸ dim,clock⟩

theorem ResidualBand.first_deficient_preceding_full_of_equal_errors
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a) = finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let y : J → K := fun i => P.x i.val
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    B.mulVecLin.ker=LinearMap.range B.mulVecLin ∧ finrank K B.mulVecLin.ker=g-1 ∧
      ∀ v, B.mulVecLin (y*v)=y*B.mulVecLin v := by
  exact P.first_deficient_preceding_full_of_equal_errors_of_two origin top tri (by omega : 2≤g) near a b

end RKResearch.Certified.Graded.Chronological
