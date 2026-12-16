module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingFull
public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingShortening

public section

/-! # The early-pivot clock correction is killed by the literal block -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

/-- The early clock correction lies in the literal preceding
kernel whenever that block has its paid plateau row image. -/
theorem ResidualBand.early_pivot_correction_kernel_of_row_image
    {K : Type*} [Field K] {d g a b : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (ab : a≤b)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    rowGraph T 0 b≤rowGraph T 0 a ⊔ Y →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let δ : Fin (d+1) → K := P.x*w-wX
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    LinearMap.range B.vecMulLinear=(rowGraph T 0 b ⊔ rowPrefix K (d+1) a).map ρ →
    (∀ i, i.val<a → δ i=0) ∧
      (fun j : J => δ j.val)∈B.mulVecLin.ker := by
  classical
  intro T C Y flat invisible clockLift J δ B ρ image
  let A := rowPrefix K (d+1) a
  let L := rowGraph T 0 b
  let V := (L ⊔ A).map ρ
  let h := P.anchored_rows (e := 0) tri origin top
  have head (i : Fin (d+1)) (hi : i.val<a) : δ i=0 := by
    change P.x i*w i-wX i=0
    by_cases z : i=0
    · rw [z,origin _ hw,origin _ hwX,mul_zero,sub_zero]
    · exact sub_eq_zero.mpr (clockLift ⟨i,Nat.pos_of_ne_zero (fun h => z (Fin.ext h)),hi⟩)
  have readHead (u : Fin (d+1) → K) (hu : u∈A) : row u δ=0 := by
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hit : i.val<a
    · rw [head i hit,mul_zero]
    · rw [mem_rowPrefix.mp hu i hit,zero_mul]
  have stable (c : ℕ) (u : Fin (d+1) → K) (hu : u∈rowPrefix K (d+1) c) :
      P.x*u∈rowPrefix K (d+1) c :=
    mem_rowPrefix.mpr fun i hi => by rw [Pi.mul_apply,mem_rowPrefix.mp hu i hi,mul_zero]
  have readActual (u : Fin (d+1) → K) (hu : u∈L) (uy : u∈Y) : row u δ=0 := by
    have step : P.x*u∈L := by
      refine ⟨stable b u hu.1,?_⟩
      change T (P.x*u)∈rowPrefix K (d+1) b
      rw [h.clock u uy]
      exact (rowPrefix K (d+1) b).sub_mem (stable b (T u) hu.2) hu.1
    have zero : row (P.x*u) w=0 := by
      rw [row_apply,dotProduct_comm,← row_apply]
      exact mem_annih.mp invisible _ step
    change row u (P.x*w-wX)=0
    rw [map_sub]
    change row u (diag P.x w)-row u wX=0
    have q : row (diag P.x u) w=0 := zero
    rw [← row_diag P.x u w,q,mem_annih.mp uy.2 wX hwX,sub_zero]
  have readGraph (u : Fin (d+1) → K) (hu : u∈L) : row u δ=0 := by
    obtain ⟨p,hp,z,hz,rfl⟩ := Submodule.mem_sup.mp (flat hu)
    have zL : z∈L := (L.add_mem_iff_right (rowGraph_mono ab hp)).mp hu
    rw [row_apply,add_dotProduct,← row_apply,← row_apply,readHead p hp.1,readActual z zL hz,add_zero]
  have readBlock (r : J → K) (hr : r∈V) : row r (ρ δ)=0 := by
    obtain ⟨u,hu,rfl⟩ := hr
    have supp : u∈rowPrefix K (d+1) b :=
      (sup_le (show L≤rowPrefix K (d+1) b from inf_le_left) (rowPrefix_mono ab)) hu
    have pair : row u δ=row (ρ u) (ρ δ) := physical_interval_pair u δ supp head
    rw [← pair]
    obtain ⟨p,hp,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    rw [row_apply,add_dotProduct,← row_apply,← row_apply,readGraph p hp,readHead z hz,add_zero]
  refine ⟨head,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change B.mulVecLin (ρ δ) j=0
  have hrow : B.vecMulLinear (Pi.single j 1)∈V :=
    image.le (LinearMap.mem_range_self B.vecMulLinear _)
  have z := readBlock _ hrow
  rwa [row_apply,Matrix.vecMulLinear_apply,← Matrix.dotProduct_mulVec,
    ← Matrix.mulVecLin_apply,single_dotProduct,one_mul] at z

/-- The genuine lifted early clock error has supported primitive-kernel correction at the paid terminal cut. -/
theorem ResidualBand.first_deficient_early_pivot_correction_kernel_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a b : ℕ)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)=finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let δ : Fin (d+1) → K := P.x*w-wX
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    (∀ i, i.val<a → δ i=0) ∧
      (fun j : J => δ j.val)∈B.mulVecLin.ker := by
  intro T C Y e ha hb short cut equal invisible clockLift
  obtain ⟨ab,flat,_,image,_,_⟩ :=
    P.first_deficient_preceding_row_image_of_equal_errors_at_terminal_cut origin top tri large a b ha hb short cut equal
  exact P.early_pivot_correction_kernel_of_row_image origin top tri ab w wX hw hwX flat
    invisible clockLift image

/-- In the equal-error preceding interval, a clock lift of the
invisible error's head read leaves a correction supported after that
head. The literal preceding-block primitive kills that correction.
The head clock lift is explicit, not inferred from the local flag. -/
theorem ResidualBand.first_deficient_early_pivot_correction_kernel_of_two
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)=finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let δ : Fin (d+1) → K := P.x*w-wX
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    (∀ i, i.val<a → δ i=0) ∧
      (fun j : J => δ j.val)∈B.mulVecLin.ker := by
  intro T C Y e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_early_pivot_correction_kernel_at_terminal_cut origin top tri large a b w wX hw hwX ha hb short cut

theorem ResidualBand.first_deficient_early_pivot_correction_kernel
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ)
    (w wX : Fin (d+1) → K) (hw : w∈P.W) (hwX : wX∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)=finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, P.x i.val*w i.val=wX i.val) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let δ : Fin (d+1) → K := P.x*w-wX
    let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    (∀ i, i.val<a → δ i=0) ∧
      (fun j : J => δ j.val)∈B.mulVecLin.ker := by
  exact P.first_deficient_early_pivot_correction_kernel_of_two origin top tri (by omega : 2≤g) near a b w wX hw hwX

end RKResearch.Certified.Graded.Chronological
