module

public import RKCert.ReviewedNative.Chronological.AnchoredFullBlock
public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingErrorDimensions
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Shortening the actual preceding primitive by its invisible error -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {n d g a b : ℕ}

private theorem interval_pair (u w : Fin n → K)
    (sup : u∈rowPrefix K n b) (head : ∀ i, i.val<a → w i=0) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < b}
    row u w = row (fun i : J => u i.val) (fun i : J => w i.val) := by
  classical
  intro J
  rw [row_apply,row_apply]
  change (∑ i, u i*w i)=∑ i : J, u i.val*w i.val
  have off : (∑ i : {i : Fin n // ¬(a ≤ i.val ∧ i.val < b)}, u i.val*w i.val)=0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i.val.val<a
    · rw [head _ h,mul_zero]
    · rw [mem_rowPrefix.mp sup _ (fun z => i.property ⟨le_of_not_gt h,z⟩),zero_mul]
  have sum := Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => a ≤ i.val ∧ i.val < b)
    (fun i => u i*w i)
  rw [off,add_zero] at sum
  exact sum.symm

/-- For a row supported through the interval end, pairing with
a column vanishing on the earlier prefix uses only the block. -/
theorem physical_interval_pair {a b : ℕ} (u w : Fin n → K)
    (supported : u∈rowPrefix K n b) (head : ∀ i, i.val<a → w i=0) :
    let J := {i : Fin n // a ≤ i.val ∧ i.val < b}
    row u w = row (fun i : J => u i.val) (fun i : J => w i.val) :=
  interval_pair u w supported head

private theorem transport_source (P : ResidualBand K d g) (j : ℕ)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    rowGraph T 0 j≤C → (rowGraph T 0 j).map T≤R := by
  intro T R C cover
  have image := (P.anchored_rows (e := 0) tri origin top).image j
  change rowGraph T 0 j ⊓ C =
    (rowPrefix K (d+1) j ⊓ R).map P.primitiveMatrix.vecMulLinear at image
  rw [inf_eq_left.mpr cover] at image
  have pull (r : Fin (d+1) → K) (hr : r∈R) : T (P.primitiveMatrix.vecMulLinear r)=r := by
    funext i
    have h := mem_annih.mp hr _ (P.bandPrimitive_mem (Pi.single i 1))
    rw [row_apply,dotProduct_sub,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,dotProduct_single_one,
      dotProduct_single_one,sub_eq_zero] at h
    exact h.symm
  rintro _ ⟨l,hl,rfl⟩
  rw [image] at hl
  obtain ⟨r,hr,rfl⟩ := hl
  rw [pull _ hr.2]
  exact hr.2

/-- The paid preceding interval with one extra visible error
shortens to the same full structure using only local cut data. -/
theorem ResidualBand.preceding_shortening_rows_of_paid_width
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (start : 0<a) (ab : a≤b) (last : b≤d+1) (w : Fin (d+1) → K) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    rowLevel T Y 0 a=rowLevel T Y 0 b →
    b=a+2*(g-1)+1 →
    rowKappa T C 0 b=rowKappa T C 0 a+2*(g-1) →
    rowIngress T 0 a b≤g-1 → rowGraph T 0 b≤C →
    w∈P.W → w∈annih (rowGraph T 0 b) → (∀ i, i.val<a → w i=0) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => P.x j.val
    let M : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let D := M.vecMulLinear
    let X := LinearMap.mulLeft K y
    let H := annih (K ∙ ρ w)
    ρ w≠0 →
      H ≤ H.comap X ∧ H.map D = H ⊓ D.ker ∧
      finrank K (H ⊓ D.ker : Submodule K (J → K)) = g-1 ∧
      finrank K H = 2*(g-1) ∧ H ≤ (D.comp X-X.comp D).ker := by
  classical
  intro T R C Y flat width' dense quota cover wW invisible head J ρ y M D X H nonzero
  let h := P.anchored_rows (e := 0) tri origin top
  have hDim := finrank_annih (K ∙ ρ w)
  change finrank K (K ∙ ρ w)+finrank K H=Fintype.card J at hDim
  have card : Fintype.card J=b-a := physical_block_card ab last
  rw [finrank_span_singleton nonzero,card,width',Nat.add_assoc,Nat.add_sub_cancel_left] at hDim
  have exactDim : finrank K H=2*(g-1) := by omega
  have put (v : Fin (d+1) → K) (hv : v∈rowPrefix K (d+1) b) (zero : row v w=0) :
      ρ v∈H := by
    apply mem_annih.mpr
    intro z hz
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have val : row v w=row (ρ v) (ρ w) := interval_pair v w hv head
    rw [map_smul,← val,zero,smul_zero]
  have left : (rowPrefix K (d+1) a).map ρ ≤ H := by
    rintro _ ⟨p,hp,rfl⟩
    have zero : ρ p=0 := funext fun j =>
      mem_rowPrefix.mp hp j.val (not_lt.mpr j.property.1)
    rw [zero]
    exact H.zero_mem
  have graph : (rowGraph T 0 b).map ρ ≤ H := by
    rintro _ ⟨l,hl,rfl⟩
    apply put l hl.1
    rw [row_apply,dotProduct_comm,← row_apply]
    exact mem_annih.mp invisible l hl
  have source := transport_source P b origin top tri cover
  have transport : ((rowGraph T 0 b).map T).map ρ ≤ H := by
    rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
    have hlT : T l∈rowPrefix K (d+1) b := hl.2
    exact put _ hlT (mem_annih.mp (source ⟨l,hl,rfl⟩) w (Submodule.mem_sup_left wW))
  have layers : (rowGraph T 0 b ⊔ rowPrefix K (d+1) a).map ρ ≤ H := by
    rw [Submodule.map_sup]
    exact sup_le graph left
  have scope : (rowPrefix K (d+1) a ⊔ (rowGraph T 0 b).map T).map ρ ≤ H := by
    rw [Submodule.map_sup]
    exact sup_le left transport
  have paid := AnchoredRows.full_block_in_carrier P.x T P.primitiveMatrix h tri
    start ab last flat dense quota H layers scope exactDim
  obtain ⟨stable,img,kernel,size,comm⟩ := paid
  exact ⟨stable,img.trans kernel.symm,kernel ▸ size,exactDim,comm⟩

/-- In the one-extra-row allocation, the actual preceding block
restricts to full commuting square-zero arrows on the annihilator
of the error supported in that block. Invariance of the carrier is
a conclusion, not a prerequisite of shortening. -/
theorem ResidualBand.first_deficient_preceding_shortening_rows_at_terminal_cut
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a b : ℕ) (w : Fin (d+1) → K) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈P.W → w∈annih (rowGraph T 0 b) → (∀ i, i.val<a → w i=0) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => P.x j.val
    let M : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let D := M.vecMulLinear
    let X := LinearMap.mulLeft K y
    let H := annih (K ∙ ρ w)
    ρ w≠0 →
      H ≤ H.comap X ∧ H.map D = H ⊓ D.ker ∧
      finrank K (H ⊓ D.ker : Submodule K (J → K)) = g-1 ∧
      finrank K H = 2*(g-1) ∧ H ≤ (D.comp X-X.comp D).ker := by
  classical
  intro T R C Y e ha hb short cut skew wW invisible head J ρ y M D X H nonzero
  have lg : 2≤g := by omega
  let h := P.anchored_rows (e := 0) tri origin top
  have endRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  obtain ⟨preceding,_,_,_,qa,qb,ingress,cover,_,_,_,_,_,_,_⟩ :=
    h.first_deficient_cuts_of_terminal_rank lg endRank short
  change rowKappa T C 0 (e (g-2)+1)=(g-1)*(g-1) at qa
  change rowKappa T C 0 (e (g-1))=g*g-1 at qb
  change rowIngress T 0 (e (g-2)+1) (e (g-1))=g-1 at ingress
  change rowGraph T 0 (e (g-1))≤C at cover
  rw [← ha] at qa
  rw [← hb] at qb cover
  rw [← ha,← hb] at ingress
  obtain ⟨low,_,high,_,_,width⟩ :=
    P.first_deficient_preceding_error_dimensions_at_terminal_cut origin top tri large short cut
  change g-1≤finrank K (prefixErrors P.W (e (g-2)+1)) at low
  change finrank K (prefixErrors P.W (e (g-1)))≤g at high
  change e (g-1)=(e (g-2)+1)+2*(g-1)+
    (finrank K (prefixErrors P.W (e (g-1)))-finrank K (prefixErrors P.W (e (g-2)+1))) at width
  rw [← ha] at low
  rw [← hb] at high
  rw [← ha,← hb] at width
  have width' : b=a+2*(g-1)+1 := by omega
  have present : e (g-2)<e (g-2+1) := by
    rw [show g-2+1=g-1 by omega]
    exact preceding
  have ⟨la,lb,_,_,_,_,_⟩ := h.weak_block present
  change rowLevel T Y 0 (e (g-2)+1)=g-2+1 at la
  change rowLevel T Y 0 (e (g-2+1))=g-2+1 at lb
  rw [show g-2+1=g-1 by omega] at la lb
  rw [← ha] at la
  rw [← hb] at lb
  have flat : rowLevel T Y 0 a=rowLevel T Y 0 b := la.trans lb.symm
  have start : 0<a := by rw [ha]; exact Nat.succ_pos _
  have ab : a≤b := by omega
  have last : b≤d+1 := by rw [hb]; exact rowEnd_le _
  have square : (g-1)*(g-1)+2*(g-1)+1=g*g := by
    calc
      _ = ((g-1)+1)*((g-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  have dense : rowKappa T C 0 b=rowKappa T C 0 a+2*(g-1) := by
    rw [qa,qb,← square,Nat.add_sub_cancel]
  exact P.preceding_shortening_rows_of_paid_width origin top tri start ab last w
    flat width' dense ingress.le cover wW invisible head nonzero

/-- In the one-extra-row allocation, the actual preceding block
restricts to full commuting square-zero arrows on the annihilator
of the error supported in that block. Invariance of the carrier is
a conclusion, not a prerequisite of shortening. -/
theorem ResidualBand.first_deficient_preceding_shortening_rows_of_two
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) (w : Fin (d+1) → K) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈P.W → w∈annih (rowGraph T 0 b) → (∀ i, i.val<a → w i=0) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => P.x j.val
    let M : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let D := M.vecMulLinear
    let X := LinearMap.mulLeft K y
    let H := annih (K ∙ ρ w)
    ρ w≠0 →
      H ≤ H.comap X ∧ H.map D = H ⊓ D.ker ∧
      finrank K (H ⊓ D.ker : Submodule K (J → K)) = g-1 ∧
      finrank K H = 2*(g-1) ∧ H ≤ (D.comp X-X.comp D).ker := by
  intro T R C Y e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_preceding_shortening_rows_at_terminal_cut origin top tri large a b w
    ha hb short cut

theorem ResidualBand.first_deficient_preceding_shortening_rows
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) (w : Fin (d+1) → K) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈P.W → w∈annih (rowGraph T 0 b) → (∀ i, i.val<a → w i=0) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => P.x j.val
    let M : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let D := M.vecMulLinear
    let X := LinearMap.mulLeft K y
    let H := annih (K ∙ ρ w)
    ρ w≠0 →
      H ≤ H.comap X ∧ H.map D = H ⊓ D.ker ∧
      finrank K (H ⊓ D.ker : Submodule K (J → K)) = g-1 ∧
      finrank K H = 2*(g-1) ∧ H ≤ (D.comp X-X.comp D).ker := by
  exact P.first_deficient_preceding_shortening_rows_of_two origin top tri (by omega : 2≤g) near a b w

end RKResearch.Certified.Graded.Chronological
