module
public import RKCert.ReviewedNative.Chronological.DualWindowPath
public import RKCert.ReviewedNative.Chronological.RankOnlyAnnihilator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem coordinatePivots_mono {U V : Submodule K (Fin n→K)} (h : U  ≤  V) :
    coordinatePivots U ⊆ coordinatePivots V := by
  have he : (fun i=>(Submodule.inclusion h).dualMap (coordinateReads V i))=coordinateReads U := by
    funext i
    apply LinearMap.ext
    intro z
    rfl
  change pivots (K:=K) (coordinateReads U) ⊆ pivots (K:=K) (coordinateReads V)
  rw [← he]
  exact pivots_map_subset (coordinateReads V) (Submodule.inclusion h).dualMap

theorem coordinatePivots_top : coordinatePivots (⊤ : Submodule K (Fin n→K))=Finset.univ := by
  apply Finset.eq_univ_of_card
  let U : Submodule K (Fin n→K) := ⊤
  have h := @pivots_card K ↥U _ U.addCommGroup U.module n
    (FiniteDimensional.finiteDimensional_submodule U) (coordinateReads U) (coordinateReads_separate U)
  change (coordinatePivots U).card=Fintype.card (Fin n)
  rw [h]
  change finrank K ↥(⊤ : Submodule K (Fin n→K))=_
  rw [finrank_top,Module.finrank_fintype_fun_eq_card]

/-- Cap labels at T+1, where the flag is completed by the full space. -/
def completedFlag (W : ℕ→Submodule K (Fin n→K)) (T i : ℕ) : Submodule K (Fin n→K) :=
  if i  ≤  T then W i else ⊤

theorem completedFlag_mono (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (hW : Monotone W) :
    Monotone (completedFlag W T) := by
  intro i j hij
  by_cases hj : j  ≤  T
  · rw [completedFlag,if_pos (hij.trans hj),completedFlag,if_pos hj]
    exact hW hij
  · rw [show completedFlag W T j=⊤ from if_neg hj]
    exact le_top

theorem completedFlag_pivot_exists (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (i : Fin n) :
    ∃ a,i∈coordinatePivots (completedFlag W T a) := by
  refine ⟨T+1,?_⟩
  rw [completedFlag,if_neg (by omega),coordinatePivots_top]
  exact Finset.mem_univ _

def flagLabel (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (i : Fin n) : ℕ :=
  Nat.find (completedFlag_pivot_exists W T i)

theorem flagLabel_mem (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (i : Fin n) :
    i∈coordinatePivots (completedFlag W T (flagLabel W T i)) :=
  Nat.find_spec (completedFlag_pivot_exists W T i)

theorem flagLabel_le_cap (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (i : Fin n) :
    flagLabel W T i  ≤  T+1 := by
  apply Nat.find_min'
  rw [completedFlag,if_neg (by omega),coordinatePivots_top]
  exact Finset.mem_univ _

theorem flagLabel_le_iff (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (hW : Monotone W)
    (i : Fin n) (a : ℕ) :
    flagLabel W T i  ≤  a ↔ i∈coordinatePivots (completedFlag W T a) := by
  constructor
  · intro h
    exact coordinatePivots_mono (completedFlag_mono W T hW h) (flagLabel_mem W T i)
  · exact Nat.find_min' (completedFlag_pivot_exists W T i)

/-- Pick each pivot column at its first appearance, not at a later
grade; this single unit lower triangular frame is adapted to every flag. -/
def flagBasisMatrix (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j=>(reducedPivotBasis (completedFlag W T (flagLabel W T j))
    ⟨j,flagLabel_mem W T j⟩).val i

theorem flagBasisMatrix_lower (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) :
    (flagBasisMatrix W T).IsLowerTriangular := by
  intro i j hij
  exact reducedPivotBasis_prefix_zero _ ⟨j,flagLabel_mem W T j⟩ i hij

theorem flagBasisMatrix_diag (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (i : Fin n) :
    flagBasisMatrix W T i i=1 := by
  change (reducedPivotBasis _ ⟨i,flagLabel_mem W T i⟩).val i=1
  rw [show i=(⟨i,flagLabel_mem W T i⟩ : coordinatePivots (completedFlag W T (flagLabel W T i))).val from rfl,
    reducedPivotBasis_read]
  simp

theorem flagBasisMatrix_det (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) :
    (flagBasisMatrix W T).det=1 := by
  rw [Matrix.det_of_isLowerTriangular _ (flagBasisMatrix_lower W T)]
  simp [flagBasisMatrix_diag]

theorem flagBasisMatrix_col_mem (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (hW : Monotone W)
    (j : Fin n) (a : ℕ) (ha : flagLabel W T j  ≤  a) :
    (flagBasisMatrix W T).col j∈completedFlag W T a :=
  completedFlag_mono W T hW ha (reducedPivotBasis _ ⟨j,flagLabel_mem W T j⟩).property

set_option maxHeartbeats 1000000 in
theorem flagBasisMatrix_span (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (hW : Monotone W) (a : ℕ) :
    Submodule.span K (Set.range (fun j : coordinatePivots (completedFlag W T a)=>
      (flagBasisMatrix W T).col j.val))=completedFlag W T a := by
  have hle : Submodule.span K (Set.range (fun j : coordinatePivots (completedFlag W T a)=>
      (flagBasisMatrix W T).col j.val))  ≤  completedFlag W T a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact flagBasisMatrix_col_mem W T hW j.val a ((flagLabel_le_iff W T hW j.val a).mpr j.property)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hli : LinearIndependent K (flagBasisMatrix W T).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero (by rw [flagBasisMatrix_det]; exact one_ne_zero)
  have hli' : LinearIndependent K (fun j : coordinatePivots (completedFlag W T a)=>(flagBasisMatrix W T).col j.val) := hli.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli',Fintype.card_coe]
  let U := completedFlag W T a
  exact @pivots_card K ↥U _ U.addCommGroup U.module n
    (FiniteDimensional.finiteDimensional_submodule U) (coordinateReads U) (coordinateReads_separate U)


theorem flagBasisMatrix_unit (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) :
    IsUnit (flagBasisMatrix W T).det := by rw [flagBasisMatrix_det]; exact isUnit_one

theorem flagBasisMatrix_inv_lower (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) :
    ((flagBasisMatrix W T)⁻¹).IsLowerTriangular := by
  letI := Matrix.invertibleOfIsUnitDet (flagBasisMatrix W T) (flagBasisMatrix_unit W T)
  exact Matrix.blockTriangular_inv_of_blockTriangular (flagBasisMatrix_lower W T)

theorem flagBasisMatrix_inv_col (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (j : Fin n) :
    (flagBasisMatrix W T)⁻¹*ᵥ(flagBasisMatrix W T).col j=Pi.single j 1 := by
  rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (flagBasisMatrix_unit W T),
    Matrix.one_mulVec]

/-- The chosen flag chart reads no coefficient before its label
has appeared in the flag. -/
theorem flagBasisMatrix_coord_zero (W : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (hW : Monotone W) (a : ℕ) (z : Fin n→K) (hz : z∈completedFlag W T a)
    (k : Fin n) (hk : a < flagLabel W T k) :
    ((flagBasisMatrix W T)⁻¹*ᵥz) k=0 := by
  let Z := ((LinearMap.proj k).comp (flagBasisMatrix W T)⁻¹.mulVecLin).ker
  have hle : completedFlag W T a ≤ Z := by
    rw [← flagBasisMatrix_span W T hW a]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ((flagBasisMatrix W T)⁻¹*ᵥ(flagBasisMatrix W T).col j.val) k=0
    rw [flagBasisMatrix_inv_col]
    have hne : k≠j.val := by
      intro he
      rw [he] at hk
      exact (not_lt_of_ge ((flagLabel_le_iff W T hW j.val a).mpr j.property)) hk
    simp [Pi.single_apply,hne]
  exact hle hz

/-- Conversely, supported coordinates synthesize a member of the flag. -/
theorem flagBasisMatrix_synthesize (W : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (hW : Monotone W) (a : ℕ) (z : Fin n→K)
    (hz : ∀ k,a < flagLabel W T k→z k=0) :
    flagBasisMatrix W T*ᵥz∈completedFlag W T a := by
  classical
  have hs : flagBasisMatrix W T*ᵥz=∑ j,z j • (flagBasisMatrix W T).col j := by
    funext i
    simp only [Matrix.mulVec, dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [hs]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : flagLabel W T j  ≤  a
  · exact (completedFlag W T a).smul_mem _ (flagBasisMatrix_col_mem W T hW j a hj)
  · rw [hz _ (lt_of_not_ge hj),zero_smul]
    exact Submodule.zero_mem _

theorem flagBasisMatrix_chart_iff (W : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (hW : Monotone W) (a : ℕ) (z : Fin n→K) :
    z∈completedFlag W T a ↔ ∀ j,a < flagLabel W T j→((flagBasisMatrix W T)⁻¹*ᵥz) j=0 := by
  constructor
  · exact flagBasisMatrix_coord_zero W T hW a z
  · intro h
    have he := flagBasisMatrix_synthesize W T hW a ((flagBasisMatrix W T)⁻¹*ᵥz) h
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (flagBasisMatrix_unit W T),Matrix.one_mulVec] at he
    exact he


/-- Suffix defined for integer cut positions, including an empty suffix. -/
def naturalSuffix (a : ℕ) : Submodule K (Fin n→K) where
  carrier := {z | ∀ i : Fin n,i.val < a→z i=0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i hi
    change u i+v i=0
    rw [hu i hi,hv i hi,add_zero]
  smul_mem' c v hv := by
    intro i hi
    change c*v i=0
    rw [hv i hi,mul_zero]

def intervalRead (a b : ℕ) : (Fin n→K)→ₗ[K] (intervalCoordinates a b n→K) :=
  LinearMap.funLeft K K Subtype.val

def intervalInsert (a b : ℕ) : (intervalCoordinates a b n→K)→ₗ[K] (Fin n→K) where
  toFun z i := if h : a ≤ i.val ∧ i.val < b then z ⟨i,h⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : a ≤ i.val ∧ i.val < b <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : a ≤ i.val ∧ i.val < b <;> simp [h]

def sectionSpace (W : Submodule K (Fin n→K)) (a b : ℕ) :
    Submodule K (intervalCoordinates a b n→K) :=
  (W⊓naturalSuffix a).map (intervalRead a b)

theorem naturalSuffix_lower (a : ℕ) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (z : Fin n→K) (hz : z∈naturalSuffix a) :
    B.mulVecLin z∈naturalSuffix a := by
  intro i hi
  change ∑ j,B i j*z j=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < a
  · rw [hz j hj,mul_zero]
  · have hij : i < j := Fin.lt_def.mpr (by omega)
    rw [hB hij,zero_mul]

/-- Restriction to a contiguous cell commutes with a triangular
operator when the input has no earlier support. -/
theorem intervalRead_mulVec (a b : ℕ) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (z : Fin n→K) (hz : z∈naturalSuffix a) :
    intervalRead a b (B*ᵥz)=intervalMatrix a b B*ᵥintervalRead a b z := by
  funext i
  change (∑ j : Fin n,B i.val j*z j)=∑ j : intervalCoordinates a b n,B i.val j.val*z j.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin n=>a ≤ j.val ∧ j.val < b)) (by simp)
    (fun j=>B i.val j*z j)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj
  have hp : ¬(a ≤ j.val ∧ j.val < b) := by simpa using hj
  by_cases hja : j.val < a
  · rw [hz j hja,mul_zero]
  · have hij : i.val < j := Fin.lt_def.mpr (by have := i.property.2; omega)
    rw [hB hij,zero_mul]

theorem intervalRead_insert (a b : ℕ) (z : intervalCoordinates a b n→K) :
    intervalRead a b (intervalInsert a b z)=z := by
  funext i
  change (if h : a ≤ i.val.val ∧ i.val.val < b then z ⟨i.val,h⟩ else 0)=z i
  simp [i.property]

theorem intervalInsert_suffix (a b : ℕ) (z : intervalCoordinates a b n→K) :
    intervalInsert a b z∈naturalSuffix a := by
  intro i hi
  change (if h : a ≤ i.val ∧ i.val < b then z ⟨i,h⟩ else 0)=0
  simp [not_le_of_gt hi]

theorem intervalMatrix_one (a b : ℕ) :
    intervalMatrix a b (1 : Matrix (Fin n) (Fin n) K)=1 :=
  Matrix.submatrix_one _ Subtype.val_injective

theorem intervalFlagBasis_mul_inverse (W : ℕ→Submodule K (Fin n→K)) (T a b : ℕ) :
    intervalMatrix a b (flagBasisMatrix W T)*intervalMatrix a b ((flagBasisMatrix W T)⁻¹)=1 := by
  rw [← intervalMatrix_mul a b _ _ (flagBasisMatrix_lower W T) (flagBasisMatrix_inv_lower W T),
    Matrix.mul_nonsing_inv _ (flagBasisMatrix_unit W T),intervalMatrix_one]

/-- The diagonal cell blocks of the global flag basis and inverse
are the actual flag chart on that physical section. -/
theorem sectionFlagBasis_chart_iff (W : ℕ→Submodule K (Fin n→K)) (T a b g : ℕ)
    (hW : Monotone W) (z : intervalCoordinates a b n→K) :
    z∈sectionSpace (completedFlag W T g) a b ↔
      ∀ j : intervalCoordinates a b n,g < flagLabel W T j.val→
        (intervalMatrix a b ((flagBasisMatrix W T)⁻¹)*ᵥz) j=0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩ j hj
    rw [← intervalRead_mulVec a b _ (flagBasisMatrix_inv_lower W T) w hw.2]
    exact flagBasisMatrix_coord_zero W T hW g w hw.1 j.val hj
  · intro h
    let y := intervalMatrix a b ((flagBasisMatrix W T)⁻¹)*ᵥz
    let v := intervalInsert a b y
    have hv : ∀ j,g < flagLabel W T j→v j=0 := by
      intro j hj
      change (if hj' : a ≤ j.val ∧ j.val < b then y ⟨j,hj'⟩ else 0)=0
      split
      · rename_i hmem
        exact h ⟨j,hmem⟩ hj
      · rfl
    refine ⟨flagBasisMatrix W T*ᵥv,⟨flagBasisMatrix_synthesize W T hW g v hv,
      naturalSuffix_lower a _ (flagBasisMatrix_lower W T) v (intervalInsert_suffix a b y)⟩,?_⟩
    rw [intervalRead_mulVec a b _ (flagBasisMatrix_lower W T) v (intervalInsert_suffix a b y),
      show intervalRead a b v=y from intervalRead_insert a b y]
    dsimp [y]
    rw [Matrix.mulVec_mulVec,intervalFlagBasis_mul_inverse,Matrix.one_mulVec]

end
end RKResearch.Certified.Graded.Chronological
