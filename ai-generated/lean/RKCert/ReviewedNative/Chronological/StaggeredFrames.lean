module
public import RKCert.ReviewedNative.Chronological.CellDirectSum

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n c : ℕ}

theorem intervalFlagBasis_inverse_mul (W : ℕ→Submodule K (Fin n→K)) (T a b : ℕ) :
    intervalMatrix a b ((flagBasisMatrix W T)⁻¹)*intervalMatrix a b (flagBasisMatrix W T)=1 := by
  rw [← intervalMatrix_mul a b _ _ (flagBasisMatrix_inv_lower W T) (flagBasisMatrix_lower W T),
    Matrix.nonsing_inv_mul _ (flagBasisMatrix_unit W T),intervalMatrix_one]

def flagChartEquiv (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) : (Fin n→K)≃ₗ[K](Fin n→K) :=
  { (flagBasisMatrix W T).mulVecLin with
    invFun := (flagBasisMatrix W T)⁻¹.mulVecLin
    left_inv := by intro z; change (flagBasisMatrix W T)⁻¹*ᵥ(flagBasisMatrix W T*ᵥz)=z
                   rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (flagBasisMatrix_unit W T),Matrix.one_mulVec]
    right_inv := by intro z; change flagBasisMatrix W T*ᵥ((flagBasisMatrix W T)⁻¹*ᵥz)=z
                    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (flagBasisMatrix_unit W T),Matrix.one_mulVec] }

def cellChartEquiv (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K)) (T : ℕ) (k : Fin c) :
    (P.Indices k→K)≃ₗ[K](P.Indices k→K) :=
  { (intervalMatrix (P.lo k) (P.hi k) (flagBasisMatrix W T)).mulVecLin with
    invFun := (intervalMatrix (P.lo k) (P.hi k) ((flagBasisMatrix W T)⁻¹)).mulVecLin
    left_inv := by
      intro z
      change intervalMatrix (P.lo k) (P.hi k) ((flagBasisMatrix W T)⁻¹)*ᵥ
        (intervalMatrix (P.lo k) (P.hi k) (flagBasisMatrix W T)*ᵥz)=z
      rw [Matrix.mulVec_mulVec,intervalFlagBasis_inverse_mul,Matrix.one_mulVec]
    right_inv := by
      intro z
      change intervalMatrix (P.lo k) (P.hi k) (flagBasisMatrix W T)*ᵥ
        (intervalMatrix (P.lo k) (P.hi k) ((flagBasisMatrix W T)⁻¹)*ᵥz)=z
      rw [Matrix.mulVec_mulVec,intervalFlagBasis_mul_inverse,Matrix.one_mulVec] }

def localChartSpace (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (k : Fin c) (U : Submodule K (P.Indices k→K)) :
    Submodule K (P.Indices k→K) := U.map (cellChartEquiv P W T k).symm.toLinearMap

theorem mem_localChartSpace (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (k : Fin c) (U : Submodule K (P.Indices k→K)) (z : P.Indices k→K) :
    z∈localChartSpace P W T k U ↔ cellChartEquiv P W T k z∈U := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    change cellChartEquiv P W T k ((cellChartEquiv P W T k).symm v)∈U
    rw [LinearEquiv.apply_symm_apply]
    exact hv
  · intro h
    exact ⟨cellChartEquiv P W T k z,h,(cellChartEquiv P W T k).symm_apply_apply _⟩

theorem localChart_section_iff (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (hW : Monotone W) (g : ℕ) (k : Fin c) (z : P.Indices k→K) :
    z∈localChartSpace P W T k (sectionSpace (completedFlag W T g) (P.lo k) (P.hi k)) ↔
      ∀ i : P.Indices k,g < flagLabel W T i.val→z i=0 := by
  rw [mem_localChartSpace]
  have h := sectionFlagBasis_chart_iff W T (P.lo k) (P.hi k) g hW (cellChartEquiv P W T k z)
  have he : intervalMatrix (P.lo k) (P.hi k) ((flagBasisMatrix W T)⁻¹)*ᵥ
      (cellChartEquiv P W T k z)=z := (cellChartEquiv P W T k).symm_apply_apply _
  simpa only [he] using h

theorem globalChart_section_product (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (hW : Monotone W) (g : ℕ) :
    (P.directSpace (fun k=>localChartSpace P W T k
      (sectionSpace (completedFlag W T g) (P.lo k) (P.hi k)))).map
        (flagChartEquiv W T).toLinearMap=completedFlag W T g := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply flagBasisMatrix_synthesize W T hW g
    intro j hj
    have hm := (P.mem_directSpace _ w).mp hw (P.cell j)
    exact (localChart_section_iff P W T hW g _ _).mp hm ⟨j,(P.interval_iff _ _).mp rfl⟩ hj
  · intro hz
    refine ⟨(flagChartEquiv W T).symm z,?_,(flagChartEquiv W T).apply_symm_apply _⟩
    apply (P.mem_directSpace _ _).mpr
    intro k
    apply (localChart_section_iff P W T hW g k _).mpr
    intro i hi
    exact flagBasisMatrix_coord_zero W T hW g z hz i.val hi


def chartOperator (W Z : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (Y : Matrix (Fin n) (Fin n) K) :=
  (flagBasisMatrix Z T)⁻¹ * Y * flagBasisMatrix W T

theorem chartOperator_lower (W Z : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (Y : Matrix (Fin n) (Fin n) K) (hY : Y.IsLowerTriangular) :
    (chartOperator W Z T Y).IsLowerTriangular :=
  ((flagBasisMatrix_inv_lower _ _).mul hY).mul (flagBasisMatrix_lower _ _)

theorem chartOperator_apply (W Z : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (Y : Matrix (Fin n) (Fin n) K) (z : Fin n→K) :
    (chartOperator W Z T Y).mulVecLin z =
      (flagChartEquiv Z T).symm (Y.mulVecLin (flagChartEquiv W T z)) := by
  change (chartOperator W Z T Y)*ᵥz=(flagBasisMatrix Z T)⁻¹*ᵥ(Y*ᵥ(flagBasisMatrix W T*ᵥz))
  rw [chartOperator,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem blockMap_chartOperator_diagonal (P : CellPartition n c) (W Z : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (Y : Matrix (Fin n) (Fin n) K) (hY : Y.IsLowerTriangular)
    (k : Fin c) (z : P.Indices k→K) :
    P.blockMap (chartOperator W Z T Y).mulVecLin k k z =
      (cellChartEquiv P Z T k).symm ((intervalMatrix (P.lo k) (P.hi k) Y).mulVecLin (cellChartEquiv P W T k z)) := by
  change intervalRead (P.lo k) (P.hi k) (chartOperator W Z T Y*ᵥintervalInsert (P.lo k) (P.hi k) z)=_
  rw [intervalRead_mulVec _ _ _ (chartOperator_lower W Z T Y hY) _
    (intervalInsert_suffix _ _ z),intervalRead_insert,chartOperator,
    intervalMatrix_mul _ _ _ _ ((flagBasisMatrix_inv_lower _ _).mul hY) (flagBasisMatrix_lower _ _),
    intervalMatrix_mul _ _ _ _ (flagBasisMatrix_inv_lower _ _) hY]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rfl

theorem blockMap_lower_zero (P : CellPartition n c) (Y : Matrix (Fin n) (Fin n) K)
    (hY : Y.IsLowerTriangular) (l k : Fin c) (h : l < k) (z : P.Indices k→K) :
    P.blockMap Y.mulVecLin l k z=0 := by
  funext i
  change (∑ j,Y i.val j*(intervalInsert (P.lo k) (P.hi k) z) j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : P.lo k ≤ j.val ∧ j.val < P.hi k
  · have hij : i.val < j := by
      by_contra hn
      have hm := P.mono (le_of_not_gt hn)
      rw [(P.interval_iff k j).mpr hj,(P.interval_iff l i.val).mpr i.property] at hm
      exact (not_le_of_gt h) hm
    rw [hY hij,zero_mul]
  · change Y i.val j*(if he : P.lo k ≤ j.val ∧ j.val < P.hi k then z ⟨j,he⟩ else 0)=0
    rw [dif_neg hj,mul_zero]

theorem chartOperator_label_bound (W Z : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (Y : Matrix (Fin n) (Fin n) K) (hW : Monotone W) (hZ : Monotone Z)
    (hY : ∀ g z,z∈W g→Y.mulVecLin z∈Z (g+2))
    (i j : Fin n) (h : chartOperator W Z T Y i j≠0) :
    flagLabel Z T i ≤ flagLabel W T j+2 := by
  let a := flagLabel W T j
  by_cases ha : a+2 ≤ T
  · let w := (flagBasisMatrix W T).col j
    have hw := flagBasisMatrix_col_mem W T hW j a le_rfl
    rw [completedFlag,if_pos (by omega : a ≤ T)] at hw
    have he : Y.mulVecLin w∈completedFlag Z T (a+2) := by
      rw [completedFlag,if_pos ha]
      exact hY a w hw
    by_contra hn
    have hz := flagBasisMatrix_coord_zero Z T hZ (a+2) _ he i (lt_of_not_ge hn)
    apply h
    change ((flagBasisMatrix Z T)⁻¹ *ᵥ (Y*ᵥ(flagBasisMatrix W T).col j)) i=0 at hz
    rw [Matrix.mulVec_mulVec,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at hz
    exact hz
  · exact (flagLabel_le_cap Z T i).trans (by omega)

theorem blockMap_chartOperator_cross (P : CellPartition n c) (W Z : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (Y : Matrix (Fin n) (Fin n) K) (hW : Monotone W) (hZ : Monotone Z)
    (hY : ∀ g z,z∈W g→Y.mulVecLin z∈Z (g+2))
    (l k : Fin c) (g d : ℕ) (hg : g+2≤d) (z : P.Indices k→K)
    (hz : z∈localChartSpace P W T k (sectionSpace (completedFlag W T g) (P.lo k) (P.hi k))) :
    P.blockMap (chartOperator W Z T Y).mulVecLin l k z∈
      localChartSpace P Z T l (sectionSpace (completedFlag Z T d) (P.lo l) (P.hi l)) := by
  apply (localChart_section_iff P Z T hZ d l _).mpr
  intro i hi
  change (∑ j,chartOperator W Z T Y i.val j*(intervalInsert (P.lo k) (P.hi k) z) j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : P.lo k ≤ j.val ∧ j.val < P.hi k
  · by_cases hjg : g < flagLabel W T j
    · have hzj := (localChart_section_iff P W T hW g k z).mp hz ⟨j,hj⟩ hjg
      change chartOperator W Z T Y i.val j*(if he : P.lo k ≤ j.val ∧ j.val < P.hi k then z ⟨j,he⟩ else 0)=0
      rw [dif_pos hj,hzj,mul_zero]
    · have hm : chartOperator W Z T Y i.val j=0 := by
        by_contra hn
        have hb := chartOperator_label_bound W Z T Y hW hZ hY i.val j hn
        omega
      rw [hm,zero_mul]
  · change chartOperator W Z T Y i.val j*(if he : P.lo k ≤ j.val ∧ j.val < P.hi k then z ⟨j,he⟩ else 0)=0
    rw [dif_neg hj,mul_zero]


def gluedSpace (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) : Submodule K (Fin n→K) :=
  (P.directSpace (fun k=>localChartSpace P W T k (U k))).map (flagChartEquiv W T).toLinearMap

theorem gluedSpace_mono (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (U V : ∀ k : Fin c,Submodule K (P.Indices k→K)) (h : ∀ k,U k≤V k) :
    gluedSpace P W T U ≤ gluedSpace P W T V :=
  Submodule.map_mono (P.directSpace_mono (fun k=>Submodule.map_mono (h k)))

theorem gluedSpace_flag_bounds (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (hW : Monotone W) (g d : ℕ)
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K))
    (hl : ∀ k,sectionSpace (completedFlag W T g) (P.lo k) (P.hi k)≤U k)
    (hu : ∀ k,U k≤sectionSpace (completedFlag W T d) (P.lo k) (P.hi k)) :
    completedFlag W T g≤gluedSpace P W T U ∧ gluedSpace P W T U≤completedFlag W T d := by
  constructor
  · rw [← globalChart_section_product P W T hW g]
    exact gluedSpace_mono P W T _ _ hl
  · rw [← globalChart_section_product P W T hW d]
    exact gluedSpace_mono P W T _ _ hu

theorem staggered_blocks (P : CellPartition n c) (W Z : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (Y : Matrix (Fin n) (Fin n) K) (hW : Monotone W) (hZ : Monotone Z)
    (htri : Y.IsLowerTriangular) (hY : ∀ g z,z∈W g→Y.mulVecLin z∈Z (g+2))
    (U V : ∀ k : Fin c,Submodule K (P.Indices k→K)) (g d : Fin c→ℕ)
    (hsep : ∀ k l,k < l→g k+2≤d l)
    (hu : ∀ k,U k≤sectionSpace (completedFlag W T (g k)) (P.lo k) (P.hi k))
    (hv : ∀ k,sectionSpace (completedFlag Z T (d k)) (P.lo k) (P.hi k)≤V k)
    (hd : ∀ k z,z∈U k→(intervalMatrix (P.lo k) (P.hi k) Y).mulVecLin z∈V k)
    (l k : Fin c) (z : P.Indices k→K) (hz : z∈localChartSpace P W T k (U k)) :
    P.blockMap (chartOperator W Z T Y).mulVecLin l k z∈localChartSpace P Z T l (V l) := by
  rcases lt_trichotomy l k with h|h|h
  · rw [blockMap_lower_zero P _ (chartOperator_lower W Z T Y htri) l k h]
    exact Submodule.zero_mem _
  · subst l
    rw [blockMap_chartOperator_diagonal P W Z T Y htri]
    exact Submodule.mem_map_of_mem (hd k _ ((mem_localChartSpace P W T k _ _).mp hz))
  · exact (Submodule.map_mono (hv l)) (blockMap_chartOperator_cross P W Z T Y hW hZ hY l k
      (g k) (d l) (hsep k l h) z ((Submodule.map_mono (hu k)) hz))

theorem staggered_glued_maps (P : CellPartition n c) (W Z : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (Y : Matrix (Fin n) (Fin n) K) (hW : Monotone W) (hZ : Monotone Z)
    (htri : Y.IsLowerTriangular) (hY : ∀ g z,z∈W g→Y.mulVecLin z∈Z (g+2))
    (U V : ∀ k : Fin c,Submodule K (P.Indices k→K)) (g d : Fin c→ℕ)
    (hsep : ∀ k l,k < l→g k+2≤d l)
    (hu : ∀ k,U k≤sectionSpace (completedFlag W T (g k)) (P.lo k) (P.hi k))
    (hv : ∀ k,sectionSpace (completedFlag Z T (d k)) (P.lo k) (P.hi k)≤V k)
    (hd : ∀ k z,z∈U k→(intervalMatrix (P.lo k) (P.hi k) Y).mulVecLin z∈V k)
    (z : Fin n→K) (hz : z∈gluedSpace P W T U) :
    Y.mulVecLin z∈gluedSpace P Z T V := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨(chartOperator W Z T Y).mulVecLin w,?_,?_⟩
  · exact P.directSpace_maps _ _ _ (staggered_blocks P W Z T Y hW hZ htri hY U V g d hsep hu hv hd) w hw
  · change flagChartEquiv Z T ((chartOperator W Z T Y).mulVecLin w)=_
    rw [chartOperator_apply,LinearEquiv.apply_symm_apply]
    rfl


theorem clockEscapeDimension_equiv {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (e : E≃ₗ[K]F) (X : End K E) (Y : End K F)
    (h : ∀ z,e (X z)=Y (e z)) (U : Submodule K E) :
    clockEscapeDimension Y (U.map e.toLinearMap)=clockEscapeDimension X U := by
  have he : Y.comp e.toLinearMap=e.toLinearMap.comp X := by
    ext z
    exact (h z).symm
  have hm : (U.map e.toLinearMap).map Y=(U.map X).map e.toLinearMap := by
    ext v
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨X z,Submodule.mem_map_of_mem hz,h z⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨e z,Submodule.mem_map_of_mem hz,(h z).symm⟩
  rw [clockEscapeDimension,clockEscapeDimension,hm,← Submodule.map_sup]
  rw [e.finrank_map_eq,e.finrank_map_eq]

theorem staggered_glued_escape (P : CellPartition n c) (W : ℕ→Submodule K (Fin n→K))
    (T : ℕ) (Y : Matrix (Fin n) (Fin n) K) (hW : Monotone W)
    (htri : Y.IsLowerTriangular) (hY : ∀ g z,z∈W g→Y.mulVecLin z∈W (g+2))
    (U : ∀ k : Fin c,Submodule K (P.Indices k→K)) (g d : Fin c→ℕ)
    (hsep : ∀ k l,k < l→g k+2≤d l)
    (hu : ∀ k,U k≤sectionSpace (completedFlag W T (g k)) (P.lo k) (P.hi k))
    (hv : ∀ k,sectionSpace (completedFlag W T (d k)) (P.lo k) (P.hi k)≤U k) :
    clockEscapeDimension Y.mulVecLin (gluedSpace P W T U)=
      ∑ k,clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) Y).mulVecLin (U k) := by
  let L := fun k=>localChartSpace P W T k (U k)
  let M := (chartOperator W W T Y).mulVecLin
  have hcross : ∀ l k,l≠k→∀ z∈L k,P.blockMap M l k z∈L l := by
    intro l k h z hz
    rcases lt_or_gt_of_ne h with hlt|hgt
    · rw [blockMap_lower_zero P _ (chartOperator_lower W W T Y htri) l k hlt]
      exact Submodule.zero_mem _
    · exact (Submodule.map_mono (hv l)) (blockMap_chartOperator_cross P W W T Y hW hW hY l k
        (g k) (d l) (hsep k l hgt) z ((Submodule.map_mono (hu k)) hz))
  change clockEscapeDimension Y.mulVecLin ((P.directSpace L).map (flagChartEquiv W T).toLinearMap)=_
  rw [clockEscapeDimension_equiv (flagChartEquiv W T) M Y.mulVecLin (fun z=>by
    change flagChartEquiv W T ((chartOperator W W T Y).mulVecLin z)=_
    rw [chartOperator_apply,LinearEquiv.apply_symm_apply]),P.directSpace_escape_finrank L M hcross]
  apply Finset.sum_congr rfl
  intro k _
  have he : ∀ z,(cellChartEquiv P W T k).symm ((intervalMatrix (P.lo k) (P.hi k) Y).mulVecLin z)=
      P.blockMap M k k ((cellChartEquiv P W T k).symm z) := by
    intro z
    dsimp [M]
    rw [blockMap_chartOperator_diagonal P W W T Y htri,LinearEquiv.apply_symm_apply]
    rfl
  exact clockEscapeDimension_equiv (cellChartEquiv P W T k).symm _ _ he (U k)


/-- Staggered gluing of literal cell spaces, with exact escape fees.
The local hypotheses are imposed only on principal blocks. -/
theorem staggered_frames
    (P : CellPartition n c) (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (U : ∀ (s : WindowState) (k : Fin c),Submodule K (P.Indices k→K))
    (g d : Fin c→ℕ) (hsep : ∀ k l,k < l→g k+2≤d l)
    (hu : ∀ s k,U s k≤sectionSpace (completedFlag (stateFlag D V s) T (g k)) (P.lo k) (P.hi k))
    (hv : ∀ s k,sectionSpace (completedFlag (stateFlag D V s) T (d k)) (P.lo k) (P.hi k)≤U s k)
    (hLocalAC : ∀ k,U .defect k≤U .visible k)
    (hLocalB : ∀ s k z,z∈U s k→(intervalMatrix (P.lo k) (P.hi k) B).mulVecLin z∈U s k)
    (hLocalX : ∀ k z,z∈U .defect k→(intervalMatrix (P.lo k) (P.hi k) (diagonal x)).mulVecLin z∈U .visible k)
    (hLocalQ : ∀ k z,z∈U .visible k→(intervalMatrix (P.lo k) (P.hi k)
       (diagonal x*B-B*diagonal x-B^2)).mulVecLin z∈U .defect k) :
    let A := gluedSpace P D T (U .defect)
    let C := gluedSpace P V T (U .visible)
    WindowPair (diagonal x).mulVecLin B.mulVecLin A C ∧
      (∀ s,clockEscapeDimension (diagonal x).mulVecLin
        (gluedSpace P (stateFlag D V s) T (U s))=
        ∑ k,clockEscapeDimension (intervalMatrix (P.lo k) (P.hi k) (diagonal x)).mulVecLin (U s k)) := by
  let X := diagonal x
  let G := fun s=>gluedSpace P (stateFlag D V s) T (U s)
  have hmap : ∀ s t (a : WindowArrow s t),
      (∀ k z,z∈U s k→(intervalMatrix (P.lo k) (P.hi k) (a.matrix X B)).mulVecLin z∈U t k) →
      ∀ z∈G s,(a.matrix X B).mulVecLin z∈G t := by
    intro s t a ha
    exact staggered_glued_maps P _ _ T _ (stateFlag_mono D V hD hV s)
      (stateFlag_mono D V hD hV t) (a.matrix_lower X B (diagonal_lower x) htri)
      (a.grade_two D V X B hD hV hDV hBD hXD hBV hXV hQ) _ _ g d hsep (hu s) (hv t) ha
  change WindowPair X.mulVecLin B.mulVecLin (G .defect) (G .visible) ∧ _
  constructor
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      have he := hmap .defect .visible .enter (by
        intro k w hw
        rw [WindowArrow.matrix,intervalMatrix_one,Matrix.mulVecLin_one]
        exact hLocalAC k hw) z hz
      rwa [WindowArrow.matrix,Matrix.mulVecLin_one] at he
    · exact hmap .defect .defect (.primitive _) (hLocalB _)
    · exact hmap .visible .visible (.primitive _) (hLocalB _)
    · exact hmap .defect .visible .enterClock hLocalX
    · rw [← matrix_residual_linear]
      exact hmap .visible .defect .residual hLocalQ
  · intro s
    exact staggered_glued_escape P _ T X (stateFlag_mono D V hD hV s)
      (diagonal_lower x) ((WindowArrow.clock s).grade_two D V X B hD hV hDV hBD hXD hBV hXV hQ)
      _ g d hsep (hu s) (hv s)

end
end RKResearch.Certified.Graded.Chronological
