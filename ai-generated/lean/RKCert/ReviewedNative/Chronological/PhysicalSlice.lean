module
public import RKCert.ReviewedNative.Chronological.StaggerSchedule

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Literal offset coordinates on a physical interval. -/
def sliceIndex (a b : ℕ) (hb : b≤n) : Fin (b-a) ≃ intervalCoordinates a b n where
  toFun i := ⟨⟨a+i.val,by have := i.isLt; omega⟩,by change a≤a+i.val; omega,by change a+i.val < b; have := i.isLt; omega⟩
  invFun i := ⟨i.val.val-a,by have := i.property.1; have := i.property.2; omega⟩
  left_inv i := by apply Fin.ext; change a+i.val-a=i.val; omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change a+(i.val.val-a)=i.val.val
    have := i.property.1
    omega

theorem sliceIndex_val (a b : ℕ) (hb : b≤n) (i : Fin (b-a)) :
    ((sliceIndex a b hb i).val).val=a+i.val := rfl

def sliceEquiv (a b : ℕ) (hb : b≤n) : (intervalCoordinates a b n→K)≃ₗ[K](Fin (b-a)→K) :=
  LinearEquiv.funCongrLeft K K (sliceIndex a b hb)

def sliceRead (a b : ℕ) (hb : b≤n) : (Fin n→K)→ₗ[K](Fin (b-a)→K) :=
  (sliceEquiv a b hb).toLinearMap.comp (intervalRead a b)

theorem sliceRead_apply (a b : ℕ) (hb : b≤n) (v : Fin n→K) (i : Fin (b-a)) :
    sliceRead a b hb v i=v (sliceIndex a b hb i).val := rfl

def sliceSpace (W : Submodule K (Fin n→K)) (a b : ℕ) (hb : b≤n) : Submodule K (Fin (b-a)→K) :=
  (W⊓naturalSuffix a).map (sliceRead a b hb)

theorem sliceSpace_eq_map (W : Submodule K (Fin n→K)) (a b : ℕ) (hb : b≤n) :
    sliceSpace W a b hb=(sectionSpace W a b).map (sliceEquiv a b hb).toLinearMap := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨intervalRead a b w,Submodule.mem_map_of_mem hw,rfl⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,hw,rfl⟩

theorem sliceSpace_finrank (W : Submodule K (Fin n→K)) (a b : ℕ) (hb : b≤n) :
    finrank K (sliceSpace W a b hb)=finrank K (sectionSpace W a b) := by
  rw [sliceSpace_eq_map,LinearEquiv.finrank_map_eq]

theorem sliceSpace_mono {U V : Submodule K (Fin n→K)} (h : U≤V) (a b : ℕ) (hb : b≤n) :
    sliceSpace U a b hb≤sliceSpace V a b hb :=
  Submodule.map_mono (inf_le_inf_right _ h)

def sliceMatrix (B : Matrix (Fin n) (Fin n) K) (a b : ℕ) (hb : b≤n) :
    Matrix (Fin (b-a)) (Fin (b-a)) K :=
  (intervalMatrix a b B).submatrix (sliceIndex a b hb) (sliceIndex a b hb)

theorem sliceMatrix_lower (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (a b : ℕ) (hb : b≤n) : (sliceMatrix B a b hb).IsLowerTriangular := by
  intro i j hij
  exact hB (show (sliceIndex a b hb i).val < (sliceIndex a b hb j).val from Fin.lt_def.mpr (Nat.add_lt_add_left hij a))

theorem sliceMatrix_action (B : Matrix (Fin n) (Fin n) K) (a b : ℕ) (hb : b≤n)
    (v : intervalCoordinates a b n→K) :
    (sliceMatrix B a b hb).mulVecLin (sliceEquiv a b hb v)=
      sliceEquiv a b hb ((intervalMatrix a b B).mulVecLin v) := by
  have he := reindex_mulVecLin_conjugate (K:=K) (sliceIndex a b hb).symm (intervalMatrix a b B)
  change (sliceMatrix B a b hb).mulVecLin =
    (sliceEquiv a b hb).toLinearMap.comp ((intervalMatrix a b B).mulVecLin.comp (sliceEquiv a b hb).symm.toLinearMap) at he
  rw [he]
  change sliceEquiv a b hb ((intervalMatrix a b B).mulVecLin ((sliceEquiv a b hb).symm (sliceEquiv a b hb v)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem sliceMatrix_diag (x : Fin n→K) (a b : ℕ) (hb : b≤n) :
    sliceMatrix (diagonal x) a b hb=diagonal (fun i=>x (sliceIndex a b hb i).val) := by
  unfold sliceMatrix
  rw [intervalMatrix_diag,Matrix.submatrix_diagonal_equiv]
  rfl

theorem sliceMatrix_residual (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (a b : ℕ) (hb : b≤n) :
    sliceMatrix (diagonal x*B-B*diagonal x-B^2) a b hb=
      diagonal (fun i=>x (sliceIndex a b hb i).val)*sliceMatrix B a b hb-
      sliceMatrix B a b hb*diagonal (fun i=>x (sliceIndex a b hb i).val)-(sliceMatrix B a b hb)^2 := by
  unfold sliceMatrix
  rw [intervalMatrix_residual a b x B hB]
  let R := Matrix.reindexAlgEquiv K K (sliceIndex a b hb).symm
  change R (diagonal (fun i : intervalCoordinates a b n=>x i.val)*intervalMatrix a b B-
    intervalMatrix a b B*diagonal (fun i : intervalCoordinates a b n=>x i.val)-(intervalMatrix a b B)^2)=_
  rw [map_sub,map_sub,map_mul,map_mul,map_pow]
  have he : R (diagonal (fun i : intervalCoordinates a b n=>x i.val))=diagonal (fun i=>x (sliceIndex a b hb i).val) := by
    change (diagonal (fun i : intervalCoordinates a b n=>x i.val)).submatrix (sliceIndex a b hb) (sliceIndex a b hb)=_
    rw [Matrix.submatrix_diagonal_equiv]
    rfl
  rw [he]
  rfl

theorem sliceSpace_matrix_maps (a b : ℕ) (hb : b≤n) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U V : Submodule K (Fin n→K))
    (h : ∀ z∈U,B.mulVecLin z∈V) :
    ∀ z∈sliceSpace U a b hb,(sliceMatrix B a b hb).mulVecLin z∈sliceSpace V a b hb := by
  intro z hz
  rw [sliceSpace_eq_map] at hz ⊢
  obtain ⟨w,hw,rfl⟩ := hz
  change (sliceMatrix B a b hb).mulVecLin (sliceEquiv a b hb w)∈_
  rw [sliceMatrix_action]
  exact Submodule.mem_map_of_mem (sectionSpace_matrix_maps a b B hB U V h w hw)



theorem sliceRead_suffix_iff (a b : ℕ) (hb : b≤n) (c : ℕ) (hc : c≤b-a)
    (v : Fin n→K) (hv : v∈naturalSuffix a) :
    sliceRead a b hb v∈naturalSuffix c↔v∈naturalSuffix (a+c) := by
  constructor
  · intro h i hi
    by_cases ha : i.val < a
    · exact hv i ha
    · have hia : a≤ i.val := le_of_not_gt ha
      have hiz : i.val-a < c := by omega
      let j : Fin (b-a) := ⟨i.val-a,by omega⟩
      have hj : j.val < c := hiz
      have he := h j hj
      rw [sliceRead_apply] at he
      have heq : (sliceIndex a b hb j).val=i := by
        apply Fin.ext
        rw [sliceIndex_val]
        change a+(i.val-a)=i.val
        omega
      rwa [heq] at he
  · intro h i hi
    rw [sliceRead_apply]
    apply h
    rw [sliceIndex_val]
    omega

/-- Reindex the actual physical subcell of a run to its coordinates
in the reindexed run. -/
def nestedCellIndex (a b : ℕ) (hb : b≤n) (c d : ℕ) (hd : d≤b-a) :
    intervalCoordinates c d (b-a) ≃ intervalCoordinates (a+c) (a+d) n where
  toFun i := ⟨(sliceIndex a b hb i.val).val,by
    rw [sliceIndex_val]
    exact ⟨Nat.add_le_add_left i.property.1 a,Nat.add_lt_add_left i.property.2 a⟩⟩
  invFun i := ⟨⟨i.val.val-a,by have := i.property.1; have := i.property.2; omega⟩,by
    change c≤ i.val.val-a ∧ i.val.val-a < d
    have := i.property.1
    have := i.property.2
    omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change a+i.val.val-a=i.val.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change a+(i.val.val-a)=i.val.val
    have := i.property.1
    omega

def nestedCellEquiv (a b : ℕ) (hb : b≤n) (c d : ℕ) (hd : d≤b-a) :
    (intervalCoordinates (a+c) (a+d) n→K)≃ₗ[K](intervalCoordinates c d (b-a)→K) :=
  LinearEquiv.funCongrLeft K K (nestedCellIndex a b hb c d hd)

theorem nestedCellEquiv_read (a b : ℕ) (hb : b≤n) (c d : ℕ) (hd : d≤b-a) (z : Fin n→K) :
    intervalRead c d (sliceRead a b hb z)=
      nestedCellEquiv a b hb c d hd (intervalRead (a+c) (a+d) z) := rfl

theorem nestedCellEquiv_section (W : Submodule K (Fin n→K)) (a b : ℕ) (hb : b≤n)
    (c d : ℕ) (hd : d≤b-a) (hc : c≤d) :
    sectionSpace (sliceSpace W a b hb) c d=
      (sectionSpace W (a+c) (a+d)).map (nestedCellEquiv a b hb c d hd).toLinearMap := by
  ext z
  constructor
  · rintro ⟨_,⟨⟨v,hv,rfl⟩,hs⟩,rfl⟩
    refine ⟨intervalRead (a+c) (a+d) v,?_,?_⟩
    · exact Submodule.mem_map_of_mem ⟨hv.1,(sliceRead_suffix_iff a b hb c (hc.trans hd) v hv.2).mp hs⟩
    · exact (nestedCellEquiv_read a b hb c d hd v).symm
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    have ha : v∈naturalSuffix a := naturalSuffix_antitone a (a+c) (by omega) hv.2
    refine ⟨sliceRead a b hb v,⟨Submodule.mem_map_of_mem ⟨hv.1,ha⟩,
      (sliceRead_suffix_iff a b hb c (hc.trans hd) v ha).mpr hv.2⟩,?_⟩
    exact nestedCellEquiv_read a b hb c d hd v

theorem sectionSpace_slice_finrank (W : Submodule K (Fin n→K)) (a b : ℕ) (hb : b≤n)
    (c d : ℕ) (hd : d≤b-a) (hc : c≤d) :
    finrank K (sectionSpace (sliceSpace W a b hb) c d)=finrank K (sectionSpace W (a+c) (a+d)) := by
  rw [nestedCellEquiv_section W a b hb c d hd hc,LinearEquiv.finrank_map_eq]

theorem nestedCellEquiv_matrix (B : Matrix (Fin n) (Fin n) K) (a b : ℕ) (hb : b≤n)
    (c d : ℕ) (hd : d≤b-a) :
    intervalMatrix c d (sliceMatrix B a b hb)=
      (intervalMatrix (a+c) (a+d) B).submatrix (nestedCellIndex a b hb c d hd) (nestedCellIndex a b hb c d hd) := rfl

theorem nestedCellEquiv_action (B : Matrix (Fin n) (Fin n) K) (a b : ℕ) (hb : b≤n)
    (c d : ℕ) (hd : d≤b-a) (z : intervalCoordinates (a+c) (a+d) n→K) :
    (intervalMatrix c d (sliceMatrix B a b hb)).mulVecLin (nestedCellEquiv a b hb c d hd z)=
      nestedCellEquiv a b hb c d hd ((intervalMatrix (a+c) (a+d) B).mulVecLin z) := by
  rw [show (intervalMatrix c d (sliceMatrix B a b hb)).mulVecLin=
      (nestedCellEquiv a b hb c d hd).toLinearMap.comp ((intervalMatrix (a+c) (a+d) B).mulVecLin.comp
        (nestedCellEquiv a b hb c d hd).symm.toLinearMap)
      from reindex_mulVecLin_conjugate (nestedCellIndex a b hb c d hd).symm (intervalMatrix (a+c) (a+d) B)]
  change nestedCellEquiv a b hb c d hd ((intervalMatrix (a+c) (a+d) B).mulVecLin
    ((nestedCellEquiv a b hb c d hd).symm (nestedCellEquiv a b hb c d hd z)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem quotientImageRank_equiv {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (e : E≃ₗ[K]F) (X : End K E) (Y : End K F)
    (h : ∀ z,e (X z)=Y (e z)) (U Q : Submodule K E) :
    quotientImageRank Y (U.map e.toLinearMap) (Q.map e.toLinearMap)=quotientImageRank X U Q := by
  have hm : (U.map e.toLinearMap).map Y=(U.map X).map e.toLinearMap := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨X w,Submodule.mem_map_of_mem hw,h w⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨e w,Submodule.mem_map_of_mem hw,(h w).symm⟩
  rw [quotientImageRank,quotientImageRank,hm,← Submodule.map_sup,e.finrank_map_eq,e.finrank_map_eq]

set_option maxHeartbeats 1000000 in
theorem slice_quotientImageRank (B : Matrix (Fin n) (Fin n) K) (a b : ℕ) (hb : b≤n)
    (U Q : Submodule K (Fin n→K)) :
    quotientImageRank (sliceMatrix B a b hb).mulVecLin (sliceSpace U a b hb) (sliceSpace Q a b hb)=
      quotientImageRank (intervalMatrix a b B).mulVecLin (sectionSpace U a b) (sectionSpace Q a b) := by
  rw [sliceSpace_eq_map U a b hb,sliceSpace_eq_map Q a b hb]
  exact quotientImageRank_equiv (sliceEquiv (K:=K) a b hb)
    (intervalMatrix a b B).mulVecLin (sliceMatrix B a b hb).mulVecLin
    (fun z=>(sliceMatrix_action B a b hb z).symm) (sectionSpace U a b) (sectionSpace Q a b)

end
end RKResearch.Certified.Graded.Chronological
