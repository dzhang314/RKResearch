module
public import RKCert.ReviewedNative.Chronological.FilteredNormalWords
public import RKCert.ReviewedNative.Chronological.MixedWindowElimination

public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- The compressed error differs from the true residual by three
single-letter images of vectors discarded at the intermediate step. -/
theorem split_compression_residual (X B : End K E)
    (π : E→ₗ[K] F) (ι : F→ₗ[K] E) (y : F) :
    let X₀ := (π.comp X).comp ι
    let B₀ := (π.comp B).comp ι
    let eX := X (ι y)-ι (X₀ y)
    let eB := B (ι y)-ι (B₀ y)
    commutatorResidual X₀ B₀ y=
      π (commutatorResidual X B (ι y))-π (X eB)+π (B eX)+π (B eB) := by
  intro X₀ B₀ eX eB
  dsimp [X₀,B₀,eX,eB,commutatorResidual]
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  abel

/-- The compressed residual rank is at most the two-grade error
dimension increment, even without invariance of the discarded space. -/
theorem split_compression_rank_budget [FiniteDimensional K E]
    (X B : End K E) (A D : Submodule K E) (V : Submodule K E)
    (hAD : A≤D) (_hAV : A≤V)
    (hXV : ∀ z∈V,X z∈V) (hBV : ∀ z∈V,B z∈V)
    (hXA : ∀ z∈A,X z∈D) (hBA : ∀ z∈A,B z∈D)
    (hQ : ∀ z∈V,commutatorResidual X B z∈D)
    (π : E→ₗ[K] F) (ι : F→ₗ[K] E)
    (hAker : A≤π.ker) (hι : ∀ y,ι y∈V)
    (hπ : ∀ z∈V,z-ι (π z)∈A) :
    let X₀ := (π.comp X).comp ι
    let B₀ := (π.comp B).comp ι
    finrank K (commutatorResidual X₀ B₀).range + finrank K A≤finrank K D := by
  intro X₀ B₀
  have he : (commutatorResidual X₀ B₀).range≤D.map π := by
    rintro _ ⟨y,rfl⟩
    rw [split_compression_residual]
    let eX := X (ι y)-ι (X₀ y)
    let eB := B (ι y)-ι (B₀ y)
    have hX : eX∈A := hπ _ (hXV _ (hι y))
    have hB : eB∈A := hπ _ (hBV _ (hι y))
    exact (D.map π).add_mem ((D.map π).add_mem
      ((D.map π).sub_mem (Submodule.mem_map_of_mem (hQ _ (hι y))) (Submodule.mem_map_of_mem (hXA _ hB)))
      (Submodule.mem_map_of_mem (hBA _ hX))) (Submodule.mem_map_of_mem (hBA _ hB))
  have hr := Submodule.finrank_mono he
  have h := (π.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (D.equivSubtypeMap (π.ker.comap D.subtype)).finrank_eq,Submodule.map_comap_subtype] at h
  have hk := Submodule.finrank_mono (le_inf hAD hAker)
  omega


/-- The V-stop compression is a restriction to V followed by a
possibly noninvariant quotient by D. Both physical pivot frames
are actual chronological coordinate representations. -/
theorem vstop_primitive_power_bound {n : ℕ}
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (r J : ℕ) (hstop : V r=V (r+1))
    (hJ : finrank K (D (r+2))≤finrank K (D r)+J)
    (z : Fin n→K) (hz : z∈V r) (hDz : z∈D (r+2)) (k : ℕ) :
    (B.mulVecLin^k) z∈D (r+(3*J+2)+1) := by
  let A := D r
  let W := V r
  let X := (diagonal x).mulVecLin
  have hBW : ∀ z∈W,B.mulVecLin z∈W := by intro z hz; change B.mulVecLin z∈V r; rw [hstop]; exact hBV r z hz
  have hXW : ∀ z∈W,X z∈W := by intro z hz; change (diagonal x).mulVecLin z∈V r; rw [hstop]; exact hXV r z hz
  let e := (Fintype.orderIsoFinOfCardEq (coordinatePivots W) rfl).symm
  let E := LinearEquiv.funCongrLeft K K e.symm.toEquiv
  let ρ := E.toLinearMap.comp (LinearMap.funLeft K K Subtype.val)
  let j := (W.subtype.comp (pivotCoordinates W).symm.toLinearMap).comp E.symm.toLinearMap
  have hj (y) : j y∈W := ((pivotCoordinates W).symm (E.symm y)).property
  have hρj (y) : ρ (j y)=y := by
    change E (pivotCoordinates W ((pivotCoordinates W).symm (E.symm y)))=y
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hjρ (z : Fin n→K) (hz : z∈W) : j (ρ z)=z := by
    change ((pivotCoordinates W).symm (E.symm (E (fun i=>z i.val)))).val=z
    rw [E.symm_apply_apply]
    exact congrArg (fun v : W=>v.val) ((pivotCoordinates W).symm_apply_apply ⟨z,hz⟩)
  let A₁ := A.map ρ
  let y := fun i=>x (e.symm i).val
  let B₁ := (pivotCompression W B).reindex e.toEquiv e.toEquiv
  let X₁ := diagonal y
  have hb₁ : B₁.mulVecLin=(ρ.comp B.mulVecLin).comp j := by
    rw [show B₁.mulVecLin=E.toLinearMap.comp ((pivotCompression W B).mulVecLin.comp E.symm.toLinearMap)
      from reindex_mulVecLin_conjugate e.toEquiv _,
      pivotCompression_mulVecLin]
    rfl
  have hx₁ : X₁.mulVecLin=(ρ.comp X).comp j := by
    have h' := reindex_mulVecLin_conjugate e.toEquiv (diagonal (fun i : coordinatePivots W=>x i.val))
    rw [Matrix.reindex_apply,Matrix.submatrix_diagonal_equiv] at h'
    change X₁.mulVecLin=_ at h'
    rw [h',← pivotCompression_clock,pivotCompression_mulVecLin]
    rfl
  let π := (keptRead A₁).comp ρ
  let ι := j.comp (keptInsert A₁)
  let b := quotientCompression A₁ B₁
  let x₀ := fun i : keptCoordinates A₁=>y i.val
  let X₀ := diagonal x₀
  have hι (v) : ι v∈W := hj _
  have hAker : A≤π.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    change keptRead A₁ (ρ v)=0
    exact LinearMap.mem_ker.mp ((keptRead_ker A₁).ge (Submodule.mem_map_of_mem hv))
  have hπ (v : Fin n→K) (hv : v∈W) : v-ι (π v)∈A := by
    have h : ρ v-keptInsert A₁ (keptRead A₁ (ρ v))∈A₁ := by
      apply (keptRead_ker A₁).le
      apply LinearMap.mem_ker.mpr
      rw [map_sub,keptRead_insert,sub_self]
    obtain ⟨a,ha,he⟩ := h
    have he' := congrArg j he
    rw [map_sub,hjρ v hv,hjρ a (hDV r ha)] at he'
    exact he' ▸ ha
  have hb₀ : b.mulVecLin=(π.comp B.mulVecLin).comp ι := by
    rw [show b.mulVecLin=(keptRead A₁).comp (B₁.mulVecLin.comp (keptInsert A₁))
      from quotientCompression_mulVecLin A₁ B₁,hb₁]
    rfl
  have hx₀ : X₀.mulVecLin=(π.comp X).comp ι := by
    have he := quotientCompression_mulVecLin A₁ X₁
    change (quotientCompression A₁ (diagonal y)).mulVecLin=_ at he
    rw [quotientCompression_clock,hx₁] at he
    exact he
  have hb₀L : b.IsLowerTriangular := quotientCompression_lower A₁ B₁ (by
    intro i j hij
    exact pivotCompression_lower W B htri (e.symm.strictMono hij))
  have hbudget := split_compression_rank_budget X B.mulVecLin A (D (r+2)) W
    (hD (by omega)) (hDV r) hXW hBW
    (fun z hz=>hD (by omega) (hXD r z hz)) (fun z hz=>hD (by omega) (hBD r z hz))
    (by intro z hz; rw [← matrix_residual_linear]; exact hQ r z hz)
    π ι hAker hι hπ
  change finrank K (commutatorResidual ((π.comp X).comp ι) ((π.comp B.mulVecLin).comp ι)).range+
    finrank K A≤finrank K (D (r+2)) at hbudget
  rw [← hx₀,← hb₀,← matrix_residual_linear] at hbudget
  let R := X₀*b-b*X₀-b^2
  have hrank : R.rank=finrank K R.mulVecLin.range := by
    rw [R.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _),
      Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  change finrank K R.mulVecLin.range+finrank K A≤finrank K (D (r+2)) at hbudget
  have hr : R.rank≤J := by rw [hrank]; dsimp [A] at hbudget; omega
  have he (v : keptCoordinates A₁→K) : B.mulVecLin (ι v)-ι (b.mulVecLin v)∈D r := by
    rw [hb₀]
    exact hπ _ (hBW _ (hι v))
  exact rankOnly_compressed_power_reduction D B.mulVecLin x₀ b hb₀L π ι hD hBD J r hr he W
    hBW hπ z hz hDz k


/-- Complete weak triangular V-stop path theorem. The degree of the
rank-only annihilator gives m=3J+2, and the normal-word span loses
only one additional grade rather than two. -/
theorem vstop_path_bound {n : ℕ}
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (r J i : ℕ) (hstop : V r=V (r+1)) (hi : i≤r)
    (hJ : finrank K (D (r+2))≤finrank K (D r)+J)
    {s t : WindowState} (p : WindowPath s t)
    (z : Fin n→K) (hz : z∈match s with | .defect=>D i | .visible=>V i) :
    p.action (diagonal x).mulVecLin B.mulVecLin z∈
      match t with | .defect=>D (r+(3*J+2)+1+p.cost) | .visible=>V (r+(3*J+2)+1+p.cost) := by
  let X := (diagonal x).mulVecLin
  have hQ' : ∀ a z,z∈V a→commutatorResidual X B.mulVecLin z∈D (a+2) := by
    intro a z hz
    change commutatorResidual (diagonal x).mulVecLin B.mulVecLin z∈_
    rw [← matrix_residual_linear]
    exact hQ a z hz
  cases t
  · exact windowPath_defect_target D V X B.mulVecLin hD hV hDV hXD hXV hBV hQ'
      r (3*J+2) i hstop hi
      (vstop_primitive_power_bound D V x B htri hD hDV hBD hXD hBV hXV hQ r J hstop hJ)
      p z hz
  · let W := V r⊓D (r+2)
    have hX' : ∀ z∈V r,X z∈V r := fun z hz=>hstop.symm ▸ hXV r z hz
    have hB' : ∀ z∈V r,B.mulVecLin z∈V r := fun z hz=>hstop.symm ▸ hBV r z hz
    have hQW : ∀ z∈V r,commutatorResidual X B.mulVecLin z∈W := by
      intro v hv
      exact ⟨(V r).sub_mem ((V r).sub_mem (hX' _ (hB' _ hv)) (hB' _ (hX' _ hv)))
        (hB' _ (hB' _ hv)),hQ' r v hv⟩
    have hstart : z∈windowStateSpace X B.mulVecLin W (V r) 0 s := by
      cases s
      · exact normalWordSpan_of_mem X B.mulVecLin W 0 z ⟨hV hi (hDV i hz),hD (by omega) hz⟩
      · exact hV hi hz
    have he := windowPath_maps_normal X B.mulVecLin W (V r) inf_le_left hX' hB' hQW p 0 z hstart
    exact hV (by omega) he

end
end RKResearch.Certified.Graded.Chronological
