module
public import RKCert.ReviewedNative.Chronological.MixedSplitQuotient
public import RKCert.ReviewedNative.Chronological.ReflectedPivotReduction

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

abbrev prefixCoordinates (a : Fin n) := {i : Fin n // i<a}

def prefixRead (a : Fin n) : (Fin n → K) →ₗ[K] (prefixCoordinates a → K) :=
  LinearMap.funLeft K K Subtype.val

def prefixInsert (a : Fin n) : (prefixCoordinates a → K) →ₗ[K] (Fin n → K) where
  toFun v i := if h : i<a then v ⟨i,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i<a <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : i<a <;> simp [h]

theorem prefixRead_insert (a : Fin n) :
    (prefixRead (K:=K) a).comp (prefixInsert a)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  change (if h : i.val<a then v ⟨i.val,h⟩ else 0)=v i
  simp [i.property]

def prefixMatrix (a : Fin n) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (prefixCoordinates a) (prefixCoordinates a) K := B.submatrix Subtype.val Subtype.val

theorem prefixMatrix_lower (a : Fin n) (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular) :
    (prefixMatrix a B).IsLowerTriangular := fun _ _ h => hB h

theorem prefixMatrix_diagonal (a : Fin n) (x : Fin n → K) :
    prefixMatrix a (diagonal x)=diagonal (fun i => x i.val) :=
  Matrix.submatrix_diagonal _ _ Subtype.val_injective

theorem prefixMatrix_intertwine (a : Fin n) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) :
    (prefixRead a).comp B.mulVecLin=(prefixMatrix a B).mulVecLin.comp (prefixRead a) := by
  apply LinearMap.ext
  intro z
  funext i
  change (∑ j : Fin n,B i.val j*z j) = ∑ j : prefixCoordinates a,B i.val j.val*z j.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin n => j<a)) (by simp) (fun j => B i.val j*z j)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj
  have hja : ¬ j<a := by simpa using hj
  have haj : a≤j := le_of_not_gt hja
  have hij : i.val<j := lt_of_lt_of_le i.property haj
  have hb : B i.val j=0 := hB hij
  rw [hb,zero_mul]

theorem prefix_column_dimension (a : Fin n) (U : Submodule K (Fin n → K)) :
    finrank K (U.map (prefixRead a)) ≤ Fintype.card {i : coordinatePivots U // i.val<a} := by
  let D := U.map (prefixRead a)
  let R : D →ₗ[K] ({i : coordinatePivots U // i.val<a} → K) :=
    LinearMap.pi fun j => (LinearMap.proj ⟨j.val.val,j.property⟩).comp D.subtype
  have hR : Function.Injective R := by
    apply (LinearMap.ker_eq_bot (f:=R)).mp
    apply bot_unique
    intro z hz
    apply (Submodule.mem_bot K).mpr
    obtain ⟨w,hw,he⟩ := z.property
    have hzero := LinearMap.mem_ker.mp hz
    apply Subtype.ext
    funext i
    have he' : z.val=prefixRead a w := he.symm
    rw [he']
    change w i.val=0
    apply coordinate_prefix_zero_of_pivot_zero U ⟨w,hw⟩ a _ i.val i.property
    intro j hj
    have h := congrFun hzero ⟨j,hj⟩
    change z.val ⟨j.val,hj⟩=0 at h
    rw [he'] at h
    exact h
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hR

theorem prefix_row_dimension (a : Fin n) (V : Submodule K (Dual K (Fin n → K))) :
    finrank K ↥(V ⊓ (prefixRead a).dualMap.range) ≤
      Fintype.card {j : reverseRowPivots V // j.val.rev<a} := by
  let W := V ⊓ (prefixRead a).dualMap.range
  let R : W →ₗ[K] ({j : reverseRowPivots V // j.val.rev<a} → K) :=
    LinearMap.pi fun j => (Dual.eval K (Fin n → K) (Pi.single j.val.val.rev 1)).comp W.subtype
  have hR : Function.Injective R := by
    intro f g hfg
    let f' : V := ⟨f.val,f.property.1⟩
    let g' : V := ⟨g.val,g.property.1⟩
    have hfg' : reverseRowCoordinates V f'=reverseRowCoordinates V g' := by
      funext j
      rw [reverseRowCoordinates_apply,reverseRowCoordinates_apply]
      by_cases hj : j.val.rev<a
      · exact congrFun hfg ⟨j,hj⟩
      · obtain ⟨l,hl⟩ := f.property.2
        obtain ⟨m,hm⟩ := g.property.2
        change f.val (Pi.single j.val.rev 1)=g.val (Pi.single j.val.rev 1)
        rw [← hl,← hm]
        change l (prefixRead a (Pi.single j.val.rev 1))=
          m (prefixRead a (Pi.single j.val.rev 1))
        have hz : prefixRead (K:=K) a (Pi.single j.val.rev 1)=0 := by
          funext i
          change Pi.single j.val.rev 1 i.val=0
          have hn : i.val≠j.val.rev := fun h => hj (h ▸ i.property)
          simp [Pi.single_apply,hn]
        rw [hz,map_zero,map_zero]
    exact Subtype.ext (congrArg (fun h : V => h.val) ((reverseRowCoordinates V).injective hfg'))
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hR


/-- Principal-prefix descent with exact chronological pivot budgets. -/
theorem prefix_mixed (a : Fin n) (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (V : Submodule K (Dual K (Fin n → K)))
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U) :
    let b := prefixMatrix a B
    let X := diagonal (fun i : prefixCoordinates a => x i.val)
    let U₁ := U.map (prefixRead a)
    let V₁ := (V ⊓ (prefixRead a).dualMap.range).map (prefixInsert a).dualMap
    b.IsLowerTriangular ∧
    finrank K U₁≤Fintype.card {i : coordinatePivots U // i.val<a} ∧
    finrank K V₁≤Fintype.card {j : reverseRowPivots V // j.val.rev<a} ∧
    (∀ z∈U₁,b.mulVecLin z∈U₁) ∧ (∀ f∈V₁,b.mulVecLin.dualMap f∈V₁) ∧
    (∀ z∈V₁.dualCoannihilator,(X*b-b*X-b^2).mulVecLin z∈U₁) := by
  intro b X U₁ V₁
  have hX : (diagonal x).IsLowerTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_lt hij)
  have hx := prefixMatrix_intertwine a (diagonal x) hX
  rw [prefixMatrix_diagonal] at hx
  obtain ⟨hu,hv,hq,hr⟩ := mixed_split_quotient (diagonal x).mulVecLin B.mulVecLin U V
    hBU hBV (by simpa only [← matrix_residual_linear] using hQ)
    (prefixRead a) (prefixInsert a) X.mulVecLin b.mulVecLin (prefixRead_insert a) hx
    (prefixMatrix_intertwine a B hB)
  refine ⟨prefixMatrix_lower a B hB,prefix_column_dimension a U,?_,hu,hv,?_⟩
  · exact hr.le.trans (prefix_row_dimension a V)
  · intro z hz
    rw [matrix_residual_linear]
    exact hq z hz

/-- A nonzero boundary diagonal forces the boundary of a nilpotent
vector to vanish when the earlier coordinates vanish. -/
theorem nilpotent_vector_nonzero_boundary (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (a : Fin n) (ha : B a a≠0)
    (z : Fin n → K) (hz : ∀ i<a,z i=0)
    (hn : ∃ N : ℕ,(B^N)*ᵥz=0) : z a=0 := by
  obtain ⟨N,hN⟩ := hn
  have he : ((B^N) *ᵥ z) a = (B^N) a a*z a := by
    change (∑ j, (B^N) a j*z j)=(B^N) a a*z a
    apply Finset.sum_eq_single a
    · intro j _ hja
      rcases lt_or_gt_of_ne hja with hj|hj
      · rw [hz j hj,mul_zero]
      · rw [(hB.pow N) hj,zero_mul]
    · simp
  have hd := congrFun (lower_diag_pow B hB N) a
  change (B^N) a a=(B a a)^N at hd
  rw [hN,Pi.zero_apply,hd] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha)

end
end RKResearch.Certified.Graded.Chronological
