module

public import RKCert.ReviewedNative.Chronological.InvariantClockQuotient
public import RKCert.ReviewedNative.Chronological.PrimaryTransport

public section

namespace RKResearch.Certified.Graded.Chronological

open Module
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]

/-- Powers of an operator intertwine any linear quotient or inclusion. -/
theorem end_pow_intertwine
    (A : End K E) (B : End K F) (S : E →ₗ[K] F)
    (h : S.comp A=B.comp S) (k : ℕ) (z : E) :
    S ((A^k) z)=(B^k) (S z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply]
    have he := LinearMap.congr_fun h ((A^k) z)
    change S (A ((A^k) z))=B (S ((A^k) z)) at he
    rw [he,ih]

/-- Zero-primary index is subadditive along an invariant subspace and
its quotient. Only the projected powers and the kernel action are
needed, so the lemma also applies without a splitting assumption. -/
theorem primary_index_quotient_add
    (B P : End K E) (b p : End K F) (π : E →ₗ[K] F)
    (hB : π.comp B=b.comp π) (hP : π.comp P=p.comp π)
    (k l : ℕ) (hkp : b^k*p=0)
    (hW : ∀ z∈π.ker, (B^l) z=0) :
    B^(l+k)*P=0 := by
  apply LinearMap.ext
  intro z
  have hh (y : E) : π (P y)=p (π y) := LinearMap.congr_fun hP y
  have hz : (B^k) (P z)∈π.ker := by
    apply LinearMap.mem_ker.mpr
    rw [end_pow_intertwine B b π hB k (P z),hh,← End.mul_apply,hkp]
    rfl
  change (B^(l+k)) (P z)=0
  rw [pow_add,End.mul_apply,hW _ hz]

/-- An invariant subspace on which B is injective contributes
nothing to the zero-primary index. -/
theorem primary_index_quotient_injective
    (B P : End K E) (b p : End K F) (π : E →ₗ[K] F)
    (hB : π.comp B=b.comp π) (hP : π.comp P=p.comp π)
    (k N : ℕ) (hkp : b^k*p=0) (hN : B^N*P=0)
    (hW : ∀ z∈π.ker, B z=0 → z=0) :
    B^k*P=0 := by
  have hk (z : E) : (B^k) (P z)∈π.ker := by
    apply LinearMap.mem_ker.mpr
    rw [end_pow_intertwine B b π hB k (P z)]
    have hh : π (P z)=p (π z) := LinearMap.congr_fun hP z
    rw [hh,← End.mul_apply,hkp]
    rfl
  have hs (z : E) (hz : z∈π.ker) : B z∈π.ker := by
    apply LinearMap.mem_ker.mpr
    have hb : π (B z)=b (π z) := LinearMap.congr_fun hB z
    rw [hb,LinearMap.mem_ker.mp hz,map_zero]
  have hinj (m : ℕ) (z : E) (hz : z∈π.ker) (h : (B^m) z=0) : z=0 := by
    induction m generalizing z with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ,End.mul_apply] at h
      exact hW z hz (ih (B z) (hs z hz) h)
  apply LinearMap.ext
  intro z
  change (B^k) (P z)=0
  apply hinj N _ (hk z)
  have he : (B^N) (P z)=0 := LinearMap.congr_fun hN z
  rw [← End.mul_apply,← pow_add,add_comm N k,pow_add,End.mul_apply,he,map_zero]

end RKResearch.Certified.Graded.Chronological

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem quotientCompression_mulVecLin (W : Submodule K (Fin n → K))
    (B : Matrix (Fin n) (Fin n) K) :
    (quotientCompression W B).mulVecLin=(keptRead W).comp (B.mulVecLin.comp (keptInsert W)) := by
  apply (Pi.basisFun K (keptCoordinates W)).ext
  intro j
  rw [Pi.basisFun_apply]
  ext i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,LinearMap.comp_apply,keptInsert_single]
  rfl

theorem quotientCompression_intertwine (W : Submodule K (Fin n → K))
    (B : Matrix (Fin n) (Fin n) K)
    (hInv : ∀ v∈W,B.mulVecLin v∈W) :
    (keptRead W).comp B.mulVecLin=(quotientCompression W B).mulVecLin.comp (keptRead W) := by
  apply LinearMap.ext
  intro z
  have hk : z-keptInsert W (keptRead W z)∈(keptRead W).ker := by
    rw [LinearMap.mem_ker,map_sub,keptRead_insert,sub_self]
  have hW : z-keptInsert W (keptRead W z)∈W := (keptRead_ker W).le hk
  have hz : B.mulVecLin (z-keptInsert W (keptRead W z))∈(keptRead W).ker :=
    (keptRead_ker W).ge (hInv _ hW)
  have he := LinearMap.mem_ker.mp hz
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [quotientCompression_mulVecLin]
  exact he

/-- An invariant kernel on which B is injective costs no
nilpotent-vector index in a quotient. -/
theorem nilpotent_vector_quotient_of_injective {K E F : Type*}
    [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (B : End K E) (b : End K F) (π : E →ₗ[K] F)
    (hB : π.comp B=b.comp π) (k : ℕ)
    (hq : ∀ z : F, (∃ N : ℕ,(b^N) z=0) → (b^k) z=0)
    (hW : ∀ z∈π.ker,B z=0 → z=0)
    (z : E) (hz : ∃ N : ℕ,(B^N) z=0) :
    (B^k) z=0 := by
  obtain ⟨N,hN⟩ := hz
  have hn : (b^N) (π z)=0 := by
    rw [← end_pow_intertwine B b π hB N z,hN,map_zero]
  have hk : (B^k) z∈π.ker := by
    apply LinearMap.mem_ker.mpr
    rw [end_pow_intertwine B b π hB k z,hq _ ⟨N,hn⟩]
  have hinv (v : E) (hv : v∈π.ker) : B v∈π.ker := by
    apply LinearMap.mem_ker.mpr
    have hb : π (B v)=b (π v) := LinearMap.congr_fun hB v
    rw [hb,LinearMap.mem_ker.mp hv,map_zero]
  have hzero (m : ℕ) (v : E) (hv : v∈π.ker) (hm : (B^m) v=0) : v=0 := by
    induction m generalizing v with
    | zero => simpa using hm
    | succ m ih =>
      rw [pow_succ,End.mul_apply] at hm
      exact hW _ hv (ih _ (hinv _ hv) hm)
  have he : (B^N) ((B^k) z)=0 := by
    rw [← End.mul_apply,← pow_add,add_comm N k,pow_add,End.mul_apply,hN,map_zero]
  exact hzero N _ hk he

/-- The quotient nilpotent-vector threshold lifts with cost at most
one when the invariant kernel is either killed or injective under B. -/
theorem nilpotent_vector_quotient_one {K E F : Type*}
    [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (B : End K E) (b : End K F) (π : E →ₗ[K] F)
    (hB : π.comp B=b.comp π) (k : ℕ)
    (hq : ∀ z : F, (∃ N : ℕ,(b^N) z=0) → (b^k) z=0)
    (hW : (∀ z∈π.ker,B z=0) ∨ (∀ z∈π.ker,B z=0 → z=0))
    (z : E) (hz : ∃ N : ℕ,(B^N) z=0) :
    (B^(k+1)) z=0 := by
  rw [pow_succ',End.mul_apply]
  rcases hW with h|h
  · obtain ⟨N,hN⟩ := hz
    have hn : (b^N) (π z)=0 := by
      rw [← end_pow_intertwine B b π hB N z,hN,map_zero]
    apply h
    apply LinearMap.mem_ker.mpr
    rw [end_pow_intertwine B b π hB k z,hq _ ⟨N,hn⟩]
  · rw [nilpotent_vector_quotient_of_injective B b π hB k hq h z hz,map_zero]

theorem matrix_residual_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X B : Matrix ι ι K) :
    (X*B-B*X-B^2).mulVecLin=commutatorResidual X.mulVecLin B.mulVecLin := by
  apply LinearMap.ext
  intro v
  change (X*B-B*X-B^2)*ᵥ v =
    X *ᵥ (B *ᵥ v)-B *ᵥ (X *ᵥ v)-B *ᵥ (B *ᵥ v)
  simp only [Matrix.mulVec_mulVec,Matrix.sub_mulVec,pow_two]

/-- Actual chronological reduction of the separated last-pivot
case. The compressed pair is lower triangular/diagonal, has the
mixed residual property with one fewer column dimension and the
same row dimension, and its nilpotent-vector threshold lifts with
cost at most one. -/
theorem separated_last_pivot_reduce
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (a : coordinatePivots U) (ha : ∀ i : coordinatePivots U, i.val≤a.val)
    (hV : ∀ j : reverseRowPivots V, j.val.rev<a.val)
    (hBU : ∀ v∈U, B.mulVecLin v∈U)
    (hBV : ∀ f∈V, B.mulVecLin.dualMap f∈V)
    (hQ : ∀ v∈V.dualCoannihilator, (diagonal x*B-B*diagonal x-B^2).mulVecLin v∈U) :
    let W := clockOrbit (diagonal x).mulVecLin (reducedPivotBasis U a).val
    let b := quotientCompression W B
    let X := diagonal (fun i : keptCoordinates W => x i.val)
    let U₁ := U.map (keptRead W)
    let V₁ := V.map (keptInsert W).dualMap
    b.IsLowerTriangular ∧ finrank K U₁<finrank K U ∧
    finrank K V₁=finrank K V ∧
    (∀ z∈U₁,b.mulVecLin z∈U₁) ∧
    (∀ f∈V₁,b.mulVecLin.dualMap f∈V₁) ∧
    (∀ z∈V₁.dualCoannihilator,(X*b-b*X-b^2).mulVecLin z∈U₁) ∧
    (∀ k : ℕ, (∀ z, (∃ N : ℕ,(b.mulVecLin^N) z=0) → (b.mulVecLin^k) z=0) →
      ∀ z, (∃ N : ℕ,(B.mulVecLin^N) z=0) → (B.mulVecLin^(k+1)) z=0) := by
  intro W b X U₁ V₁
  obtain ⟨hw,hWV,hXW,hBW,hzero,hinj⟩ :=
    separated_last_pivot_hull x B hB U V a ha hV hBU hQ
  have hker : (keptRead W).ker≤V.dualCoannihilator := (keptRead_ker W).le.trans hWV
  have hs : (keptRead W).comp (keptInsert W)=LinearMap.id := by
    ext v
    exact congrFun (keptRead_insert W _) _
  have hX : (keptRead W).comp (diagonal x).mulVecLin=X.mulVecLin.comp (keptRead W) := by
    have he := quotientCompression_intertwine W (diagonal x) hXW
    rw [quotientCompression_clock] at he
    exact he
  have hb : (keptRead W).comp B.mulVecLin=b.mulVecLin.comp (keptRead W) :=
    quotientCompression_intertwine W B hBW
  have hq : ∀ z∈V.dualCoannihilator, commutatorResidual (diagonal x).mulVecLin B.mulVecLin z∈U := by
    intro z hz
    rw [← matrix_residual_linear]
    exact hQ z hz
  obtain ⟨hU₁,hV₁,hQ₁⟩ := invariant_clock_quotient
    (diagonal x).mulVecLin B.mulVecLin U V hBU hBV hq
    (keptRead W) (keptInsert W) X.mulVecLin b.mulVecLin hker hs hX hb
  have hn : (reducedPivotBasis U a).val≠0 := by
    intro he
    have he' := congrFun he a.val
    simp [reducedPivotBasis_read] at he'
  have hdrop : finrank K U₁<finrank K U :=
    invariant_clock_quotient_column_drop U (keptRead W) _ (reducedPivotBasis U a).property
      (LinearMap.mem_ker.mp ((keptRead_ker W).ge hw)) hn
  refine ⟨quotientCompression_lower W B hB,hdrop,
    invariant_clock_quotient_row_dimension V (keptRead W) (keptInsert W) hker hs,
    hU₁,hV₁,?_,?_⟩
  · intro z hz
    rw [matrix_residual_linear]
    exact hQ₁ z hz
  · intro k hk z hz
    apply nilpotent_vector_quotient_one B.mulVecLin b.mulVecLin (keptRead W) hb k hk _ z hz
    by_cases h : B a.val a.val=0
    · exact Or.inl (fun v hv => hzero h v ((keptRead_ker W).le hv))
    · exact Or.inr (fun v hv => hinj h v ((keptRead_ker W).le hv))

end
end RKResearch.Certified.Graded.Chronological
