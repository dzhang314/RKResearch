module
public import RKCert.ReviewedNative.Chronological.InterleavedPivotThreshold

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

abbrev intervalCoordinates (a b : ℕ) (n : ℕ) := {i : Fin n // a ≤ i.val ∧ i.val < b}

def intervalMatrix (a b : ℕ) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (intervalCoordinates a b n) (intervalCoordinates a b n) K :=
  B.submatrix Subtype.val Subtype.val

theorem intervalMatrix_lower (a b : ℕ) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) : (intervalMatrix a b B).IsLowerTriangular := fun _ _ h=>hB h

theorem intervalMatrix_mul (a b : ℕ) (B C : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (hC : C.IsLowerTriangular) :
    intervalMatrix a b (B*C)=intervalMatrix a b B*intervalMatrix a b C := by
  ext i j
  change (∑ k : Fin n,B i.val k*C k j.val)=
    ∑ k : intervalCoordinates a b n,B i.val k.val*C k.val j.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Fin n=>a ≤ k.val ∧ k.val < b)) (by simp)
    (fun k=>B i.val k*C k j.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hk' : ¬(a ≤ k.val ∧ k.val < b) := by simpa using hk
  by_cases hka : k.val < a
  · have hkj : k<j.val := by have := j.property.1; exact Fin.lt_def.mpr (by omega)
    rw [hC hkj,mul_zero]
  · have hik : i.val < k := by
      have hi := i.property.2
      exact Fin.lt_def.mpr (by omega)
    rw [hB hik,zero_mul]

theorem intervalMatrix_diag (a b : ℕ) (x : Fin n→K) :
    intervalMatrix a b (diagonal x)=diagonal (fun i=>x i.val) :=
  Matrix.submatrix_diagonal _ _ Subtype.val_injective

theorem intervalMatrix_residual (a b : ℕ) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) :
    intervalMatrix a b (diagonal x*B-B*diagonal x-B^2)=
    diagonal (fun i=>x i.val)*intervalMatrix a b B-intervalMatrix a b B*diagonal (fun i=>x i.val)-
      (intervalMatrix a b B)^2 := by
  have hx : (diagonal x).IsLowerTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_lt hij)
  change intervalMatrix a b (diagonal x*B)-intervalMatrix a b (B*diagonal x)-
    intervalMatrix a b (B^2)=_
  rw [pow_two,pow_two,intervalMatrix_mul a b _ _ hx hB,intervalMatrix_mul a b _ _ hB hx,
    intervalMatrix_mul a b _ _ hB hB,intervalMatrix_diag]

/-- The arbitrary ordered-index version of the commutator-square
zero lemma, by order-preserving reindexing. -/
theorem ordered_lower_square_of_diagonal_commutator {ι : Type*}
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] (x : ι→K) (B : Matrix ι ι K)
    (hB : B.IsLowerTriangular) (hQ : diagonal x*B-B*diagonal x-B^2=0) : B^2=0 := by
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let E := Matrix.reindexAlgEquiv K K e.toEquiv
  have hh := congrArg E hQ
  rw [map_sub,map_sub,map_mul,map_mul,map_pow,map_zero] at hh
  have he : E (diagonal x)=diagonal (fun i=>x (e.symm i)) :=
    Matrix.submatrix_diagonal_equiv _ _
  rw [he,sub_eq_zero] at hh
  have hb : (E B).IsLowerTriangular := by
    intro i j hij
    exact hB (e.symm.strictMono hij)
  have h := lower_square_of_diagonal_commutator _ (E B) (fun _ _ h=>hb h) hh
  apply E.injective
  rw [map_pow,map_zero]
  exact h

/-- A contiguous interval without chronological independent residual
rows has zero principal residual. -/
theorem pivot_gap_residual_zero (Q : Matrix (Fin n) (Fin n) K) (hQ : Q.IsLowerTriangular)
    (a b : ℕ) (hgap : ∀ i∈pivots (K:=K) Q.row, a ≤ i.val → i.val < b → False) :
    intervalMatrix a b Q=0 := by
  ext i j
  have hi : i.val∉pivots (K:=K) Q.row := fun h=>hgap i.val h i.property.1 i.property.2
  have hdep : Q.row i.val∈earlier (K:=K) Q.row i.val := by
    by_contra h
    exact hi ((mem_pivots Q.row i.val).mpr h)
  rw [earlier_eq_pivot_span] at hdep
  let Z := (LinearMap.proj j.val : (Fin n→K)→ₗ[K] K).ker
  have hle : Submodule.span K (Q.row '' {l | l∈pivots (K:=K) Q.row ∧ l < i.val})≤Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,⟨hl,hli⟩,rfl⟩
    change Q l j.val=0
    have hla : l.val < a := by
      by_contra h
      exact hgap l hl (le_of_not_gt h) (lt_trans hli i.property.2)
    have hlj : l < j.val := by have := j.property.1; exact Fin.lt_def.mpr (by omega)
    exact hQ hlj
  exact hle hdep


/-- Two primitive applications traverse an interval containing no
chronological independent residual row. -/
theorem pivot_gap_advance (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (a b : ℕ)
    (Q : Matrix (Fin n) (Fin n) K) (hQ : Q=diagonal x*B-B*diagonal x-B^2)
    (hgap : ∀ i∈pivots (K:=K) Q.row,a ≤ i.val → i.val < b → False)
    (z : Fin n→K) (hz : ∀ i : Fin n,i.val < a → z i=0) :
    ∀ i : Fin n,i.val < b → (B^2*ᵥz) i=0 := by
  have hx : (diagonal x).IsLowerTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_lt hij)
  have hQL : Q.IsLowerTriangular := by rw [hQ]; exact (hx.mul hB).sub (hB.mul hx) |>.sub (hB.pow 2)
  have hzero := pivot_gap_residual_zero Q hQL a b hgap
  rw [hQ,intervalMatrix_residual a b x B hB] at hzero
  have hsq := ordered_lower_square_of_diagonal_commutator _
    (intervalMatrix a b B) (intervalMatrix_lower a b B hB) hzero
  have hsq' : intervalMatrix a b (B^2)=0 := by
    rw [pow_two,intervalMatrix_mul a b B B hB hB,← pow_two,hsq]
  intro i hi
  change ∑ j, (B^2) i j*z j=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hja : j.val < a
  · rw [hz j hja,mul_zero]
  · by_cases hij : i < j
    · rw [(hB.pow 2) hij,zero_mul]
    · have hia : a ≤ i.val := by
        have he : j.val ≤ i.val := le_of_not_gt hij
        omega
      have hjb : j.val < b := by
        have he : j.val ≤ i.val := le_of_not_gt hij
        omega
      have h := congrFun (congrFun hsq' ⟨i,hia,hi⟩) ⟨j,le_of_not_gt hja,hjb⟩
      change (B^2) i j=0 at h
      rw [h,zero_mul]

/-- The monic linear factor at a singleton pivot traverses that
coordinate, regardless of its diagonal value. -/
theorem pivot_singleton_advance (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (p : Fin n) (z : Fin n→K) (hz : ∀ i : Fin n,i.val < p.val→z i=0) :
    ∀ i : Fin n,i.val < p.val+1 → (aeval B (X-C (B p p))*ᵥz) i=0 := by
  have hz' : z∈chronologicalSuffix p := hz
  intro i hi
  rw [map_sub,aeval_X,aeval_C,Matrix.sub_mulVec,Pi.sub_apply,
    Matrix.algebraMap_eq_diagonal,Matrix.mulVec_diagonal]
  change (B*ᵥz) i-B p p*z i=0
  rcases lt_or_eq_of_le (show i≤p from by omega) with hh|rfl
  · have he := chronologicalSuffix_lower B hB p z hz' i hh
    rw [show (B*ᵥz) i=0 from he,hz i hh,mul_zero,sub_zero]
  · rw [show (B*ᵥz) i=B i i*z i from chronologicalSuffix_boundary B hB i z hz',sub_self]


/-- A monic annihilator on every chronological suffix. Each remaining
pivot costs one linear factor and at most one square-zero gap;
the last gap costs at most two further degrees. -/
theorem rankOnly_suffix_annihilator
    (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (Q : Matrix (Fin n) (Fin n) K) (hQ : Q=diagonal x*B-B*diagonal x-B^2)
    (a : ℕ) :
    ∃ p : K[X],p.Monic ∧ p.natDegree≤3*((pivots (K:=K) Q.row).filter (fun i=>a ≤ i.val)).card+2 ∧
      ∀ z : Fin n→K,(∀ i : Fin n,i.val < a→z i=0)→(aeval B p)*ᵥz=0 := by
  generalize hm : ((pivots (K:=K) Q.row).filter (fun i=>a ≤ i.val)).card=m
  induction m using Nat.strong_induction_on generalizing a
  rename_i m ih
  let S := (pivots (K:=K) Q.row).filter (fun i=>a ≤ i.val)
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    have hp : p∈S := Finset.min'_mem _ _
    obtain ⟨hpQ,hap⟩ := Finset.mem_filter.mp hp
    have hgap : ∀ i∈pivots (K:=K) Q.row,a ≤ i.val→i.val < p.val→False := by
      intro i hi hai hip
      have hiS : i∈S := Finset.mem_filter.mpr ⟨hi,hai⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ hiS)) hip
    have hnext : (pivots (K:=K) Q.row).filter (fun i=>p.val+1 ≤ i.val)=S.erase p := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_erase]
      change _ ↔ i≠p ∧ i∈(pivots (K:=K) Q.row).filter (fun i=>a ≤ i.val)
      rw [Finset.mem_filter]
      constructor
      · intro ⟨hi,hip⟩
        exact ⟨by intro he; subst i; omega,hi,by omega⟩
      · intro ⟨hne,hi,hai⟩
        have hpi := Finset.min'_le S i (Finset.mem_filter.mpr ⟨hi,hai⟩)
        have hlt : p < i := lt_of_le_of_ne hpi (Ne.symm hne)
        exact ⟨hi,by omega⟩
    have hcard : ((pivots (K:=K) Q.row).filter (fun i=>p.val+1 ≤ i.val)).card=m-1 := by
      rw [hnext,Finset.card_erase_of_mem hp]
      exact congrArg (fun k : ℕ=>k-1) hm
    have hmpos : 0<m := by rw [← hm]; exact Finset.card_pos.mpr hS
    obtain ⟨f,hf,hdeg,hann⟩ := ih (m-1) (by omega) (p.val+1) hcard
    let g : K[X] := X-C (B p p)
    let h : K[X] := X^2
    have hg : g.Monic := monic_X_sub_C _
    have hh : h.Monic := monic_X.pow _
    have hdg : g.natDegree=1 := natDegree_X_sub_C _
    have hdh : h.natDegree=2 := by simp [h]
    refine ⟨f*g*h,(hf.mul hg).mul hh,?_,?_⟩
    · rw [Monic.natDegree_mul (hf.mul hg) hh,Monic.natDegree_mul hf hg,hdg,hdh]
      omega
    · intro z hz
      rw [map_mul,map_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      have h' : (aeval B h)*ᵥz=B^2*ᵥz := by simp [h]
      rw [h']
      apply hann
      exact pivot_singleton_advance B hB p (B^2*ᵥz)
        (pivot_gap_advance x B hB a p.val Q hQ hgap z hz)
  · refine ⟨X^2,monic_X.pow _,by simp,?_⟩
    intro z hz
    have hgap : ∀ i∈pivots (K:=K) Q.row,a ≤ i.val→i.val < n→False := by
      intro i hi hai _
      exact hS ⟨i,Finset.mem_filter.mpr ⟨hi,hai⟩⟩
    rw [map_pow,aeval_X]
    funext i
    exact pivot_gap_advance x B hB a n Q hQ hgap z hz i i.isLt

theorem residual_row_pivots_card (Q : Matrix (Fin n) (Fin n) K) :
    (pivots (K:=K) Q.row).card=Q.rank := by
  have hspan : Submodule.span K (Set.range (fun i : pivots (K:=K) Q.row=>Q.row i.val))=
    Submodule.span K (Set.range Q.row) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_pivot_span Q.row i
  rw [Q.rank_eq_finrank_span_row,← hspan,finrank_span_eq_card (pivots_independent Q.row),Fintype.card_coe]

/-- The weak-triangular rank-only annihilator degree is at most
three times the residual rank plus two, in every characteristic. -/
theorem rankOnly_annihilator (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) :
    ∃ p : K[X],p.Monic ∧ p.natDegree≤3*(diagonal x*B-B*diagonal x-B^2).rank+2 ∧
      aeval B p=0 := by
  let Q := diagonal x*B-B*diagonal x-B^2
  obtain ⟨p,hp,hd,hann⟩ := rankOnly_suffix_annihilator x B hB Q rfl 0
  have hcard : ((pivots (K:=K) Q.row).filter (fun i=>0 ≤ i.val)).card=Q.rank := by
    rw [Finset.filter_true_of_mem (fun _ _=>Nat.zero_le _),residual_row_pivots_card]
  rw [hcard] at hd
  refine ⟨p,hp,hd,?_⟩
  ext i j
  have h := congrFun (hann (Pi.single j 1) (by omega)) i
  rw [Matrix.mulVec_single_one] at h
  exact h

end
end RKResearch.Certified.Graded.Chronological
