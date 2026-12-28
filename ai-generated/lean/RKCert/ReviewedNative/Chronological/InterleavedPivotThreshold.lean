module
public import RKCert.ReviewedNative.Chronological.InvariantPivotThreshold
import Mathlib.Tactic.NoncommRing

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem reflectMatrix_add (A B : Matrix (Fin n) (Fin n) K) :
    reflectMatrix (A+B)=reflectMatrix A+reflectMatrix B := rfl

theorem reflectMatrix_aeval (B : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    reflectMatrix (aeval B p)=aeval (reflectMatrix B) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,reflectMatrix_add,hp,hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,reflectMatrix_mul,reflectMatrix_pow]
    have hc : reflectMatrix (algebraMap K (Matrix (Fin n) (Fin n) K) c)=
      algebraMap K (Matrix (Fin n) (Fin n) K) c := by
      ext i j
      simp only [reflectMatrix_apply,Matrix.algebraMap_matrix_apply]
      by_cases h : i=j
      · simp [h]
      · simp [h,show j.rev≠i.rev from fun hh => h ((Fin.rev_inj.mp hh).symm)]
    rw [hc]
    exact (Algebra.commutes c ((reflectMatrix B)^k)).symm

theorem reflectMatrix_zero : reflectMatrix (0 : Matrix (Fin n) (Fin n) K)=0 := rfl

/-- The reversed dual representative of a last-pivot row is supported
in the corresponding suffix of the reflected physical chronology. -/
theorem reflected_row_suffix (V : Submodule K (Dual K (Fin n → K)))
    (j : reverseRowPivots V) :
    reflectRow.symm (reverseRowBasis V j).val∈chronologicalSuffix j.val := by
  intro i hi
  rw [reflectRow_symm_coordinate]
  exact reverseRowBasis_suffix_zero V j i.rev (Fin.rev_lt_rev.mpr hi)

theorem reflected_pivot_card (V : Submodule K (Dual K (Fin n → K))) (a : Fin n) :
    Fintype.card {i : coordinatePivots (V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap) // a ≤ i.val} =
    Fintype.card {i : reverseRowPivots V // a ≤ i.val} := by
  rw [reflected_column_pivots V]

/-- The row factor from the reduced last-pivot basis is annihilated
by the primary operator after its surviving reverse-pivot count. -/
theorem reverse_pivot_primary_threshold (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (V : Submodule K (Dual K (Fin n → K)))
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V) (j : reverseRowPivots V)
    (p : K[X]) (N k : ℕ) (hn : B^N*aeval B p=0)
    (hk : Fintype.card {i : reverseRowPivots V // j.val ≤ i.val}≤k) :
    (B^k*aeval B p).mulVecLin.dualMap (reverseRowBasis V j).val=0 := by
  let U₁ := V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap
  let w := reflectRow.symm (reverseRowBasis V j).val
  have hU₁ : ∀ z∈U₁,(reflectMatrix B).mulVecLin z∈U₁ := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨B.mulVecLin.dualMap f,hBV f hf,?_⟩
    apply reflectRow.injective
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,reflectRow_intertwine,
      LinearEquiv.apply_symm_apply]
  have hc : Commute B (aeval B p) := by
    simpa only [Polynomial.aeval_X] using (Commute.all (X : K[X]) p).map (aeval B)
  have hN : (reflectMatrix B)^N*aeval (reflectMatrix B) p=0 := by
    rw [← reflectMatrix_pow,← reflectMatrix_aeval,← reflectMatrix_mul,(hc.pow_left N).eq.symm,hn,
      reflectMatrix_zero]
  have hcount : Fintype.card {i : coordinatePivots U₁ // j.val ≤ i.val}≤k :=
    (reflected_pivot_card V j.val).le.trans hk
  have hw : w∈U₁ := Submodule.mem_map_of_mem (reverseRowBasis V j).property
  have he := suffix_primary_threshold (reflectMatrix B) (reflectMatrix_lower B hB) U₁ hU₁
    j.val p N k hN hcount w hw (reflected_row_suffix V j)
  rw [← reflectMatrix_aeval,← reflectMatrix_pow,← reflectMatrix_mul] at he
  change (reflectMatrix (B^k*aeval B p)).mulVecLin w=0 at he
  have hf := congrArg (reflectRow (K:=K) (n:=n)) he
  rw [reflectRow_intertwine,map_zero] at hf
  change (B^k*aeval B p).mulVecLin.dualMap (reflectRow w)=0 at hf
  rw [show reflectRow w=(reverseRowBasis V j).val from reflectRow.apply_symm_apply _] at hf
  exact hf


/-- The mixed nilpotent threshold at a specified dimension budget.
This is the proposition used in the strong induction, independent
of physical matrix size. -/
def MixedThreshold (K : Type*) [Field K] (r : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K))),
    finrank K U+finrank K V=r →
    B.IsLowerTriangular →
    (∀ z∈U,B.mulVecLin z∈U) →
    (∀ f∈V,B.mulVecLin.dualMap f∈V) →
    (∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U) →
    ∀ z,(∃ N : ℕ,(B.mulVecLin^N) z=0) → (B.mulVecLin^(r+2)) z=0

theorem matrix_mulVecLin_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) (k : ℕ) : (B^k).mulVecLin=B.mulVecLin^k := by
  induction k with
  | zero => simp; rfl
  | succ k ih => rw [pow_succ,pow_succ,Matrix.mulVecLin_mul,ih]; rfl

theorem end_pow_zero_mono {E : Type*} [AddCommGroup E] [Module K E]
    (B : End K E) (z : E) (m k : ℕ) (hm : (B^m) z=0) (hmk : m≤k) :
    (B^k) z=0 := by
  rw [← Nat.sub_add_cancel hmk,pow_add,Module.End.mul_apply,hm,map_zero]

/-- Invoke the smaller-budget mixed theorem on a literal prefix.
The two pivot counts (not physical prefix size) suffice. -/
theorem prefix_threshold_of_smaller
    (r k : ℕ) (ih : ∀ r'<r,MixedThreshold K r')
    (a : Fin n) (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (V : Submodule K (Dual K (Fin n → K)))
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (hsmall : Fintype.card {i : coordinatePivots U // i.val<a}+
      Fintype.card {j : reverseRowPivots V // j.val.rev<a}<r)
    (hk : Fintype.card {i : coordinatePivots U // i.val<a}+
      Fintype.card {j : reverseRowPivots V // j.val.rev<a}+2≤k) :
    ∀ z,(∃ N : ℕ,((prefixMatrix a B).mulVecLin^N) z=0) →
      ((prefixMatrix a B).mulVecLin^k) z=0 := by
  let b := prefixMatrix a B
  let y : prefixCoordinates a→K := fun i=>x i.val
  let U₁ := U.map (prefixRead a)
  let V₁ := (V ⊓ (prefixRead a).dualMap.range).map (prefixInsert a).dualMap
  obtain ⟨hb,hu,hv,hu₁,hv₁,hq₁⟩ := prefix_mixed a x B hB U V hBU hBV hQ
  change finrank K U₁≤_ at hu
  change finrank K V₁≤_ at hv
  let e := (Fintype.orderIsoFinOfCardEq (prefixCoordinates a) rfl).symm
  obtain ⟨hb₂,hu₂,hv₂,hU,hV,hQ₂,hlift⟩ :=
    ordered_reindex_mixed e y b hb U₁ V₁ hu₁ hv₁ hq₁
  have hbudget : finrank K U₁+finrank K V₁<r := by omega
  have h := ih (finrank K U₁+finrank K V₁) hbudget
  intro z hz
  apply end_pow_zero_mono b.mulVecLin z (finrank K U₁+finrank K V₁+2) k _ (by omega)
  apply hlift
  · exact h _ _ _ _ _ (by omega) hb₂ hU hV hQ₂
  · exact hz

/-- Boundary support is enough to annihilate a row once the preceding
prefix has reached its nilpotent threshold. -/
theorem prefix_supported_row_threshold (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (a : Fin n) (u : Fin n → K)
    (hu : ∀ i, a < i → u i=0) (ha : B a a=0 → u a=0)
    (P : Matrix (Fin n) (Fin n) K) (N k : ℕ) (hn : B^N*P=0)
    (hprefix : ∀ z,(∃ m : ℕ,((prefixMatrix a B).mulVecLin^m) z=0) →
      ((prefixMatrix a B).mulVecLin^k) z=0) :
    u ᵥ* (B^k*P)=0 := by
  have htest (v : Fin n → K) : u ⬝ᵥ ((B^k*P)*ᵥv)=0 := by
    let z := P*ᵥv
    let w := (B^k)*ᵥz
    have hzn : (B.mulVecLin^N) z=0 := by
      rw [← matrix_mulVecLin_pow]
      change B^N*ᵥ(P*ᵥv)=0
      rw [Matrix.mulVec_mulVec,hn,Matrix.zero_mulVec]
    have hpre : prefixRead a w=0 := by
      have hπ := prefixMatrix_intertwine a B hB
      have hN : ((prefixMatrix a B).mulVecLin^N) (prefixRead a z)=0 := by
        rw [← end_pow_intertwine _ _ _ hπ N z,hzn,map_zero]
      have hk := hprefix _ ⟨N,hN⟩
      rw [← end_pow_intertwine _ _ _ hπ k z,← matrix_mulVecLin_pow] at hk
      exact hk
    have hw : ∀ i<a,w i=0 := fun i hi=> congrFun hpre ⟨i,hi⟩
    have hwn : (B^N)*ᵥw=0 := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec,← pow_add,add_comm,pow_add,← Matrix.mulVec_mulVec]
      rw [← matrix_mulVecLin_pow] at hzn
      change (B^N)*ᵥz=0 at hzn
      rw [hzn,Matrix.mulVec_zero]
    change u ⬝ᵥ ((B^k*P)*ᵥv)=0
    rw [← Matrix.mulVec_mulVec]
    change ∑ i,u i*w i=0
    apply Finset.sum_eq_zero
    intro i _
    rcases lt_trichotomy i a with hi|rfl|hi
    · rw [hw i hi,mul_zero]
    · by_cases h : B i i=0
      · rw [ha h,zero_mul]
      · rw [nilpotent_vector_nonzero_boundary B hB i h w hw ⟨N,hwn⟩,mul_zero]
    · rw [hu i hi,zero_mul]
  funext i
  have hh := htest (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec,dotProduct_single_one] at hh
  exact hh


theorem reflect_row_vecMul (M : Matrix (Fin n) (Fin n) K) (w : Fin n → K) (i : Fin n) :
    ((fun j => w j.rev) ᵥ* reflectMatrix M) i=(M*ᵥw) i.rev := by
  change (∑ j : Fin n,w j.rev*M i.rev j.rev)=(∑ j : Fin n,M i.rev j*w j)
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.revPerm,mul_comm]

theorem reflected_prefix_column_count
    (V : Submodule K (Dual K (Fin n → K))) (a : Fin n) :
    Fintype.card {i : coordinatePivots (V.map reflectRow.symm.toLinearMap) // i.val < a} =
    Fintype.card {i : reverseRowPivots V // i.val < a} := by
  rw [reflected_column_pivots V]

theorem reflected_prefix_row_count
    (U : Submodule K (Fin n → K)) (a : Fin n) :
    Fintype.card {j : reverseRowPivots (U.map reflectRow.toLinearMap) // j.val.rev < a} =
    Fintype.card {j : coordinatePivots U // j.val.rev < a} := by
  rw [reflected_row_pivots U]

/-- The complementary retained-column factor uses the reflected
strict prefix, with the boundary test transported by reflection. -/
theorem suffix_supported_column_threshold
    (r k : ℕ) (ih : ∀ r'<r,MixedThreshold K r')
    (a : Fin n) (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (V : Submodule K (Dual K (Fin n → K)))
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (hsmall : Fintype.card {i : reverseRowPivots V // i.val < a}+
      Fintype.card {j : coordinatePivots U // j.val.rev < a}<r)
    (hk : Fintype.card {i : reverseRowPivots V // i.val < a}+
      Fintype.card {j : coordinatePivots U // j.val.rev < a}+2≤k)
    (w : Fin n → K) (hw : ∀ i<a.rev,w i=0) (ha : B a.rev a.rev=0 → w a.rev=0)
    (P : Matrix (Fin n) (Fin n) K) (N : ℕ) (hn : B^N*P=0) (hc : Commute B P) :
    (P*B^k)*ᵥw=0 := by
  let U₁ := V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap
  let V₁ := U.map (reflectRow (K:=K) (n:=n)).toLinearMap
  obtain ⟨_,_,hU₁,hV₁,hQ₁⟩ := reflectMatrix_mixed B _ U V hBU hBV hQ
  rw [reflectMatrix_residual] at hQ₁
  have hsmall₁ : Fintype.card {i : coordinatePivots U₁ // i.val<a}+
      Fintype.card {j : reverseRowPivots V₁ // j.val.rev<a}<r := by
    dsimp [U₁,V₁]
    rw [reflected_prefix_column_count,reflected_prefix_row_count]
    exact hsmall
  have hk₁ : Fintype.card {i : coordinatePivots U₁ // i.val<a}+
      Fintype.card {j : reverseRowPivots V₁ // j.val.rev<a}+2≤k := by
    dsimp [U₁,V₁]
    rw [reflected_prefix_column_count,reflected_prefix_row_count]
    exact hk
  have hpre := prefix_threshold_of_smaller r k ih a (fun i=>-x i.rev) (reflectMatrix B)
    (reflectMatrix_lower B hB) U₁ V₁ hU₁ hV₁ hQ₁ hsmall₁ hk₁
  have hN : (reflectMatrix B)^N*reflectMatrix P=0 := by
    rw [← reflectMatrix_pow,← reflectMatrix_mul,(hc.pow_left N).eq.symm,hn,reflectMatrix_zero]
  have he := prefix_supported_row_threshold (reflectMatrix B) (reflectMatrix_lower B hB)
    a (fun i=>w i.rev) (fun i hi=>hw i.rev (Fin.rev_lt_rev.mpr hi)) ha
    (reflectMatrix P) N k hN hpre
  rw [← reflectMatrix_pow,← reflectMatrix_mul] at he
  funext i
  have h := congrFun he i.rev
  rw [reflect_row_vecMul,Fin.rev_rev] at h
  exact h


theorem dualMap_zero_vecMul (M : Matrix (Fin n) (Fin n) K) (f : Dual K (Fin n → K))
    (h : M.mulVecLin.dualMap f=0) : (fun i=>f (Pi.single i 1)) ᵥ* M=0 := by
  have hrow : (fun i=>f (Pi.single i 1))=(dotProductEquiv K (Fin n)).symm f := by rfl
  rw [hrow]
  funext i
  have hf := LinearMap.congr_fun h (Pi.single i 1)
  change f (M*ᵥPi.single i 1)=0 at hf
  have he : dotProductEquiv K (Fin n) ((dotProductEquiv K (Fin n)).symm f)=f :=
    LinearEquiv.apply_symm_apply _ _
  rw [← he] at hf
  change ((dotProductEquiv K (Fin n)).symm f) ⬝ᵥ (M*ᵥPi.single i 1)=0 at hf
  rw [Matrix.dotProduct_mulVec,dotProduct_single_one] at hf
  exact hf

/-- The three residual vanishings, directly for rank-one matrices. -/
theorem rankOne_residual_vanishings {ι : Type*} [Fintype ι]
    (B P Q : Matrix (Fin n) (Fin n) K)
    (w l : ι → Fin n → K) (a b : ι → ℕ) (r : ℕ)
    (hQ : Q=∑ i,vecMulVec (w i) (l i))
    (ha : ∀ i,a i≤r) (hb : ∀ i,b i≤r) (hab : ∀ i,a i+b i≤r+1)
    (hL : ∀ i k,a i≤k → (P*B^k)*ᵥw i=0)
    (hR : ∀ i k,b i≤k → l i ᵥ* (B^k*P)=0) :
    (∀ m≥r,Q*B^m*P=0) ∧ (∀ m≥r,P*B^m*Q=0) ∧
    (∀ h k : ℕ,r≤h+k → P*B^h*Q*B^k*P=0) := by
  constructor
  · intro m hm
    rw [hQ,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_assoc,Matrix.vecMulVec_mul,hR i m ((hb i).trans hm),Matrix.vecMulVec_zero]
  constructor
  · intro m hm
    rw [hQ,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_vecMulVec,hL i m ((ha i).trans hm),Matrix.zero_vecMulVec]
  · intro h k hk
    rw [hQ,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : a i≤h
    · rw [Matrix.mul_vecMulVec,hL i h hi,Matrix.zero_vecMulVec,zero_mul,zero_mul]
    · have hj : b i≤k := by have := hab i; omega
      rw [show P*B^h*vecMulVec (w i) (l i)*B^k*P=
          (P*B^h)*(vecMulVec (w i) (l i)*(B^k*P)) by noncomm_ring,
        Matrix.vecMulVec_mul,hR i k hj,Matrix.vecMulVec_zero,mul_zero]

theorem pivot_card_partition {ι : Type*} [Fintype ι] (f : ι→Fin n) (a : Fin n) :
    Fintype.card {i // f i < a}+Fintype.card {i // a ≤ f i}=Fintype.card ι := by
  have h := Fintype.card_subtype_compl (fun i=> f i < a)
  have he : Fintype.card {i // a ≤ f i}=Fintype.card {i // ¬f i < a} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i=> ⟨not_lt_of_ge,le_of_not_gt⟩)
  rw [he,h]
  have := Fintype.card_subtype_le (fun i=>f i < a)
  omega

theorem pivot_prefix_strict_count {ι : Type*} [Fintype ι] (f : ι→Fin n) (a : Fin n)
    (j : ι) (hj : a≤f j) : Fintype.card {i // f i < a}<Fintype.card ι := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro h
  obtain ⟨i,hi⟩ := h j
  exact (not_lt_of_ge hj) (hi ▸ i.property)


/-- The interleaved budget identity: the retained-side suffix and
strict-prefix counts partition its pivots; an opposite witness
removes at least one more from the strict prefix. -/
theorem interleaved_pivot_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι→Fin n) (g : κ→Fin n) (i : ι) (j : κ) (hij : f i≤g j) (r : ℕ)
    (hr : Fintype.card ι+Fintype.card κ=r) :
    let a := Fintype.card {k // f i≤f k}
    let p := Fintype.card {k // f k<f i}+Fintype.card {l // g l<f i}
    p<r ∧ a≤r ∧ p+2≤r ∧ a+(p+2)≤r+1 := by
  intro a p
  have hp := pivot_card_partition f (f i)
  have hf := pivot_prefix_strict_count f (f i) i le_rfl
  have hg := pivot_prefix_strict_count g (f i) j hij
  dsimp [a,p]
  omega

/-- Interleaved first/last pivot placement gives the three primary
residual vanishings, using smaller-budget prefixes only. -/
theorem interleaved_residual_vanishings
    (r : ℕ) (ih : ∀ r'<r,MixedThreshold K r')
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (V : Submodule K (Dual K (Fin n → K)))
    (hr : finrank K U+finrank K V=r)
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (hUV : ∀ i : coordinatePivots U, ∃ j : reverseRowPivots V,i.val≤j.val.rev)
    (hVU : ∀ j : reverseRowPivots V, ∃ i : coordinatePivots U,j.val ≤ i.val.rev)
    (p : K[X]) (N : ℕ) (hn : B^N*aeval B p=0) :
    let P := aeval B p
    let Q := diagonal x*B-B*diagonal x-B^2
    (∀ m≥r,Q*B^m*P=0) ∧ (∀ m≥r,P*B^m*Q=0) ∧
    (∀ h k : ℕ,r≤h+k → P*B^h*Q*B^k*P=0) := by
  intro P Q
  let T := Q-pivotColumnPart U Q
  let f : coordinatePivots U → Fin n := fun i=>i.val
  let g : reverseRowPivots V → Fin n := fun j=>j.val
  let α (i : coordinatePivots U) := Fintype.card {k // i.val ≤ f k}
  let β (i : coordinatePivots U) := Fintype.card {k // f k < i.val}+
    Fintype.card {j // (g j).rev < i.val}+2
  let γ (j : reverseRowPivots V) := Fintype.card {l // g l < j.val}+
    Fintype.card {i // (f i).rev < j.val}+2
  let δ (j : reverseRowPivots V) := Fintype.card {l // j.val ≤ g l}
  have hcard : Fintype.card (coordinatePivots U)+Fintype.card (reverseRowPivots V)=r := by
    rw [Fintype.card_coe,Fintype.card_coe,pivotResidual_term_count,hr]
  have hαβ (i : coordinatePivots U) : α i≤r ∧ β i≤r ∧ α i+β i≤r+1 := by
    obtain ⟨j,hj⟩ := hUV i
    exact (interleaved_pivot_budget f (fun j=>(g j).rev) i j hj r hcard).2
  have hγδ (j : reverseRowPivots V) : γ j≤r ∧ δ j≤r ∧ γ j+δ j≤r+1 := by
    obtain ⟨i,hi⟩ := hVU j
    obtain ⟨_,ha,hb,hab⟩ := interleaved_pivot_budget g (fun i=>(f i).rev) j i hi r (by omega)
    exact ⟨hb,ha,by change δ j+γ j≤r+1 at hab; omega⟩
  have hsmallU (i : coordinatePivots U) :
      Fintype.card {k : coordinatePivots U // k.val < i.val}+
      Fintype.card {j : reverseRowPivots V // j.val.rev < i.val}<r := by
    obtain ⟨j,hj⟩ := hUV i
    exact (interleaved_pivot_budget f (fun j=>(g j).rev) i j hj r hcard).1
  have hsmallV (j : reverseRowPivots V) :
      Fintype.card {l : reverseRowPivots V // l.val < j.val}+
      Fintype.card {i : coordinatePivots U // i.val.rev < j.val}<r := by
    obtain ⟨i,hi⟩ := hVU j
    exact (interleaved_pivot_budget g (fun i=>(f i).rev) j i hi r (by omega)).1
  have hX : (diagonal x).IsLowerTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_lt hij)
  have hQL : Q.IsLowerTriangular := (hX.mul hB).sub (hB.mul hX) |>.sub (hB.pow 2)
  have hBdiag (a : Fin n) (ha : B a a=0) : Q a a=0 := by
    change (diagonal x*B-B*diagonal x-B^2) a a=0
    rw [lower_residual_diag x B hB a,ha]
    simp
  have hc : Commute B P := by
    simpa only [P,Polynomial.aeval_X] using (Commute.all (X : K[X]) p).map (aeval B)
  let w : coordinatePivots U ⊕ reverseRowPivots V → Fin n → K :=
    Sum.elim (fun i=>(reducedPivotBasis U i).val) (fun j=>T.col j.val.rev)
  let l : coordinatePivots U ⊕ reverseRowPivots V → Fin n → K :=
    Sum.elim (fun i=>Q.row i.val) (fun j i=>(reverseRowBasis V j).val (Pi.single i 1))
  let a : coordinatePivots U ⊕ reverseRowPivots V→ℕ := Sum.elim α γ
  let b : coordinatePivots U ⊕ reverseRowPivots V→ℕ := Sum.elim β δ
  apply rankOne_residual_vanishings B P Q w l a b r
  · rw [Fintype.sum_sum_type]
    exact pivotResidual_decomposition U V Q hQ
  · intro i
    cases i with
    | inl i => exact (hαβ i).1
    | inr j => exact (hγδ j).1
  · intro i
    cases i with
    | inl i => exact (hαβ i).2.1
    | inr j => exact (hγδ j).2.1
  · intro i
    cases i with
    | inl i => exact (hαβ i).2.2
    | inr j => exact (hγδ j).2.2
  · intro i k hk
    cases i with
    | inl i => exact suffix_pivot_primary_threshold B hB U hBU i p N k hn hk
    | inr j =>
      exact suffix_supported_column_threshold r k ih j.val x B hB U V hBU hBV hQ
        (hsmallV j) hk (T.col j.val.rev)
        (fun i hi=>pivotResidual_column_support U Q hQL _ _ (Or.inl hi))
        (fun h=>pivotResidual_column_support U Q hQL _ _ (Or.inr ⟨rfl,hBdiag _ h⟩))
        P N hn hc
  · intro i k hk
    cases i with
    | inl i =>
      exact prefix_supported_row_threshold B hB i.val (Q.row i.val)
        (fun j hj=>pivotColumnPart_row_support U Q hQL i j (Or.inl hj))
        (fun h=>pivotColumnPart_row_support U Q hQL i i.val (Or.inr ⟨rfl,hBdiag _ h⟩))
        P N k hn (prefix_threshold_of_smaller r k ih i.val x B hB U V hBU hBV hQ
          (hsmallU i) hk)
    | inr j =>
      exact dualMap_zero_vecMul _ _ (reverse_pivot_primary_threshold B hB V hBV j p N k hn hk)


theorem mixed_reduction_threshold (B : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (ih : ∀ r'<r,MixedThreshold K r') (h : HasMixedReduction B r) :
    ∀ z,(∃ N : ℕ,(B.mulVecLin^N) z=0) → (B.mulVecLin^(r+2)) z=0 := by
  obtain ⟨m,x,b,U,V,hb,hr,hU,hV,hQ,hlift⟩ := h
  let r' := finrank K U+finrank K V
  have hsmall := ih r' hr m x b U V rfl hb hU hV hQ
  intro z hz
  exact end_pow_zero_mono B.mulVecLin z (r'+2+1) (r+2)
    (hlift (r'+2) hsmall z hz) (by dsimp [r']; omega)

/-- Strong induction on the two-dimensional mixed residual budget.
The physical size is not an induction parameter. -/
theorem mixed_nilpotent_threshold (r : ℕ)
    (hchar : ∀ j : ℕ,0<j → j≤r+1 → (j:K)≠0) : MixedThreshold K r := by
  induction r using Nat.strong_induction_on
  rename_i r ih
  have ih' (r' : ℕ) (hr' : r'<r) : MixedThreshold K r' :=
    ih r' hr' (fun j hj hle => hchar j hj (by omega))
  intro n x B U V hr hB hBU hBV hQ
  by_cases hs : ∃ a : coordinatePivots U, ∀ j : reverseRowPivots V,j.val.rev < a.val
  · obtain ⟨a,ha⟩ := hs
    have hne : (coordinatePivots U).Nonempty := ⟨a.val,a.property⟩
    let b : coordinatePivots U := ⟨_,Finset.max'_mem _ hne⟩
    have hb (i : coordinatePivots U) : i.val≤b.val := Finset.le_max' _ _ i.property
    have hV (j : reverseRowPivots V) : j.val.rev<b.val := (ha j).trans_le (hb a)
    apply mixed_reduction_threshold B r ih'
    rw [← hr]
    exact separated_last_pivot_reduce_fin x B hB U V b hb hV hBU hBV hQ
  by_cases ht : ∃ a : reverseRowPivots V, ∀ i : coordinatePivots U,i.val.rev < a.val
  · obtain ⟨a,ha⟩ := ht
    have hne : (reverseRowPivots V).Nonempty := ⟨a.val,a.property⟩
    let b : reverseRowPivots V := ⟨_,Finset.max'_mem _ hne⟩
    have hb (i : reverseRowPivots V) : i.val≤b.val := Finset.le_max' _ _ i.property
    have hU (i : coordinatePivots U) : b.val.rev < i.val := by
      have he := Fin.rev_lt_rev.mpr ((ha i).trans_le (hb a))
      simpa using he
    apply mixed_reduction_threshold B r ih'
    rw [← hr]
    exact separated_first_pivot_reduce_fin x B hB U V b hb hU hBU hBV hQ
  have hUV (i : coordinatePivots U) : ∃ j : reverseRowPivots V,i.val≤j.val.rev := by
    by_contra h
    exact hs ⟨i,fun j=>lt_of_not_ge (fun hle=>h ⟨j,hle⟩)⟩
  have hVU (j : reverseRowPivots V) : ∃ i : coordinatePivots U,j.val ≤ i.val.rev := by
    by_contra h
    exact ht ⟨j,fun i=>lt_of_not_ge (fun hle=>h ⟨i,hle⟩)⟩
  obtain ⟨N,p,u,v,hPP,hPR,hBP,hDL,hDR,hn⟩ := matrix_primary_projection B
  let P := aeval B p
  let R := aeval B u
  let D := aeval B v
  have hBR : Commute B R := by
    simpa only [R,Polynomial.aeval_X] using (Commute.all (X : K[X]) u).map (aeval B)
  obtain ⟨hQr,hQl,hQa⟩ := interleaved_residual_vanishings r ih' x B hB U V hr
    hBU hBV hQ hUV hVU p N hn
  have he := primary_index_bound x B P R D r N hPP hPR hBP hDL hDR hn
    (hchar (r+1) (by omega) le_rfl) hQr hQl hQa
  have hPP' : IsIdempotentElem P := hPP
  rw [hBP.mul_pow,hPP'.pow_eq (by omega : r+2≠0)] at he
  intro z hz
  simp_rw [← matrix_mulVecLin_pow] at hz ⊢
  exact (primary_nilpotent_vector_equiv B P R D N (r+2) hPR hBR hDL hn).mp he z hz


/-- The complete weak-triangular mixed-window estimate, with
no primary projection or pivot hypotheses left to assume. -/
theorem mixed_window_rank_bound_sharp
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (hB : B.IsLowerTriangular)
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (r : ℕ) (hr : finrank K U+finrank K V=r)
    (hchar : ∀ j : ℕ,0<j → j≤r+1 → (j:K)≠0) :
    n≤(r+2)*(n-B.rank)+(diagonal x*B-B*diagonal x-B^2).rank := by
  obtain ⟨N,p,u,v,hPP,hPR,hBP,hDL,hDR,hn⟩ := matrix_primary_projection B
  let P := aeval B p
  let R := aeval B u
  let D := aeval B v
  have hBR : Commute B R := by
    simpa only [R,Polynomial.aeval_X] using (Commute.all (X : K[X]) u).map (aeval B)
  have hkill : B^(r+2)*P=0 := by
    apply (primary_nilpotent_vector_equiv B P R D N (r+2) hPR hBR hDL hn).mpr
    intro z hz
    have ht := mixed_nilpotent_threshold r hchar n x B U V hr hB hBU hBV hQ
    simp_rw [← matrix_mulVecLin_pow] at ht
    exact ht z hz
  have h := lower_primary_dimension_bound x B P R D hB
    (blockTriangular_aeval B OrderDual.toDual hB p)
    (blockTriangular_aeval B OrderDual.toDual hB u)
    (blockTriangular_aeval B OrderDual.toDual hB v)
    hPP hPR hDL (r+2) hkill
  rw [Fintype.card_fin] at h
  exact h

/-- The complete weak-triangular mixed-window estimate, with
no primary projection or pivot hypotheses left to assume. -/
theorem mixed_window_rank_bound
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (hB : B.IsLowerTriangular)
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (r : ℕ) (hr : finrank K U+finrank K V=r)
    (hchar : ∀ j : ℕ,0<j → j≤r+1 → (j:K)≠0) :
    n≤(r+2)*(n-B.rank)+r := by
  let Q := diagonal x*B-B*diagonal x-B^2
  have hrank : Q.rank=finrank K Q.mulVecLin.range := by
    rw [Q.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _),
      Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  have hqr : Q.rank≤r := by
    rw [hrank,← hr]
    exact residual_rank_le_two_spaces Q.mulVecLin U V hQ
  exact (mixed_window_rank_bound_sharp x B U V hB hBU hBV hQ r hr hchar).trans
    (Nat.add_le_add_left hqr _)

end
end RKResearch.Certified.Graded.Chronological
