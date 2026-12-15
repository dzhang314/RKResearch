module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega

public section

/-! # Polynomial minor losses at sampled ranks

A constant column basis adapted to the specialized kernel exposes all
zero factors at once. No coefficient or derivative tests are needed.
The sample theorem counts the full nullity loss, not just one root. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem adapted_columns (A : Matrix ι ι K) :
    ∃ B : Matrix ι ι K, IsUnit B ∧ ∃ S : Finset ι,
      S.card = finrank K A.mulVecLin.ker ∧ ∀ i j, j ∈ S → (A * B) i j = 0 := by
  classical
  let P := A.mulVecLin.ker
  obtain ⟨Q,h⟩ := P.exists_isCompl
  let p := Module.finBasis K P
  let q := Module.finBasis K Q
  let G := (p.prod q).map (Submodule.prodEquivOfIsCompl P Q h)
  let e : Fin (finrank K P) ⊕ Fin (finrank K Q) ≃ ι :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis G).symm.trans (finrank_fintype_fun_eq_card _))
  let b := G.reindex e
  let B : Matrix ι ι K := Matrix.of fun i j => b j i
  let f : Fin (finrank K P) ↪ ι := ⟨fun i => e (Sum.inl i),e.injective.comp Sum.inl_injective⟩
  refine ⟨B,?_,Finset.univ.map f,by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin],?_⟩
  · exact Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr b.linearIndependent)
  intro i j hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
  have col : B.col (f k) = (p k : ι → K) := by
    change b (e (Sum.inl k)) = _
    simp [b,G]
  exact congrFun (by
    rw [Matrix.col_mul_eq_mulVec_col,col,← Matrix.mulVecLin_apply]
    exact LinearMap.mem_ker.mp (p k).property :
    (A * B).col (f k) = 0) i

private theorem det_sample_factor (P : Matrix ι ι K[X]) (a : K) (S : Finset ι)
    (zero : ∀ i j, j ∈ S → (P i j).eval a = 0) :
    (X-C a)^S.card ∣ P.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  calc
    (X-C a)^S.card ∣ ∏ j ∈ S, P (σ j) j := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => dvd_iff_isRoot.mpr (zero _ _ hj))
    _ ∣ ∏ j, P (σ j) j := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

/-- The specialized nullity lower bounds the multiplicity of the
corresponding linear factor of any square polynomial minor. -/
theorem sample_kernel_pow_dvd_det (P : Matrix ι ι K[X]) (a : K) :
    (X-C a)^(finrank K (P.map (evalRingHom a)).mulVecLin.ker) ∣ P.det := by
  obtain ⟨A,unit,S,card,vanish⟩ := adapted_columns (P.map (evalRingHom a))
  let Q := P * A.map C
  have compare : Q.map (evalRingHom a) = P.map (evalRingHom a) * A := by
    rw [show Q = P * A.map C from rfl, Matrix.map_mul]
    congr 1
    ext i j
    simp
  have zero (i j) (hj : j ∈ S) : (Q i j).eval a = 0 :=
    (congrFun (congrFun compare i) j).trans (vanish i j hj)
  have factor := det_sample_factor Q a S zero
  have h : IsUnit (C A.det) := IsUnit.map C ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  rw [card,show Q.det = P.det * C A.det by
    rw [show Q = P * A.map C from rfl,Matrix.det_mul]
    exact congrArg (P.det * ·) ((C.map_det A).symm)] at factor
  exact h.dvd_mul_right.mp factor

/-- The powers paid at distinct finite samples divide the same minor
simultaneously. Their product can be removed from every cofactor. -/
theorem sample_factors_dvd_minor (P : Matrix ι ι K[X]) (D : Finset K) :
    (∏ a ∈ D, (X-C a)^(finrank K (P.map (evalRingHom a)).mulVecLin.ker)) ∣ P.det := by
  refine Finset.prod_dvd_of_coprime (fun a _ b _ h => ?_) (fun a _ => sample_kernel_pow_dvd_det P a)
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

/-- All distinct sampled values can be charged at their full nullity
against a nonzero determinant. In particular an endpoint with higher
nullity contributes that many roots even if the other samples are
only known to be singular. -/
theorem sum_sample_kernels_le_minor_degree (P : Matrix ι ι K[X]) (D : Finset K)
    (nonzero : P.det ≠ 0) :
    (∑ a ∈ D, finrank K (P.map (evalRingHom a)).mulVecLin.ker) ≤ P.det.natDegree := by
  have bound := natDegree_le_of_dvd (sample_factors_dvd_minor P D) nonzero
  rw [natDegree_prod _ _ (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a))] at bound
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using bound

/-- At infinity the variable rows contribute their linear coefficient,
and the constant shift rows remain unchanged. -/
@[expose] def affineLeading {κ : Type*} (P : Matrix ι κ K[X]) (R : Finset ι) : Matrix ι κ K :=
  Matrix.of fun i j => (P i j).coeff (if i ∈ R then 1 else 0)

private theorem mixed_det_bound (P : Matrix ι ι K[X]) (R S : Finset ι)
    (deg : ∀ i j, (P i j).natDegree ≤ if i ∈ R ∧ j ∉ S then 1 else 0)
    (zero : ∀ i j, i ∉ R → j ∈ S → P i j = 0)
    (nonzero : P.det ≠ 0) :
    P.det.natDegree + S.card ≤ R.card := by
  classical
  let H (σ : Equiv.Perm ι) := R.map σ.symm.toEmbedding
  have mem (σ : Equiv.Perm ι) (j : ι) : j ∈ H σ ↔ σ j ∈ R := by
    constructor
    · intro hh
      obtain ⟨a,ha,e⟩ := Finset.mem_map.mp hh
      rwa [←e,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    · intro h
      exact Finset.mem_map.mpr ⟨σ j,h,σ.symm_apply_apply j⟩
  have kill (σ : Equiv.Perm ι) (bad : ¬S ⊆ H σ) : (∏ j, P (σ j) j)=0 := by
    obtain ⟨j,hs,hj⟩ := Finset.not_subset.mp bad
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero _ _ (fun h => hj ((mem σ j).mpr h)) hs)
  have width : S.card ≤ R.card := by
    by_contra! wide
    apply nonzero
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    rw [kill σ (fun h => not_le_of_gt wide (by simpa only [H,Finset.card_map] using Finset.card_le_card h)),
      mul_zero]
  have budget (σ : Equiv.Perm ι) : (∏ j, P (σ j) j).natDegree ≤ R.card - S.card := by
    by_cases live : S ⊆ H σ
    · have hc := Finset.card_sdiff_of_subset live
      rw [show (H σ).card = R.card by simp [H]] at hc
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ j, if j ∈ H σ \ S then 1 else 0 := by
          apply Finset.sum_le_sum
          intro j _
          simpa only [Finset.mem_sdiff,mem] using deg (σ j) j
        _ = R.card - S.card := by
          rw [←hc]
          simp
          congr 1
          ext i
          simp
    · simp [kill σ live]
  have bound : P.det.natDegree ≤ R.card - S.card := by
    rw [Matrix.det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine natDegree_mul_le.trans ?_
    have b := budget σ
    simpa only [natDegree_intCast,zero_add] using b
  exact (Nat.add_le_add_right bound _).trans_eq (Nat.sub_add_cancel width)

omit [DecidableEq ι] in
private theorem mul_const_coeff (P : Matrix ι ι K[X]) (A : Matrix ι ι K) (i j : ι) (n : ℕ) :
    ((P * A.map C) i j).coeff n = (P.map (fun a => a.coeff n) * A) i j := by
  simp [Matrix.mul_apply,Polynomial.coeff_mul_C]

/-- Allow one degree for each variable row, then subtract the nullity
of the specialization at infinity. The constant rows do not use a
degree, and they are kept intact in the leading specialization. -/
theorem affine_minor_degree_loss (P : Matrix ι ι K[X]) (R : Finset ι)
    (degree : ∀ i j, (P i j).natDegree ≤ if i ∈ R then 1 else 0)
    (nonzero : P.det ≠ 0) :
    P.det.natDegree + finrank K (affineLeading P R).mulVecLin.ker ≤ R.card := by
  obtain ⟨A,unit,J,card,vanish⟩ := adapted_columns (affineLeading P R)
  let Q := P * A.map C
  have scaled : Q.det = P.det * C A.det := by
    rw [show Q = P * A.map C from rfl, Matrix.det_mul]
    exact congrArg (P.det * ·) (C.map_det A).symm
  have u : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have nz : Q.det ≠ 0 := scaled ▸ mul_ne_zero nonzero (C_ne_zero.mpr u)
  have raw (i j) : (Q i j).natDegree ≤ if i ∈ R then 1 else 0 := by
    change (∑ t, P i t * C (A t j)).natDegree ≤ _
    apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_mul_C_le _ _).trans (degree i t)
  have lead (i j) (hj : j ∈ J) : (Q i j).coeff (if i ∈ R then 1 else 0)=0 :=
    (mul_const_coeff P A i j _).trans (vanish i j hj)
  have small (i j) (hj : j ∈ J) : (Q i j).natDegree ≤ 0 := by
    by_cases hi : i ∈ R
    · have b := raw i j
      have l := lead i j hj
      simp only [hi,ite_true] at b l
      by_contra! p
      have h : (Q i j).natDegree = 1 := le_antisymm b p
      have nz : Q i j ≠ 0 := by intro z; rw [z,natDegree_zero] at h; exact Nat.zero_ne_one h
      exact (leadingCoeff_ne_zero.mpr nz) (by rwa [leadingCoeff,h])
    · simpa only [hi,ite_false] using raw i j
  have bound (i j) : (Q i j).natDegree ≤ if i ∈ R ∧ j ∉ J then 1 else 0 := by
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ J
      · simpa only [hi,hj,not_true_eq_false,and_false,ite_false] using small i j hj
      · simpa only [hi,hj,not_false_eq_true,and_true,ite_true] using raw i j
    · simpa only [hi,false_and,ite_false] using raw i j
  have zero (i j) (hi : i ∉ R) (hj : j ∈ J) : Q i j = 0 := by
    have z := lead i j hj
    simp only [hi,ite_false] at z
    rw [eq_C_of_natDegree_le_zero (small i j hj),z,C_0]
  have loss := mixed_det_bound Q R J bound zero nz
  rw [scaled,mul_comm,natDegree_C_mul u,card] at loss
  exact loss

/-- Shared degree budget for a shifted-chain minor: count nullity at
all distinct finite samples and at the mixed leading specialization.
A total above the number of variable rows forces an identically zero
determinant. -/
theorem affine_minor_sample_budget (P : Matrix ι ι K[X]) (R : Finset ι) (D : Finset K)
    (degree : ∀ i j, (P i j).natDegree ≤ if i ∈ R then 1 else 0)
    (nonzero : P.det ≠ 0) :
    (∑ a ∈ D, finrank K (P.map (evalRingHom a)).mulVecLin.ker) +
      finrank K (affineLeading P R).mulVecLin.ker ≤ R.card :=
  (Nat.add_le_add_right (sum_sample_kernels_le_minor_degree P D nonzero) _).trans
    (affine_minor_degree_loss P R degree nonzero)

omit [DecidableEq ι] in
/-- Deleting rows cannot raise rank; restricting the column set loses
at most the number of columns omitted from the original nullity. -/
theorem submatrix_kernel_loss {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β K) (r : ι → α) (c : ι ↪ β) :
    finrank K A.mulVecLin.ker - (Fintype.card β - Fintype.card ι) ≤
      finrank K (A.submatrix r c).mulVecLin.ker := by
  have full := A.mulVecLin.finrank_range_add_finrank_ker
  have minor := (A.submatrix r c).mulVecLin.finrank_range_add_finrank_ker
  have order := A.rank_submatrix_le r c
  have width := Fintype.card_le_of_injective c c.injective
  rw [← Matrix.rank,finrank_fintype_fun_eq_card] at full minor
  omega

/-- Common finite factors inherited by every square minor of the
same column count, independently of the chosen rows and columns. -/
theorem subminor_sample_factors_dvd {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β K[X]) (D : Finset K) (r : ι → α) (c : ι ↪ β) :
    let loss := Fintype.card β - Fintype.card ι
    (∏ a ∈ D, (X-C a)^(finrank K (P.map (evalRingHom a)).mulVecLin.ker - loss)) ∣
      (P.submatrix r c).det := by
  intro loss
  exact (Finset.prod_dvd_prod_of_dvd _ _ (fun a _ =>
    pow_dvd_pow _ (submatrix_kernel_loss (P.map (evalRingHom a)) r c))).trans
    (sample_factors_dvd_minor (P.submatrix r c) D)

/-- A square minor of a rectangular chain matrix inherits the finite
and infinite rank losses of the entire matrix, up to its dropped
columns. All selected constant rows are still free of degree cost. -/
theorem affine_subminor_sample_budget {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : Matrix α β K[X]) (R : Finset α) (D : Finset K) (r : ι → α) (c : ι ↪ β)
    (degree : ∀ i j, (P i j).natDegree ≤ if i ∈ R then 1 else 0)
    (nonzero : (P.submatrix r c).det ≠ 0) :
    let S := Finset.univ.filter (fun i => r i ∈ R)
    let loss := Fintype.card β - Fintype.card ι
    (∑ a ∈ D, (finrank K (P.map (evalRingHom a)).mulVecLin.ker - loss)) +
      (finrank K (affineLeading P R).mulVecLin.ker - loss) ≤ S.card := by
  intro S loss
  let Q := P.submatrix r c
  have ctrl (i j) : (Q i j).natDegree ≤ if i ∈ S then 1 else 0 := by
    simpa only [Q,Matrix.submatrix_apply,S,Finset.mem_filter,Finset.mem_univ,true_and] using degree (r i) (c j)
  have budget := affine_minor_sample_budget Q S D ctrl nonzero
  have comp : affineLeading Q S = (affineLeading P R).submatrix r c := by
    ext i j
    change (P (r i) (c j)).coeff (if i ∈ S then 1 else 0) =
      (P (r i) (c j)).coeff (if r i ∈ R then 1 else 0)
    simp [S]
  apply le_trans _ budget
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro a _
    exact submatrix_kernel_loss (P.map (evalRingHom a)) r c
  · rw [comp]
    exact submatrix_kernel_loss (affineLeading P R) r c

end RKResearch.Certified.Graded.Chronological
