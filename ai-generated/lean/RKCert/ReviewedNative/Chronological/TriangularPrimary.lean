module

public import RKCert.ReviewedNative.Chronological.PrimaryProjection
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NoncommRing

public section

namespace RKResearch.Certified

open Matrix Polynomial
open scoped Classical

/-- Polynomial evaluation preserves any block triangular shape. -/
theorem blockTriangular_aeval {K ι α : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (B : Matrix ι ι K) (blocks : ι → α) (hB : B.BlockTriangular blocks)
    (p : K[X]) : (aeval B p).BlockTriangular blocks := by
  let S := Matrix.blockTriangularSubalgebra K K blocks
  have h : B ∈ S := hB
  have he : (aeval (⟨B,h⟩ : S) p : Matrix ι ι K) ∈ S :=
    (aeval (⟨B,h⟩ : S) p).property
  rw [Polynomial.coe_aeval_mk_apply] at he
  exact he

/-- Compatibility lemma for the 4.34.1 matrix-block API.
Only the diagonal term survives in a lower triangular product. -/
theorem lower_diag_mul {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A B : Matrix ι ι K} (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (A*B).diag = A.diag*B.diag := by
  ext i
  simp only [diag_apply,Matrix.mul_apply,Pi.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [hB h,mul_zero]
    · rw [hA h,zero_mul]
  · simp

/-- Sylvester's rank inequality, using the kernel-of-composition
bound available in all three supported mathlib versions. -/
private theorem rank_mul_ge_compat {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι K) :
    A.rank+B.rank ≤ (A*B).rank+Fintype.card ι := by
  have hc : Module.finrank K (A.mulVecLin.comp B.mulVecLin).ker ≤
      Module.finrank K A.mulVecLin.ker + Module.finrank K B.mulVecLin.ker := by
    have hh := B.mulVecLin.lift_rank_comap_le A.mulVecLin.ker
    simp only [← Submodule.finrank_eq_rank,Cardinal.lift_natCast] at hh
    exact_mod_cast hh
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  have hab := (A.mulVecLin.comp B.mulVecLin).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at ha hb hab
  rw [← Matrix.mulVecLin_mul A B] at hab hc
  have hrank (M : Matrix ι ι K) : M.rank = Module.finrank K M.mulVecLin.range := by
    rw [M.rank_eq_finrank_range_toLin (Pi.basisFun K ι) (Pi.basisFun K ι),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  rw [hrank A,hrank B,hrank (A*B)]
  omega

theorem lower_diag_pow {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : Matrix ι ι K) (hB : B.IsLowerTriangular) (n : ℕ) :
    (B^n).diag = B.diag^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,lower_diag_mul (hB.pow n) hB,ih,pow_succ]

/-- A nilpotent triangular matrix of a finite totally ordered size
has index at most the number of coordinates. -/
theorem lower_nilpotent_index {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : Matrix ι ι K) (hB : B.IsLowerTriangular) (N : ℕ) (hnil : B^N=0) :
    B^Fintype.card ι=0 := by
  have hd : B.diag^N=0 := by rw [← lower_diag_pow B hB N,hnil,diag_zero]
  have hz (i : ι) : B i i=0 := by
    have he := congrFun hd i
    exact eq_zero_of_pow_eq_zero (by simpa [Pi.pow_apply] using he)
  have hchar : B.charpoly = X ^ Fintype.card ι := by
    rw [← charpoly_transpose B,charpoly_of_isUpperTriangular Bᵀ hB.transpose]
    simp [hz]
  have hc := aeval_self_charpoly B
  rw [hchar,map_pow,aeval_X] at hc
  exact hc

/-- The primary power on a triangular restriction of a polynomial
primary projection vanishes by the dimension of that restriction. -/
theorem lower_primary_index_card {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B P : Matrix ι ι K) (hB : B.IsLowerTriangular) (hP : P.IsLowerTriangular)
    (hPP : P*P=P) (hBP : Commute B P) (N : ℕ) (hnil : B^N*P=0) :
    (B*P)^Fintype.card ι=0 := by
  have hP' : IsIdempotentElem P := hPP
  have hn : (B*P)^(N+1)=0 := by
    rw [hBP.mul_pow,hP'.pow_succ_eq,pow_succ' B N,mul_assoc,hnil,mul_zero]
  exact lower_nilpotent_index (B*P) (hB.mul hP) (N+1) hn

/-- In a triangular polynomial primary decomposition, the complement
has diagonal 1 exactly at the nonzero diagonal entries of the original
matrix. This is the counting identity for the nonzero primary block. -/
theorem lower_primary_diag_mask {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B P R D : Matrix ι ι K)
    (hB : B.IsLowerTriangular) (hP : P.IsLowerTriangular)
    (hR : R.IsLowerTriangular) (hD : D.IsLowerTriangular)
    (hsum : P+R=1) (hinv : D*B*R=R) (N : ℕ) (hnil : B^N*P=0) (i : ι) :
    R i i = if B i i=0 then 0 else 1 := by
  classical
  by_cases hi : B i i=0
  · have he := congrArg Matrix.diag hinv
    rw [lower_diag_mul (hD.mul hB) hR, lower_diag_mul hD hB] at he
    have h := congrFun he i
    simpa [hi] using h.symm
  · have he := congrArg Matrix.diag hnil
    rw [lower_diag_mul (hB.pow N) hP,lower_diag_pow B hB N] at he
    have h := congrFun he i
    have hz : (B i i)^N * P i i=0 := by simpa [Pi.pow_apply] using h
    have hp := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero N hi)
    have hs := congrFun (congrFun hsum i) i
    simpa [hp,hi] using hs

/-- Diagonal entries of the commutator residual on a lower triangular
matrix. No assumption on the clocks or on the diagonal is needed. -/
theorem lower_residual_diag {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (x : ι → K) (B : Matrix ι ι K) (hB : B.IsLowerTriangular) (i : ι) :
    (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2) i i = -(B i i)^2 := by
  have he := congrFun (lower_diag_pow B hB 2) i
  have hd : (B^2) i i=(B i i)^2 := by simpa [Pi.pow_apply] using he
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,hd]
  rw [mul_comm (B i i) (x i),sub_self,zero_sub]

/-- Any principal minor supported on nonzero diagonal positions of
a lower triangular matrix is nonsingular. -/
theorem lower_principal_minor_nonzero {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : Matrix ι ι K) (hB : B.IsLowerTriangular) (S : Finset ι)
    (hS : ∀ i ∈ S, B i i ≠ 0) :
    (B.submatrix (fun i : S => i.val) (fun i : S => i.val)).det ≠ 0 := by
  have hT : (B.submatrix (fun i : S => i.val) (fun i : S => i.val)).IsLowerTriangular := by
    intro i j hij
    exact hB hij
  rw [Matrix.det_of_isLowerTriangular _ hT]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact hS i.val i.property

/-- Each nonzero diagonal contributes an independent pivot. -/
theorem lower_diag_card_le_rank {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : Matrix ι ι K) (hB : B.IsLowerTriangular) :
    (Finset.univ.filter fun i => B i i ≠ 0).card ≤ B.rank := by
  let S := Finset.univ.filter fun i => B i i ≠ 0
  have hd := lower_principal_minor_nonzero B hB S
    (fun i hi => (Finset.mem_filter.mp hi).2)
  calc
    S.card = (B.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank := by
      rw [rank_of_det_ne_zero hd,Fintype.card_coe]
    _ ≤ B.rank := rank_submatrix_le _ _ _

/-- The number of nonzero diagonal entries of \(B\) is a lower
bound on the rank of its commutator residual. -/
theorem lower_residual_rank_floor {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (x : ι → K) (B : Matrix ι ι K) (hB : B.IsLowerTriangular) :
    (Finset.univ.filter fun i => B i i ≠ 0).card ≤
      (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2).rank := by
  let Q := Matrix.diagonal x*B-B*Matrix.diagonal x-B^2
  have hX : (Matrix.diagonal x).IsLowerTriangular := Matrix.blockTriangular_diagonal _
  have hQ : Q.IsLowerTriangular := ((hX.mul hB).sub (hB.mul hX)).sub (hB.pow 2)
  have he : (Finset.univ.filter fun i => B i i≠0) =
      (Finset.univ.filter fun i => Q i i≠0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change B i i≠0 ↔ (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2) i i≠0
    rw [lower_residual_diag x B hB i]
    simp
  rw [he]
  exact lower_diag_card_le_rank Q hQ

/-- A triangular primary decomposition splits the rank exactly
according to the zero and nonzero diagonal positions of the matrix.
This argument uses triangular principal minors and a zero product,
not the trace or the characteristic of the field. -/
theorem lower_primary_rank_split {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B P R D : Matrix ι ι K)
    (hB : B.IsLowerTriangular) (hP : P.IsLowerTriangular)
    (hR : R.IsLowerTriangular) (hD : D.IsLowerTriangular)
    (hPP : P*P=P) (hsum : P+R=1) (hinv : D*B*R=R)
    (N : ℕ) (hnil : B^N*P=0) :
    P.rank = (Finset.univ.filter fun i => B i i=0).card ∧
    R.rank = (Finset.univ.filter fun i => B i i≠0).card := by
  have hPR : P*R=0 := by
    calc
      P*R=P*(P+R)-P*P := by noncomm_ring
      _=0 := by rw [hsum,mul_one,hPP,sub_self]
  have hsumrank : P.rank+R.rank ≤ Fintype.card ι := by
    have he := rank_mul_ge_compat P R
    rw [hPR,rank_zero,zero_add] at he
    exact he
  have hpivot : (Finset.univ.filter fun i => B i i=0).card ≤ P.rank := by
    refine (Finset.card_le_card ?_).trans (lower_diag_card_le_rank P hP)
    intro i hi
    have hz := (Finset.mem_filter.mp hi).2
    have hri := lower_primary_diag_mask B P R D hB hP hR hD hsum hinv N hnil i
    simp [hz] at hri
    have hpi := congrFun (congrFun hsum i) i
    have h1 : P i i=1 := by simpa [hri] using hpi
    simp [h1]
  have hrpivot : (Finset.univ.filter fun i => B i i≠0).card ≤ R.rank := by
    refine (Finset.card_le_card ?_).trans (lower_diag_card_le_rank R hR)
    intro i hi
    have hz := (Finset.mem_filter.mp hi).2
    have hri := lower_primary_diag_mask B P R D hB hP hR hD hsum hinv N hnil i
    simp [hz] at hri
    simp [hri]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => B i i=0)
  have hc : (Finset.univ.filter fun i => B i i=0).card +
      (Finset.univ.filter fun i => B i i≠0).card = Fintype.card ι := by
    simpa only [ne_eq,Finset.card_univ] using hcard
  omega

/-- The rank lost at every application of a square matrix is at most
its nullity. The bound holds for an arbitrary initial matrix. -/
theorem rank_le_power_rank_loss {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι]
    (B P : Matrix ι ι K) (k : ℕ) :
    P.rank ≤ (B^k*P).rank + k*(Fintype.card ι-B.rank) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := rank_le_card_width B
    have he := rank_mul_ge_compat B (B^k*P)
    rw [←mul_assoc,←pow_succ'] at he
    have hstep : (B^k*P).rank ≤ (B^(k+1)*P).rank + (Fintype.card ι-B.rank) := by omega
    rw [Nat.succ_mul]
    omega

/-- Dimension of a lower triangular primary split is bounded by the
zero-primary index times the nullity of the original operator, plus
the rank of its commutator residual. This has the precise form used
in the weak triangular window argument. -/
theorem lower_primary_dimension_bound {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (x : ι → K) (B P R D : Matrix ι ι K)
    (hB : B.IsLowerTriangular) (hP : P.IsLowerTriangular)
    (hR : R.IsLowerTriangular) (hD : D.IsLowerTriangular)
    (hPP : P*P=P) (hsum : P+R=1) (hinv : D*B*R=R)
    (k : ℕ) (hkill : B^k*P=0) :
    Fintype.card ι ≤ k*(Fintype.card ι-B.rank) +
      (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2).rank := by
  obtain ⟨hp,hr⟩ := lower_primary_rank_split B P R D hB hP hR hD hPP hsum hinv k hkill
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => B i i=0)
  have hc : P.rank+R.rank=Fintype.card ι := by
    rw [hp,hr]
    simpa only [ne_eq,Finset.card_univ] using hcard
  have hRrank : R.rank≤(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2).rank := by
    rw [hr]
    exact lower_residual_rank_floor x B hB
  have hPrank := rank_le_power_rank_loss B P k
  rw [hkill,rank_zero,zero_add] at hPrank
  omega

/-- The weak-triangular window dimension estimate once the primary
residual vanishings with threshold \(r\) have been established.
The matrix rank formulation is equivalent to using nullity in
the original dimension estimate. -/
theorem lower_dimension_of_primary_residual {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (x : ι → K) (B P R D : Matrix ι ι K) (r N : ℕ)
    (hB : B.IsLowerTriangular) (hP : P.IsLowerTriangular)
    (hR : R.IsLowerTriangular) (hD : D.IsLowerTriangular)
    (hPP : P*P=P) (hsum : P+R=1) (hBP : Commute B P)
    (hDL : D*B*R=R) (hDR : R*B*D=R) (hnil : B^N*P=0)
    (hr : ((r+1 : ℕ):K)≠0)
    (hQr : ∀ m ≥ r, (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)*B^m*P=0)
    (hQl : ∀ m ≥ r, P*B^m*(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)=0)
    (hQ : ∀ h k : ℕ, r ≤ h+k →
      P*B^h*(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)*B^k*P=0) :
    Fintype.card ι ≤ (r+2)*(Fintype.card ι-B.rank) +
      (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2).rank := by
  have h := primary_index_bound x B P R D r N hPP hsum hBP hDL hDR hnil hr hQr hQl hQ
  have hP' : IsIdempotentElem P := hPP
  rw [hBP.mul_pow,hP'.pow_eq (by omega : r+2≠0)] at h
  exact lower_primary_dimension_bound x B P R D hB hP hR hD hPP hsum hDL (r+2) h

end RKResearch.Certified
