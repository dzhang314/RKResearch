module

public import RKCert.ReviewedNative.Chronological.BandRank
public import Mathlib.Data.Nat.Choose.Basic
public import RKCert.ReviewedNative.Chronological.AnchoredFlag
public import RKCert.ReviewedNative.RowAnnihilator
import Lean.Elab.Tactic.Omega

public section

/-! # Anchored width from the two images of a residual band -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse
open scoped Matrix

variable {K : Type*} [Field K] {d g e r : ℕ}

/-- Row graph on the first i coordinates with e further coordinates
allowed in the transported row. -/
@[expose] noncomputable def rowGraph {n : ℕ} (T : (Fin n → K) →ₗ[K] (Fin n → K)) (e i : ℕ) :
    Submodule K (Fin n → K) :=
  rowPrefix K n i ⊓ (rowPrefix K n (i+e)).comap T

/-- Exact form of the row witness shared by the width estimate and the
plateau analysis. In particular the prefix rank κ is not just a lower
estimate: its source and primitive image have equal dimensions. -/
structure AnchoredRows {n : ℕ} (g e : ℕ) (x : Fin n → K)
    (T B : (Fin n → K) →ₗ[K] (Fin n → K)) (R C Y : Submodule K (Fin n → K)) : Prop where
  yc : Y ≤ C
  loss : finrank K C ≤ finrank K Y + g
  anchor : ¬ rowPrefix K n 1 ≤ C
  clock : ∀ u ∈ Y, T (x * u) = x * T u - u
  recover : ∀ u ∈ C, B (T u) = u
  image : ∀ i, rowGraph T e i ⊓ C = (rowPrefix K n (i+e) ⊓ R).map B
  rank : ∀ i, finrank K (rowGraph T e i ⊓ C : Submodule K (Fin n → K)) =
    finrank K (rowPrefix K n (i+e) ⊓ R : Submodule K (Fin n → K))
  first : ∀ i, 0 < i + min e 1 →
    finrank K (rowPrefix K n (i + min e 1) ⊓ Y : Submodule K (Fin n → K)) ≤
      finrank K (rowGraph T e i ⊓ C : Submodule K (Fin n → K))
  paid : ∀ i, i+e ≤ n → i+e ≤ finrank K (rowGraph T e i ⊓ C : Submodule K (Fin n → K)) + (g+1)

namespace ResidualBand

private theorem intersect_cost (A W : Submodule K (Fin (d+1) → K)) :
    finrank K A ≤ finrank K (A ⊓ annih W : Submodule K (Fin (d+1) → K)) + finrank K W := by
  have h := A.finrank_sup_add_finrank_inf_eq (annih W)
  have bound := Submodule.finrank_le (A ⊔ annih W)
  rw [finrank_fintype_fun_eq_card] at bound
  have a := finrank_annih W
  omega

/-- Common prefix witnesses of a paid band, before telescoping. -/
theorem anchored_rows (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val + e → P.B i j = 0)
    (origin : ∀ u ∈ P.W, u 0 = 0) (top : P.TopPaid) :
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    AnchoredRows g e P.x P.bandTransport.vecMulLinear P.primitiveMatrix.vecMulLinear R C
      (C ⊓ annih P.W) := by
  let T := P.bandTransport.vecMulLinear
  let B := P.primitiveMatrix.vecMulLinear
  let D := 1 + P.clockMatrix * P.bandTransport - P.bandTransport * P.clockMatrix
  let R := annih P.primitiveSpace
  let C := R.map B
  let Y := C ⊓ annih P.W
  have recover (v) (hv : v ∈ R) : T (B v) = v := by
    funext i
    have h := mem_annih.mp hv _ (P.bandPrimitive_mem (Pi.single i 1))
    rw [row_apply, dotProduct_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, dotProduct_single_one,
      dotProduct_single_one, sub_eq_zero] at h
    exact h.symm
  have vanish (u) (hu : u ∈ Y) : u ᵥ* D = 0 := by
    obtain ⟨v, hv, ev⟩ := hu.1
    funext i
    obtain ⟨w, hw, y, hy, eq⟩ := Submodule.mem_sup.mp
      (P.bandDisplacement_range top (LinearMap.mem_range_self _ (Pi.single i 1)))
    have hy' : row u y = 0 := by
      rw [← ev, row_apply, Matrix.vecMulLinear_apply, ← Matrix.dotProduct_mulVec]
      exact mem_annih.mp hv _ hy
    have h := congrArg (row u) eq
    rw [map_add, mem_annih.mp hu.2 w hw, hy', zero_add, row_apply, Matrix.mulVecLin_apply,
      Matrix.dotProduct_mulVec, dotProduct_single_one] at h
    exact h.symm
  have first : Pi.single (0 : Fin (d+1)) (1 : K) ∈ annih P.W := by
    refine mem_annih.mpr ?_
    intro u hu
    rw [row_apply, single_dotProduct, one_mul]
    exact origin u hu
  have excluded : Pi.single (0 : Fin (d+1)) (1 : K) ∉ C := by
    intro h
    have h₀ := congrFun (vanish _ ⟨h, first⟩) 0
    rw [Matrix.single_one_vecMul, Matrix.row_apply] at h₀
    simp [D, clockMatrix, mul_comm] at h₀
  have member (i : ℕ) (hi : 0 < i) : Pi.single (0 : Fin (d+1)) (1 : K) ∈ rowPrefix K (d+1) i :=
    mem_rowPrefix.mpr fun j hj => Pi.single_eq_of_ne (show j ≠ 0 by intro h; subst j; exact hj hi) _
  have image (i : ℕ) : rowGraph T e i ⊓ C = (rowPrefix K (d+1) (i+e) ⊓ R).map B := by
    let Q := rowPrefix K (d+1) (i+e)
    apply le_antisymm
    · rintro _ ⟨⟨_,ht⟩,v,hv,rfl⟩
      change T (B v) ∈ Q at ht
      exact ⟨v, ⟨recover _ hv ▸ ht, hv⟩, rfl⟩
    · rintro _ ⟨v,hv,rfl⟩
      refine ⟨⟨mem_rowPrefix.mpr ?_, show T (B v) ∈ Q by rw [recover _ hv.2]; exact hv.1⟩,
        ⟨v, hv.2, rfl⟩⟩
      intro j hj
      change ∑ k, v k * P.B k j = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < i+e
      · rw [tri k j (by omega), mul_zero]
      · rw [mem_rowPrefix.mp hv.1 k hk, zero_mul]
  have rank (i : ℕ) :
      finrank K (rowGraph T e i ⊓ C : Submodule K (Fin (d+1) → K)) =
        finrank K (rowPrefix K (d+1) (i+e) ⊓ R : Submodule K (Fin (d+1) → K)) := by
    rw [image]
    let A := rowPrefix K (d+1) (i+e) ⊓ R
    have cover : A ≤ (A.map B).map T := fun v hv => ⟨B v, ⟨v,hv,rfl⟩, recover _ hv.2⟩
    exact le_antisymm (Submodule.finrank_map_le B A)
      ((Submodule.finrank_mono cover).trans (Submodule.finrank_map_le T _))
  refine ⟨inf_le_left, ?_, ?_, ?_, ?_, image, rank, ?_, ?_⟩
  · exact (intersect_cost C P.W).trans (Nat.add_le_add_left P.rank _)
  · exact fun inc => excluded (inc (member 1 (by decide)))
  · intro u hu
    have h := vanish u hu
    have diag (v : Fin (d+1) → K) : v ᵥ* P.clockMatrix = P.x * v :=
      funext fun i => (Matrix.vecMul_diagonal v P.x i).trans (mul_comm _ _)
    unfold D at h
    rw [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_one, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, diag, diag, sub_eq_zero, add_comm u, ← eq_sub_iff_add_eq] at h
    exact h
  · rintro _ ⟨v,hv,rfl⟩
    exact congrArg B (recover _ hv)
  · intro i hi
    rw [rank]
    let Q := rowPrefix K (d+1) (i + min e 1)
    let V := annih P.W
    have strict : Q ⊓ Y < Q ⊓ V := lt_of_le_not_ge (inf_le_inf_left Q inf_le_right)
      (fun le => excluded (le ⟨member _ hi, first⟩).2.1)
    have miss := Submodule.finrank_lt_finrank_of_lt strict
    have one : finrank K (K ∙ P.basisMatrix.col 0) ≤ 1 :=
      finrank_span_le_card ({P.basisMatrix.col 0} : Set (Stages K (d+1)))
    have into : (Q ⊓ V) ⊓ annih (K ∙ P.basisMatrix.col 0) ≤ rowPrefix K (d+1) (i+e) ⊓ R := by
      intro v hv
      refine ⟨rowPrefix_mono (Nat.add_le_add_left (min_le_left e 1) i) hv.1.1, mem_annih.mpr ?_⟩
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, mem_annih.mp hv.1.2 a ha, mem_annih.mp hv.2 b hb, zero_add]
    have dim := (intersect_cost (Q ⊓ V) (K ∙ P.basisMatrix.col 0)).trans
      (Nat.add_le_add (Submodule.finrank_mono into) one)
    exact Nat.le_of_succ_le_succ (miss.trans_le dim)
  · intro i hi
    let Q := rowPrefix K (d+1) (i+e)
    rw [rank]
    exact (rowPrefix_finrank (K := K) hi).symm.le.trans
      ((intersect_cost Q P.primitiveSpace).trans (Nat.add_le_add_left P.primitiveSpace_rank _))

/-- At gap zero or one this gives the weak or strict anchored window.
The two residual images use exactly the same primitive space. -/
theorem anchored_shift_width (P : ResidualBand K d g) (cut : r + e = g + 1)
    (tri : ∀ i j, i.val < j.val + e → P.B i j = 0)
    (origin : ∀ u ∈ P.W, u 0 = 0) (top : P.TopPaid) :
    d + 1 + 2 * (r + min e 1 - 1).choose 2 ≤ 2 * (g + 1) * r + g * g + e := by
  have h := P.anchored_rows tri origin top
  refine anchored_row_telescope cut (min_le_right e 1) (min_le_left e 1)
    P.x _ _ _ h.yc h.loss h.anchor h.clock h.first ?_
  intro i hi
  have paid := h.paid i hi
  rw [← cut, ← Nat.add_assoc] at paid
  exact Nat.le_of_add_le_add_right paid

/-- Original one-charge estimate, now a direct consequence of the shifted bound. -/
theorem anchored_width (P : ResidualBand K d g) (cut : r + e = g + 1)
    (tri : ∀ i j, i.val < j.val + e → P.B i j = 0)
    (origin : ∀ u ∈ P.W, u 0 = 0) (top : P.TopPaid) :
    d + 1 + (r-1).choose 2 ≤ 2 * (g + 1) * r + g * g + e := by
  have h := P.anchored_shift_width cut tri origin top
  have a := Nat.choose_le_choose 2 (show r-1 ≤ r + min e 1 - 1 by omega)
  omega

private theorem triangle (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  have h := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
    show 1+1 = 2 by rfl, Nat.add_mul, one_mul] at h
  omega

/-- The shifted flag gives thresholds 2k²+k (weak) and 2k²−k+1 (strict). -/
theorem rank_of_telescope_width (P : ResidualBand K d g) {k : ℕ} (gap : e ≤ 1)
    (width : 2*k*(k-e) + k + e ≤ d+1)
    (tri : ∀ i j, i.val < j.val + e → P.B i j = 0)
    (origin : ∀ u ∈ P.W, u 0 = 0) (top : P.TopPaid) : k ≤ g := by
  by_contra! h
  have upper := P.anchored_shift_width (r := g+1-e) (Nat.sub_add_cancel (by omega : e ≤ g+1))
    tri origin top
  rw [show g+1-e + min e 1 - 1 = g by omega] at upper
  have scale := Nat.mul_le_mul (show 2*(g+1) ≤ 2*k by omega) (Nat.sub_le_sub_right (show g+1 ≤ k from h) e)
  have := triangle g
  omega

theorem telescope_of_anchored_test {k : ℕ}
    (width : 2*k*(k-e) + (k-1)*(k-1) + e < d+1 + (k-e-1).choose 2) :
    2*k*(k-e) + k + e ≤ d+1 := by
  have h := Nat.choose_le_choose 2 (show k-e-1 ≤ k-1 by omega)
  have := triangle (k-1)
  omega

/-- Width test stated in terms of the desired rank jump k. -/
theorem rank_of_anchored_width (P : ResidualBand K d g) {k : ℕ} (gap : e ≤ 1)
    (width : 2*k*(k-e) + (k-1)*(k-1) + e < d+1 + (k-e-1).choose 2)
    (tri : ∀ i j, i.val < j.val + e → P.B i j = 0)
    (origin : ∀ u ∈ P.W, u 0 = 0) (top : P.TopPaid) : k ≤ g := by
  exact P.rank_of_telescope_width gap (telescope_of_anchored_test width) tri origin top

end ResidualBand

end RKResearch.Certified.Graded.Chronological
