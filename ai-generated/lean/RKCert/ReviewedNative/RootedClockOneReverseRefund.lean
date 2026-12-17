module

public import RKCert.ReviewedNative.RootedCausalRefund
public import RKCert.ReviewedNative.ReverseFlag

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.RootedRefund

open RKResearch RKResearch.Certified.Graded.Reverse
open scoped Matrix

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem primitiveBack_mono {i n : ℕ} (h : i ≤ n) :
    primitiveBack A b i ≤ primitiveBack A b n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (adjointFlag_le_succ _ _)

private theorem seed_in_back (k n : ℕ) (hk : k ≤ n) :
    reflectedStageRow A b k ∈ primitiveBack A b n := by
  cases n with
  | zero =>
      have : k = 0 := by omega
      subst k
      exact Submodule.mem_span_singleton_self _
  | succ n =>
      exact adjointFlag_credit (monomialCredit A b) n
        (monomial_mem_credit n k hk)

private theorem row_symm (u w : Fin s → K) : row u w = row w u :=
  dotProduct_comm u w

private theorem adjoint_edited (M : Matrix (Fin s) (Fin s) K) (d r w : Fin s → K) :
    mat (edited M d r).transpose w = mat M.transpose w - row w d • r := by
  have e : (edited M d r).transpose = edited M.transpose r d := by
    ext i j
    simp only [edited, Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [e, mat_edited, row_symm d w]

/-- The actual reflected primitive flag strictly shrinks at every grade
containing the selected row. Earlier old rows are required to kill the
selected direction, not assumed to be unaffected after an arbitrary edit. -/
theorem primitiveBack_refund_clock_one_lt {v r : Fin s → K} {cut n : ℕ}
    (clock : diag (reflectedClock A) v = 0)
    (nodes_same : nodes (edited A (mat A v) r) = nodes A)
    (select : row r v = 1) (entry : r ∈ primitiveBack A b cut)
    (earlier : ∀ m, m < cut → primitiveBack A b m ≤ (row v).ker)
    (seen : cut ≤ n) :
    primitiveBack (edited A (mat A v) r) b n < primitiveBack A b n := by
  let d := mat A v
  let M := edited A d r
  have yEq : reflectedClock M = reflectedClock A :=
    congrArg (fun x : Fin s → K => 1 - x) nodes_same
  have wEq (k : ℕ) : reflectedStageWeight M b k = reflectedStageWeight A b k := by
    funext i
    change b i * (reflectedClock M i)^k = b i * (reflectedClock A i)^k
    rw [yEq]
  have eig : mat M v = 0 := by
    change mat (edited A (mat A v) r) v = 0
    rw [mat_edited, select, one_smul, sub_self]
  have ykill (k : ℕ) : reflectedProbe A b 0 (k + 1) v = 0 := by
    change (∑ i, (b i * (nodes A i)^0 * (reflectedClock A i)^(k+1)) * v i) = 0
    have y i : reflectedClock A i * v i = 0 := congrFun clock i
    simp only [pow_zero, mul_one, pow_succ, mul_assoc, y, mul_zero, Finset.sum_const_zero]
  have credit (k : ℕ) :
      reflectedStageRow M b k = reflectedStageRow A b k -
        (row (reflectedStageRow A b k) v) • r := by
    have q :
        row (reflectedStageRow A b k) v =
          ((k + 1 : ℕ) : K) * row (reflectedStageWeight A b k) d := by
      rw [reflectedStageRow_pair, ykill, sub_zero]
      simp only [d, reflectedProbe, pow_zero, mul_one]
    rw [q]
    simp only [reflectedStageRow, wEq, ← mat_apply]
    rw [show M = edited A d r from rfl, adjoint_edited]
    simp only [smul_sub, mul_smul]
    abel
  have creditOld (k m : ℕ) (km : k ≤ m) :
      reflectedStageRow M b k ∈ primitiveBack A b m := by
    rw [credit]
    have old : reflectedStageRow A b k ∈ primitiveBack A b m := seed_in_back k m km
    apply (primitiveBack A b m).sub_mem old
    by_cases e : cut ≤ m
    · exact (primitiveBack A b m).smul_mem _ (primitiveBack_mono e entry)
    · have hz : row v (reflectedStageRow A b k) = 0 := earlier m (by omega) old
      rw [row_symm _ v, hz, zero_smul]
      exact (primitiveBack A b m).zero_mem
  have incl (m : ℕ) : primitiveBack M b m ≤ primitiveBack A b m := by
    induction m with
    | zero =>
        exact (Submodule.span_singleton_le_iff_mem ..).mpr (creditOld 0 0 le_rfl)
    | succ m ih =>
        rw [show primitiveBack M b (m+1) =
          primitiveBack M b m ⊔ (primitiveBack M b m).map (mat M.transpose) ⊔
            (primitiveBack M b m).map (diag (reflectedClock M)) ⊔ monomialCredit M b m from rfl]
        refine sup_le (sup_le (sup_le (ih.trans (adjointFlag_le_succ _ _)) ?_) ?_) ?_
        · apply Submodule.map_le_iff_le_comap.mpr
          intro w hw
          have keep : mat A.transpose w ∈ primitiveBack A b (m+1) :=
            adjointFlag_transpose (monomialCredit A b) m
              (Submodule.mem_map.mpr ⟨w, ih hw, rfl⟩)
          change mat M.transpose w ∈ primitiveBack A b (m+1)
          rw [show M = edited A d r from rfl, adjoint_edited]
          apply (primitiveBack A b (m+1)).sub_mem keep
          by_cases e : cut ≤ m+1
          · exact (primitiveBack A b (m+1)).smul_mem _ (primitiveBack_mono e entry)
          · have hz : row v (mat A.transpose w) = 0 := earlier (m+1) (by omega) keep
            have z : row w d = 0 := by
              rw [row_symm v (mat A.transpose w), row_mat_transpose] at hz
              exact hz
            rw [z, zero_smul]
            exact (primitiveBack A b (m+1)).zero_mem
        · rw [yEq]
          exact (Submodule.map_mono ih).trans (adjointFlag_clock _ _)
        · apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          exact creditOld k.val (m+1) (by have := k.isLt; omega)
  have annSeed (k : ℕ) : reflectedStageRow M b k ∈ (row v).ker := by
    change row v (reflectedStageRow M b k) = 0
    rw [row_symm, reflectedStageRow_pair, eig, map_zero, mul_zero,
      show reflectedProbe M b 0 (k+1) v = 0 by
        simp only [reflectedProbe, yEq, pow_zero, mul_one]
        simpa only [reflectedProbe, pow_zero, mul_one] using ykill k,
      sub_self]
  have ann (m : ℕ) : primitiveBack M b m ≤ (row v).ker := by
    induction m with
    | zero =>
        exact (Submodule.span_singleton_le_iff_mem ..).mpr (annSeed 0)
    | succ m ih =>
        rw [show primitiveBack M b (m+1) =
          primitiveBack M b m ⊔ (primitiveBack M b m).map (mat M.transpose) ⊔
            (primitiveBack M b m).map (diag (reflectedClock M)) ⊔ monomialCredit M b m from rfl]
        refine sup_le (sup_le (sup_le ih ?_) ?_) ?_
        · apply Submodule.map_le_iff_le_comap.mpr
          intro w _
          change row v (mat M.transpose w) = 0
          rw [row_symm, row_mat_transpose, eig, map_zero]
        · apply Submodule.map_le_iff_le_comap.mpr
          intro w _
          change row v (diag (reflectedClock M) w) = 0
          rw [row_symm, row_diag, yEq, clock, map_zero]
        · apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          exact annSeed k.val
  refine lt_of_le_of_ne (incl n) ?_
  intro eq
  have oldR : r ∈ primitiveBack A b n := primitiveBack_mono seen entry
  have hz : row v r = 0 := ann n (eq.symm ▸ oldR)
  rw [row_symm, select] at hz
  exact one_ne_zero hz

/-- The default paid real-ERK12 clock-one refund: the existing native
complementary cut earns every earlier reflected annihilation. The statement
is also valid over any field carrying the paid ordinary order. It makes no
assumption or conclusion about the unrestricted width. -/
theorem refund_unit_order_twelve_default
    {v r : Fin s → K} {j : ℕ} (jlo : 2 ≤ j) (jhi : j ≤ 5)
    (ho : HasOrder 12 A b) (strict : ∀ i k, i ≤ k → A i k = 0)
    (grade : v ∈ treeSpace A (12-j)) (clock : diag (reflectedClock A) v = 0)
    (select : row r v = 1) (entry : r ∈ primitiveBack A b (j-1))
    (low : treeSpace A (11-j) ≤ (row r).ker)
    (causal : ∀ i k, i ≤ k → mat A v i * r k = 0) :
    let M := edited A (mat A v) r
    HasOrder 12 M b ∧ nodes M = nodes A ∧ b ᵥ* M = b ᵥ* A ∧
      (∀ i k, i ≤ k → M i k = 0) ∧ primitiveBack M b 4 < primitiveBack A b 4 := by
  have cOne : diag (nodes A) v = v := by
    ext i
    have e : (1 - nodes A i) * v i = 0 := congrFun clock i
    rw [sub_mul, one_mul, sub_eq_zero] at e
    exact e.symm
  have sel : treeSpace A ((12-j)-1) ≤ (row r).ker := by
    simpa only [show (12-j)-1 = 11-j by omega] using low
  obtain ⟨ord,clk,_⟩ := refund_at_clock_one ho grade cOne sel select
  refine ⟨ord,clk,refund_at_clock_one_preserves_weighted_row ho grade cOne (by omega),
    edited_strictLower strict causal, ?_⟩
  apply primitiveBack_refund_clock_one_lt clock clk select entry ?_ (by omega)
  intro m hm w hw
  have gone := primitiveBack_annih ho (12-j) m (by omega) hw
  change row v w = 0
  rw [row_symm v w]
  exact mem_annih.mp gone v grade

end RKResearch.Certified.Graded.RootedRefund
