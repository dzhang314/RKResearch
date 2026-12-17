module

public import RKCert.ReviewedNative.ReflectedPolynomialBudget

import RKCert.ReviewedNative.GradedProducts
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Exact transport of actual word pures through the weight diagonal -/

namespace RKResearch.Certified.Graded

open RKResearch Reverse Module
open scoped Matrix

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem weighted_monomialStageDefect
    (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0) (k : ℕ) :
    diag b (monomialStageDefect (normalizedReflection A b) k) = reflectedStageRow A b k := by
  let T := normalizedReflection A b
  have rep (n : ℕ) : diag b (fun i => (nodes T i)^n) = reflectedStageWeight A b n := by
    funext i
    rw [diag_apply, reflectedStageWeight, normalizedReflection_nodes A b live aligned]
  change diag b (((k+1 : ℕ) : K) • mat T (fun i => (nodes T i)^k) -
      (fun i => (nodes T i)^(k+1))) = _
  rw [map_sub, map_smul, weight_normalizedReflection A b live, rep, rep]
  rfl

/-- The actual normalized word defect flag is exactly the unnormalized
physical reverse defect flag after applying the weight diagonal. The
converse uses only the source-degree units needed to advance a word,
not ordinary or word order of the reflected tableau. -/
theorem map_normalizedReflection_acWordZeroSpace_eq
    (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0) (j : ℕ)
    (paid : ∀ n ≤ j, 0 < n → IsUnit (n : K)) :
    (acWordZeroSpace (normalizedReflection A b) j).map (diag b) = reverseWordDefect A b j := by
  apply le_antisymm (map_normalizedReflection_acWordZeroSpace_le live aligned j)
  cases j with
  | zero => exact bot_le
  | succ n =>
    change primitiveBack A b n ≤ (acWordZeroSpace (normalizedReflection A b) (n+1)).map (diag b)
    induction n with
    | zero =>
      change K ∙ reflectedStageRow A b 0 ≤ _
      rw [aligned, Submodule.span_zero_singleton]
      exact bot_le
    | succ n ih =>
      let T := normalizedReflection A b
      let V := (acWordZeroSpace T (n+1+1)).map (diag b)
      change primitiveBack A b (n+1) ≤ V
      have old := ih (fun d bound pos => paid d (by omega) pos)
      change primitiveBack A b n ≤ (acWordZeroSpace T (n+1)).map (diag b) at old
      have clock : nodes T = reflectedClock A := normalizedReflection_nodes A b live aligned
      change (((primitiveBack A b n ⊔ (primitiveBack A b n).map (mat A.transpose)) ⊔
          (primitiveBack A b n).map (diag (reflectedClock A))) ⊔ monomialCredit A b n) ≤ V
      refine sup_le (sup_le (sup_le (old.trans ?_) ?_) ?_) ?_
      · exact Submodule.map_mono (acWordZeroSpace_mono T (Nat.le_succ _))
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨v, hv, rfl⟩ := old hw
        rw [← weight_normalizedReflection A b live]
        exact Submodule.mem_map_of_mem (mat_acWordZeroSpace_of_unit T (n+1)
          (fun t ht => paid _ (by omega) t.order.pos) hv)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨v, hv, rfl⟩ := old hw
        have eq : diag (reflectedClock A) (diag b v) = diag b (diag (nodes T) v) := by
          funext i
          simp only [clock, diag_apply, mul_left_comm]
        rw [eq]
        exact Submodule.mem_map_of_mem (diag_acWordZeroSpace T (n+1) hv)
      · apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        change reflectedStageRow A b k.val ∈ V
        rw [← weighted_monomialStageDefect live aligned k.val]
        exact Submodule.mem_map_of_mem (acWordZeroSpace_mono T (by have := k.isLt; omega)
          (monomialStageDefect_mem_acWordZeroSpace T k.val))

/-- Word-flag transport in the paid range of the original tableau. -/
theorem map_normalizedReflection_acWordZeroSpace_eq_of_order
    (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0)
    (j : ℕ) (pay : j ≤ p) :
    (acWordZeroSpace (normalizedReflection A b) j).map (diag b) = reverseWordDefect A b j :=
  map_normalizedReflection_acWordZeroSpace_eq live aligned j
    (fun _ le pos => ho.natCast_isUnit pos (le.trans pay))

/-- The weight diagonal is injective at genuinely live individual rows;
a nonzero total on the clock fibre would not suffice. -/
private theorem diag_weight_injective (live : ∀ i, b i ≠ 0) :
    Function.Injective (diag b) := by
  intro u v uv
  funext i
  exact mul_left_cancel₀ (live i) (congrFun uv i)

/-- Rank is unchanged by the live weight transport. This compares the
actual normalized word flag with the existing physical reverse rank
providers, in the very same grade. -/
theorem finrank_normalizedReflection_acWordZeroSpace_eq
    (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0)
    (j : ℕ) (pay : j ≤ p) :
    finrank K (acWordZeroSpace (normalizedReflection A b) j) =
      finrank K (reverseWordDefect A b j) := by
  rw [← map_normalizedReflection_acWordZeroSpace_eq_of_order ho live aligned j pay]
  exact (Submodule.equivMapOfInjective (diag b) (diag_weight_injective live) _).finrank_eq

/-- One rooted pure factor kills the actual weighted pairing against
every rooted column of complementary paid grade. -/
theorem map_zeroSpace_le_annih_treeSpace (ho : HasOrder p A b) {j k : ℕ}
    (pay : j+k+1 ≤ p) : (zeroSpace A j).map (diag b) ≤ annih (treeSpace A k) := by
  rintro _ ⟨v, hv, rfl⟩
  apply mem_annih.mpr
  intro w hw
  have z := probe_zeroSpace (k:=0) ho (by omega : 0+(j+k)+1 ≤ p)
    (zeroSpace_mul_treeSpace ho (by omega) hv hw)
  change probe A b 0 (v*w) = 0 at z
  simpa only [probe, pow_zero, mul_one, row_apply, diag_apply, dotProduct, Pi.mul_apply,
    mul_assoc] using z

/-- If the complementary cut leaves exactly the paid pure capacity,
opposite normalized word pures and the original rooted pures agree.
Rank assumptions are about actual numerical submodules, not an assumed
rooted order of the opposite tableau. -/
theorem zeroSpace_eq_normalizedReflection_acWordZeroSpace_of_cut
    (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0) (aligned : reflectedStageRow A b 0 = 0)
    {j k : ℕ} (pay : j+k+1 ≤ p)
    (capacity : s ≤ finrank K (treeSpace A k) + finrank K (reverseWordDefect A b j))
    (rooted : finrank K (reverseWordDefect A b j) ≤ finrank K (zeroSpace A j)) :
    zeroSpace A j = acWordZeroSpace (normalizedReflection A b) j := by
  let H := annih (treeSpace A k)
  have rk := finrank_annih (treeSpace A k)
  rw [Fintype.card_fin] at rk
  have budget : finrank K H ≤ finrank K (reverseWordDefect A b j) := by
    change finrank K (annih (treeSpace A k)) ≤ _
    omega
  have rev : reverseWordDefect A b j ≤ H := by
    cases j with
    | zero => exact bot_le
    | succ j =>
      exact primitiveBack_annih ho k j (by omega)
  have opposite := Submodule.eq_of_le_of_finrank_le rev budget
  have diagRank := (Submodule.equivMapOfInjective (diag b) (diag_weight_injective live)
    (zeroSpace A j)).finrank_eq
  have forward := Submodule.eq_of_le_of_finrank_le (map_zeroSpace_le_annih_treeSpace ho pay)
    (by omega : finrank K (annih (treeSpace A k)) ≤ finrank K ((zeroSpace A j).map (diag b)))
  apply Submodule.map_injective_of_injective (diag_weight_injective live)
  rw [map_normalizedReflection_acWordZeroSpace_eq_of_order ho live aligned j (by omega), opposite, forward]

end RKResearch.Certified.Graded
