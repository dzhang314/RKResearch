module

public import RKCert.ReviewedNative.ACWordReverseFlag
public import RKCert.ReviewedNative.Chronological.VirtualOrigin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Rev
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded

open RKResearch Chronological Reverse Module FiniteRootedTree

variable {K : Type*} [Field K] {s p d n k e : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem ordered_causal (ord : Fin s ≃ Fin s)
    (tri : ∀ i j, (ord i).val < (ord j).val + e → A i j = 0)
    (i) (v : Fin s → K) (z : ∀ j, (ord j).val + e ≤ (ord i).val → v j = 0) : mat A v i = 0 := by
  change ∑ j, A i j * v j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : (ord i).val < (ord j).val + e
  · rw [tri i j h, zero_mul]
  · rw [z j (le_of_not_gt h), mul_zero]

/-- Either homogeneous word defects or full rooted defects can supply
the forward flag. The only new vectors required are monomial seeds. -/
theorem HasACWordOrder.forward_rank_step_of_band_rule (h : HasACWordOrder p A b)
    (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (rule : ResidualBandRankRule K d k e) (square : 2*d ≤ p)
    (paid : n+1+d ≤ p) (grade : d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4)
    {U V : Submodule K (Fin s → K)} (inc : U ≤ V) (closedA : U ≤ V.comap (mat A))
    (closedC : U ≤ V.comap (diag (nodes A)))
    (zeros : ∀ i < d, U ≤ (probe A b i).ker)
    (seeds : ∀ i ≤ n+1, monomialStageDefect A i ∈ V) :
    finrank K U + k ≤ finrank K V := by
  refine paid_moment_jump_of_band_rule (Equiv.refl _) _ _ inc (mat A) gap (ordered_causal _ tri)
    (nodes A) (fun m => nodes A ^ m) (fun m => pow_succ' _ m) closedA closedC
    (probe A b) (fun _ hi hp => (h.hasQuadratureOrder.isUnit hi hp).ne_zero)
    square (by omega) ?_ zeros (fun m hm => seeds m (by omega)) ?_ rule
  · intro i hi m hm
    simpa only [probe, row_apply, dotProduct, Pi.pow_apply, pow_add, mul_assoc] using
      h.hasQuadratureOrder (i+m) (by omega)
  · rcases grade with g | ⟨a,b,c,_⟩
    · exact Or.inl (seeds d g)
    · exact Or.inr ⟨a,b,c⟩

/-- Either homogeneous word defects or full rooted defects can supply
the forward flag. The only new vectors required are monomial seeds. -/
theorem HasACWordOrder.forward_rank_step (h : HasACWordOrder p A b)
    (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (width : 2*k*(k-e) + k + e ≤ d+1) (square : 2*d ≤ p)
    (paid : n+1+d ≤ p) (grade : d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4)
    {U V : Submodule K (Fin s → K)} (inc : U ≤ V) (closedA : U ≤ V.comap (mat A))
    (closedC : U ≤ V.comap (diag (nodes A)))
    (zeros : ∀ i < d, U ≤ (probe A b i).ker)
    (seeds : ∀ i ≤ n+1, monomialStageDefect A i ∈ V) :
    finrank K U + k ≤ finrank K V := by
  exact h.forward_rank_step_of_band_rule gap tri
    (fun P causal origin _ top => P.rank_of_telescope_width gap width causal origin top)
    square paid grade inc closedA closedC zeros seeds

/-- Grade n+1 to n+2 in the two physical word spaces. The adjoint flag
numbers its seed at zero rather than one. No endpoint is assumed. -/
theorem HasACWordOrder.two_sided_rank_step_of_band_rule (h : HasACWordOrder p A b)
    (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hd : 0 < d) (rule : ResidualBandRankRule K d k e) (square : 2*d ≤ p)
    (paid : n+1+d ≤ p) (grade : d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4) :
    finrank K (acWordZeroSpace A (n+1)) + k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1)) := by
  have units : ∀ i : ℕ, 0 < i → i ≤ p → (i:K) ≠ 0 :=
    fun _ hi hp => (h.hasQuadratureOrder.isUnit hi hp).ne_zero
  constructor
  · exact h.forward_rank_step_of_band_rule gap tri rule square paid grade
      (acWordZeroSpace_mono A (Nat.le_succ _)) (mat_acWordZeroSpace h _ (by omega))
      (diag_acWordZeroSpace A _) (fun _ hi => h.zeroSpace_le_probe_ker (by omega))
      (fun m hm => acWordZeroSpace_mono A (by omega) (monomialStageDefect_mem_acWordZeroSpace A m))
  · let C := monomialCredit A b
    have rev : ∀ i j : Fin s, (Fin.revPerm i).val < (Fin.revPerm j).val + e →
        A.transpose i j = 0 := by
      intro i j hij
      apply tri j i
      change s - (i.val+1) < s - (j.val+1) + e at hij
      omega
    refine paid_moment_jump_of_band_rule Fin.revPerm _ _ (adjointFlag_le_succ C n) (mat A.transpose)
      gap (ordered_causal _ rev) (reflectedClock A) (reflectedStageWeight A b) ?_
      (Submodule.map_le_iff_le_comap.mp (adjointFlag_transpose C n))
      (Submodule.map_le_iff_le_comap.mp (adjointFlag_clock C n))
      (fun m => row (reflectedClock A ^ m)) units square (by omega) ?_ ?_ ?_ ?_ rule
    · intro m
      ext i
      simp only [reflectedStageWeight, pow_succ', Pi.mul_apply]
      ac_rfl
    · intro i hi m hm
      have z := h.reflected_power_mass (i+m) (by omega)
      refine Eq.trans (congrArg (_ * ·) ?_) z
      simp only [reflectedProbe, row_apply, dotProduct, reflectedStageWeight, pow_zero, mul_one,
        Pi.one_apply, Pi.pow_apply, pow_add]
      apply Finset.sum_congr rfl
      intro l _
      ring
    · intro i hi v hv
      have powers (r : ℕ) : reflectedClock A ^ r ∈ acWordSpace A r := by
        induction r with
        | zero => simpa using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
        | succ r ih =>
          rw [pow_succ']
          exact one_sub_diag_acWordSpace A r ih
      have z := mem_annih.mp (primitiveBack_acWord_annih h i n (by omega) hv) _ (powers i)
      change row (reflectedClock A ^ i) v = 0
      rw [row_apply, dotProduct_comm]
      exact z
    · intro m hm
      exact adjointFlag_credit C n (monomial_mem_credit _ _ (by omega))
    · rcases grade with g | ⟨a,b,c,_⟩
      · exact Or.inl (adjointFlag_credit C n (monomial_mem_credit _ _ g))
      · exact Or.inr ⟨a,b,c⟩

/-- Grade n+1 to n+2 in the two physical word spaces. The adjoint flag
numbers its seed at zero rather than one. No endpoint is assumed. -/
theorem HasACWordOrder.two_sided_rank_step (h : HasACWordOrder p A b)
    (gap : e ≤ 1) (tri : ∀ i j, i.val < j.val + e → A i j = 0)
    (hd : 0 < d) (width : 2*k*(k-e) + k + e ≤ d+1) (square : 2*d ≤ p)
    (paid : n+1+d ≤ p) (grade : d ≤ n+1 ∨ e = 1 ∧ d = 6 ∧ k = 2 ∧ n = 4) :
    finrank K (acWordZeroSpace A (n+1)) + k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n) + k ≤ finrank K (primitiveBack A b (n+1)) := by
  exact h.two_sided_rank_step_of_band_rule gap tri hd
    (fun P causal origin _ top => P.rank_of_telescope_width gap width causal origin top)
    square paid grade

end RKResearch.Certified.Graded
