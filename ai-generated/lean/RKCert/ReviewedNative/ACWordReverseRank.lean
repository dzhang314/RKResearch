module

public import RKCert.ReviewedNative.ACWordReverseFlag
public import RKCert.ReviewedNative.DIRKReverseGrowth

import Lean.Elab.Tactic.Omega

public section

/-! # The lower triangular reverse rank budget from A,C word order alone -/
namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The paid reverse growth retains the actual rank at level one. -/
theorem dirk_acWord_primitiveBack_rank_gain (ha : A.IsLowerTriangular)
    (h : HasACWordOrder p A b) {n : ℕ} (hn : 1 ≤ n) (pay : n+1 ≤ p) :
    (n-1) + finrank K (primitiveBack A b 1) ≤ finrank K (primitiveBack A b n) := by
  have one : (1 : Fin s → K) ∈ acWordSpace A 0 := by
    simpa using Φ_mem_acWordSpace A (j:=0) ACWordTree.leaf (by decide)
  have target := reflected_target_ne_zero_of_quadrature (A:=A) h.hasQuadratureOrder (by omega)
  exact RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps (primitiveBack A b) hn
    (fun i hi ilt => dirk_primitiveBack_lt_succ_of_exclusion ha hi (by
      intro mem
      have cut := primitiveBack_acWord_annih h 0 i (by omega) mem
      exact target (mem_annih.mp cut _ one)))

/-- Count the paid word columns and reverse rows at the same cutoff,
retaining the actual initial reverse rank. -/
theorem dirk_acWord_reverse_rank_budget (ha : A.IsLowerTriangular)
    (h : HasACWordOrder p A b) {q n : ℕ} (hn : 1 ≤ n) (pay : q+n+2 ≤ p) :
    finrank K (acWordSpace A q) + (n-1) + finrank K (primitiveBack A b 1) ≤ s := by
  have grow := dirk_acWord_primitiveBack_rank_gain ha h hn (by omega)
  have inc := Submodule.finrank_mono (primitiveBack_acWord_annih h q n pay)
  have cap := finrank_annih (acWordSpace A q)
  rw [Fintype.card_fin] at cap
  omega

end RKResearch.Certified.Graded.Reverse
