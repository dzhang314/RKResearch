module

public import RKCert.ReviewedNative.ACWordComplementaryStep
import RKCert.ReviewedNative.DIRKTerminalRank
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The paid terminal coordinate and the critical (3,4) step charge the
same set of physical zero diagonals at ordinary order twelve. -/

namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- An explicit physical last active clock-one stage pays the middle
rank refund. No grade-six surplus is required for this implication. -/
theorem dirk_order_twelve_terminal_rank (ha : A.IsLowerTriangular) (ho : HasOrder 12 A b)
    {t : Fin s} (last : LastActive b t) (diagonal : A t t = 0) (clock : nodes A t = 1) :
    19 + finrank K (acWordZeroSpace A 2) + finrank K (reverseWordDefect A b 2) ≤
      s + (zeroDiagonalSites A Finset.univ).card := by
  have hw : HasACWordOrder 12 A b := fun tree _ paid => ho tree paid
  have sub : acWordSpace A 5 ≤ treeSpace A 5 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨tree, _, paid, rfl⟩
    exact Φ_mem_treeSpace A tree paid
  have f := finrank_range_sup_eq_of_separation (coeffEval A 5) (acWordZeroSpace A 5)
    (coeff_separated_acWord_paid hw (by decide) (by decide))
  have lower := Submodule.finrank_mono ((acWordMidpoint_le_wordSpace A (q:=5) (j:=5) le_rfl).trans sub)
  have outside := endpoint_coordinate_out_unanchored ho (q:=5) (by decide) last.live clock
  have cut : reverseWordDefect A b 6 ≤ zeroAt (annih (treeSpace A 5)) t := by
    intro v hv
    exact mem_zeroAt.mpr ⟨primitiveBack_annih ho 5 5 (by decide) hv,
      mem_tailZero.mp (last.dirk_reverseWordDefect_tail_of_explicit_one ha diagonal clock 6 hv) t le_rfl⟩
  have room := Submodule.finrank_mono cut
  have marked := finrank_zeroAt_annih (treeSpace A 5) t outside
  have cap := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin] at cap
  have rank := hw.complementary_two_grade_step_of_terminal_anchor (h:=3) (ℓ:=4)
    ha (by decide) (by decide) (by decide) last diagonal clock
  simp only [Nat.reduceAdd] at rank
  have front := dirk_acWord_forward_rank ha hw (q:=3) (by decide) (by decide)
  have back := dirk_acWord_primitiveBack_rank_gain ha hw (n:=3) (by decide) (by decide)
  change 2 + finrank K (reverseWordDefect A b 2) ≤ finrank K (reverseWordDefect A b 4) at back
  omega

end RKResearch.Certified.Graded
