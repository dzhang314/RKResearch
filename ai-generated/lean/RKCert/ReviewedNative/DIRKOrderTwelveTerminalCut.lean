module

public import RKCert.ReviewedNative.DIRKOrderTwelveFifteenFrame
public import RKCert.ReviewedNative.DIRKOrderTwelveTerminalRank
import RKCert.ReviewedNative.DIRKGradeSixJoin
import RKCert.ReviewedNative.GradedPrefix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The paid terminal coordinate and the critical (3,4) step charge the
same set of physical zero diagonals at ordinary order twelve. -/

namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

variable {K : Type*} [Field K]

namespace OrderTwelveFifteen

/-- The width-fifteen consequence given the genuine grade-six surplus
and a live weight at the physical last stage. -/
theorem zero_sites_of_grade_six_of_last_live {A : Matrix (Fin 15) (Fin 15) K} {b : Fin 15 → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder 12 A b)
    (surplus : finrank K (zeroSpace A 3) + 4 ≤ finrank K (zeroSpace A 6))
    (live : b (Fin.last 14) ≠ 0) :
    4 ≤ (zeroDiagonalSites A Finset.univ).card ∧
      (monomialStageDefect A 1 ≠ 0 → 5 ≤ (zeroDiagonalSites A Finset.univ).card) := by
  let t := Fin.last 14
  have frame := equality_frame ha ho surplus live
  have last : LastActive b t := ⟨live, fun i hi => (not_lt_of_ge (Fin.le_last i) hi).elim⟩
  have charge := dirk_order_twelve_terminal_rank ha ho last (frame.lastColumn t) frame.lastClock
  constructor
  · omega
  · intro nc
    have forward : 0 < finrank K (acWordZeroSpace A 2) := by
      by_contra! z
      have bot : acWordZeroSpace A 2 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have seed := monomialStageDefect_mem_acWordZeroSpace A 1
      rw [bot, Submodule.mem_bot] at seed
      exact nc seed
    omega

/-- A supplied ordinary grade-six surplus at widths 14 and 15 also
rules out a zero physical last weight, by exact prefix restriction. -/
theorem zero_sites_of_grade_six {A : Matrix (Fin 15) (Fin 15) K} {b : Fin 15 → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder 12 A b)
    (surplus : ∀ {n : ℕ} {T : Matrix (Fin n) (Fin n) K} {w : Fin n → K},
      14 ≤ n → n ≤ 15 → T.IsLowerTriangular → HasOrder 12 T w →
        finrank K (zeroSpace T 3) + 4 ≤ finrank K (zeroSpace T 6)) :
    4 ≤ (zeroDiagonalSites A Finset.univ).card ∧
      (monomialStageDefect A 1 ≠ 0 → 5 ≤ (zeroDiagonalSites A Finset.univ).card) := by
  apply zero_sites_of_grade_six_of_last_live ha ho (surplus (by decide) le_rfl ha ho)
  intro zero
  let hk : 14 ≤ 15 := by decide
  have suffix (i : Fin 15) (hi : 14 ≤ i.val) : b i = 0 := by
    have e : i = Fin.last 14 := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) hi)
    simpa only [e] using zero
  have short : HasOrder 12 (prefixMatrix A hk) (b ∘ Fin.castLE hk) := by
    intro tree paid
    rw [scalar_prefix_lower (fun _ _ lt => ha lt) hk suffix tree]
    exact ho tree paid
  have triangular : (prefixMatrix A hk).IsLowerTriangular :=
    fun _ _ lt => ha lt
  exact (by decide : ¬ 15 ≤ 14)
    (dirk_order_twelve_of_grade_six triangular short (surplus le_rfl hk triangular short))

end OrderTwelveFifteen

end RKResearch.Certified.Graded
