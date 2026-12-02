module

public import RKCert.ReviewedNative.ReverseClockGain
public import RKCert.ReviewedNative.EndpointAdjoint
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Three exact low ranks in an aligned even measured reverse room -/
namespace RKResearch.Certified.Graded.Reverse.TwoNode

open RKResearch Module Reverse
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

structure ThreePaidReverseRanks (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K) : Prop where
  firstZero : firstSeed A b=0
  exactRanks : ∀ n≤3,finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n
  twoEscapes : ¬(back A b 2).map (diag (reflectedClock A))≤back A b 2

/-- The measured true rank at even order identifies the low three
reverse flags at arbitrary width. No localization or raw count is
used, and no rank at the physical forward grade seven is assumed. -/
theorem even_measured_three_paid_reverse_ranks
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {q : ℕ}
    (q6 : 6≤q) (strict : ∀ i j,i≤j→A i j=0)
    (ho : HasOrder (2*q) A b) (aligned : firstSeed A b=0)
    (room : s≤finrank K (treeSpace A (q+1))+(q-3)) :
    ThreePaidReverseRanks A b := by
  have sum := finrank_annih (treeSpace A (q+1))
  rw [Fintype.card_fin] at sum
  have lower (n : ℕ) (hn : n+2≤2*q) : n≤finrank K (back A b n) := by
    have h := back_finrank strict ho n hn
    rwa [first_dim_zero aligned,zero_add] at h
  have top : finrank K (primitiveBack A b (q-3))=q-3 := by
    have h₀ := lower (q-3) (by omega)
    have h₁ := Submodule.finrank_mono (back_le_primitiveBack (A:=A) (b:=b) (q-3))
    have h₂ := Submodule.finrank_mono (primitiveBack_annih ho (q+1) (q-3) (by omega))
    omega
  have exactRank (n : ℕ) (hn : n≤3) :
      finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n := by
    have h₀ := lower n (by omega)
    have inc := back_le_primitiveBack (A:=A) (b:=b) n
    have h₁ := Submodule.finrank_mono inc
    have h₂ := primitiveBack_interval strict ho n (q-3-n) (by omega)
    rw [show n+(q-3-n)=q-3 by omega,top] at h₂
    exact ⟨by omega,Submodule.eq_of_le_of_finrank_le inc (by omega)⟩
  refine ⟨aligned,exactRank,?_⟩
  intro clock
  rw [(exactRank 2 (by decide)).2] at clock
  have gain := reverse_clock_invariant_gain strict ho 2 (by omega) clock
  rw [←(exactRank 2 (by decide)).2,←(exactRank 3 (by decide)).2,
    (exactRank 2 (by decide)).1,(exactRank 3 (by decide)).1] at gain
  omega

#print axioms even_measured_three_paid_reverse_ranks

end RKResearch.Certified.Graded.Reverse.TwoNode
end
