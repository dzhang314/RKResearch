module
public import ERK12WidthEighteenPentaPairChronology
public import ERK12WidthEighteenQZeroOneStep

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At the earlier row of a measured true model pair, its own
cardinal is still free and its diagonal primitive does not
vanish. Over the zero core this forces the opening head read
to be nonzero, regardless of all other chronology. -/
theorem actual_qzero_penta_opening_head_nonzero
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (coreZero : sharpRawAnchoredBalanced A b=⊥)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (F : SharpPentaPhysicalPairs A cut M)
    {a : K} (am : a∈M) (root : originalLobattoClockD a=0) :
    w (F.opening a)≠0 := by
  let i := F.opening a
  have early : i < cut := (F.earlier a am).trans (F.measured a am)
  let n : Fin 18 := ⟨i.val+1,(Nat.succ_le_of_lt early).trans_lt cut.isLt⟩
  have nextLE : n ≤ cut := Nat.succ_le_of_lt early
  have clear : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a i.val := by
    refine ⟨0,(sharpRawAnchoredBalanced A b).zero_mem,fun j jt jc=>?_⟩
    have too : j < cut := (show j < i from jt).trans early
    have jlt : j < F.opening a := jt
    rcases F.only a am j too jc with o|c
    · rw [o] at jlt
      exact (lt_irrefl _ jlt).elim
    · rw [c] at jlt
      exact (lt_asymm jlt (F.earlier a am)).elim
  obtain ⟨v,vG,P,_,trace⟩ := actual_qzero_free_cardinal_next_step strict ho f6 allRaw
    (le_of_lt early) nextLE (show n.val ≤ i.val+1 from le_rfl) late line head core Qzero root clear
  have vz : v=0 := by
    rw [coreZero,Submodule.mem_bot] at vG
    exact vG
  intro silent
  have e := trace i (show i < n from Nat.lt_succ_self _)
  have read : nodes A i=a := F.openingClock a am
  have wi : w i=0 := silent
  rw [read,vz,Pi.zero_apply,zero_add,wi,mul_zero] at e
  exact cardinal_input_primitive_nonzero a a root root e

#print axioms actual_qzero_penta_opening_head_nonzero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
