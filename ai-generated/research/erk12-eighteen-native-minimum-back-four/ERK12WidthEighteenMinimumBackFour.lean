module
public import ERK12WidthEighteenMinimumInvariantSeven
public import ERK12WidthEighteenMinimumUnitAxis

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The literal last-active marker and the exact initial reverse band
in the stable minimum sextic. At index four the flag is only the
terminal-zero part of the rank-five grade-six annihilator. -/
structure MinimumStableReverseFrame (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18 → K) (t : Fin 18) : Prop where
  firstZero : firstSeed A b=0
  terminalUnit : nodes A t=1
  terminalE7 : coordinate (K:=K) t∈treeSpace A 7
  terminalOutsideE6 : coordinate (K:=K) t∉treeSpace A 6
  backThree : back A b 3=annih (treeSpace A 7)
  backFour : back A b 4=zeroAt (annih (treeSpace A 6)) t
  primitiveFour : primitiveBack A b 4=zeroAt (annih (treeSpace A 6)) t
  exactRanks : ∀ n≤4,finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n

/-- The original actual stable minimum chart pays exactly four initial
reflected ranks, agreeing for the two-seed and all-monomial flags. The
stated terminal is any genuinely last-active original output coordinate. -/
theorem actual_minimum_stable_reverse_frame
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6)
    {t : Fin 18} (last : LastActive b t) :
    MinimumStableReverseFrame A b t := by
  have e7 := (actual_minimum_invariant_F6_seven_ranks strict ho f6 stable).1
  have cap : 18≤finrank K (treeSpace A 7)+3 := by
    change 18≤WidthTreeRank A 7+3
    omega
  obtain ⟨seed,unit,three,tail⟩ := reverse_capacity_terminal strict ho
    (j:=7) (n:=3) (by decide) cap last
  have outside := actual_minimum_stable_F6_living_unit_axis_not_E6 strict ho f6 stable unit last.live
  let N := zeroAt (annih (treeSpace A 6)) t
  have e6 : finrank K (treeSpace A 6)=13 := by
    change WidthTreeRank A 6=13
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have full := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin,e6] at full
  have terminal := finrank_zeroAt_annih (treeSpace A 6) t outside
  change finrank K N+1=finrank K (annih (treeSpace A 6)) at terminal
  have n4 : finrank K N=4 := by omega
  have inc : primitiveBack A b 4≤N := by
    intro v hv
    exact mem_zeroAt.mpr ⟨primitiveBack_annih ho 6 4 (by decide) hv,
      mem_tailZero.mp (last.primitiveBack_tail strict seed 4 hv) t le_rfl⟩
  have low := back_finrank strict ho 4 (by decide)
  rw [first_dim_zero seed,zero_add] at low
  have range : back A b 4≤N := (back_le_primitiveBack 4).trans inc
  have eq : back A b 4=N := Submodule.eq_of_le_of_finrank_le range (by omega)
  have peq : primitiveBack A b 4=N := by
    apply le_antisymm inc
    rw [←eq]
    exact back_le_primitiveBack 4
  refine ⟨seed,unit,tail t le_rfl,outside,three,eq,peq,?_⟩
  intro n hn
  have gain := primitiveBack_interval strict ho n (4-n) (by omega)
  rw [show n+(4-n)=4 by omega,peq,n4] at gain
  have nlow := back_finrank strict ho n (by omega)
  rw [first_dim_zero seed,zero_add] at nlow
  have step := back_le_primitiveBack (A:=A) (b:=b) n
  have mono := Submodule.finrank_mono step
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le step (by omega)⟩

#print axioms actual_minimum_stable_reverse_frame

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
