module
public import ERK12WidthEighteenMinimumBackFour
public import ERK12WidthEighteenPaidReverseBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

structure MinimumStableLateRanks (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18 → K) : Prop where
  rankEight : WidthTreeRank A 8=16
  rankNine : WidthTreeRank A 9=17
  rankTen : treeSpace A 10=⊤
  backBand : ∀ n≤4,back A b n=weightedBand (reflectedClock A) (quadraticSeed A b) n
  backOne : back A b 1=annih (treeSpace A 9)
  backTwo : back A b 2=annih (treeSpace A 8)
  escape : ∀ n : ℕ,1≤n → n≤3 →
    ¬ (back A b n).map (diag (reflectedClock A))≤back A b n

omit [CharZero K] in
private theorem growth_of_reverse_escape {j n : ℕ}
    (backEq : back A b n=annih (treeSpace A j))
    (escape : ¬ (back A b n).map (diag (reflectedClock A))≤back A b n) :
    WidthTreeRank A j<WidthTreeRank A (j+1) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (treeSpace_mono A (Nat.le_succ j)) ?_
  intro eq
  have inv : (treeSpace A j).map (diag (nodes A))≤treeSpace A j :=
    (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A j)).trans eq.ge
  apply escape
  rw [backEq]
  apply annih_map_diag
  intro w hw
  change diag (reflectedClock A) w∈treeSpace A j
  have e : diag (reflectedClock A) w=w-diag (nodes A) w := by
    funext i
    simp [reflectedClock,sub_mul]
  rw [e]
  exact (treeSpace A j).sub_mem hw (inv (Submodule.mem_map_of_mem hw))

/-- Stable minimum F6 pays the original polynomial reverse band and
exact original eighth and ninth numerical ranks. No rank-ten scalar
separation is used: its numerical space is full by true clock growth. -/
theorem actual_minimum_stable_late_ranks
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    MinimumStableLateRanks A b := by
  obtain ⟨e7,_,t,last,_,_,_⟩ := actual_minimum_invariant_F6_seven_ranks strict ho f6 stable
  have R := actual_minimum_stable_reverse_frame strict ho f6 stable last
  obtain ⟨band,escape⟩ := actual_paid_reverse_unit_ranks_form_h_band strict ho (by decide)
    R.firstZero R.exactRanks
  have lo8 := growth_of_reverse_escape R.backThree (escape 3 (by decide) (by decide))
  change WidthTreeRank A 7<WidthTreeRank A 8 at lo8
  have hi8 := backward_count strict ho 8 2 (by decide)
  change WidthTreeRank A 8 + finrank K (back A b 0)+2≤18 at hi8
  have e8 : WidthTreeRank A 8=16 := by omega
  have v2 := back_annih ho 8 2 (by decide)
  have r2 := (R.exactRanks 2 (by decide)).1
  have d8 := finrank_annih (treeSpace A 8)
  rw [Fintype.card_fin] at d8
  change WidthTreeRank A 8+finrank K (annih (treeSpace A 8))=18 at d8
  have back2 : back A b 2=annih (treeSpace A 8) :=
    Submodule.eq_of_le_of_finrank_le v2 (by omega)
  have lo9 := growth_of_reverse_escape back2 (escape 2 (by decide) (by decide))
  change WidthTreeRank A 8<WidthTreeRank A 9 at lo9
  have hi9 := backward_count strict ho 9 1 (by decide)
  change WidthTreeRank A 9 + finrank K (back A b 0)+1≤18 at hi9
  have e9 : WidthTreeRank A 9=17 := by omega
  have v1 := back_annih ho 9 1 (by decide)
  have r1 := (R.exactRanks 1 (by decide)).1
  have d9 := finrank_annih (treeSpace A 9)
  rw [Fintype.card_fin] at d9
  change WidthTreeRank A 9+finrank K (annih (treeSpace A 9))=18 at d9
  have back1 : back A b 1=annih (treeSpace A 9) :=
    Submodule.eq_of_le_of_finrank_le v1 (by omega)
  have lo10 := growth_of_reverse_escape back1 (escape 1 (by decide) (by decide))
  change WidthTreeRank A 9<WidthTreeRank A 10 at lo10
  have hi10 := backward_count strict ho 10 0 (by decide)
  change WidthTreeRank A 10 + finrank K (back A b 0)+0≤18 at hi10
  have full : treeSpace A 10=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun K]
    change WidthTreeRank A 10=18
    omega
  exact ⟨e8,e9,full,band,back1,back2,escape⟩

#print axioms actual_minimum_stable_late_ranks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
