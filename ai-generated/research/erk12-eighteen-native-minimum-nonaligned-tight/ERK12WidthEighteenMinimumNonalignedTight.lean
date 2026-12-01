module
public import ERK12WidthEighteenMinimumReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- Under a unit numerical cap, escaping the clock forces the exact
physical numerical spread, independently of ordinary normalization. -/
theorem actual_tree_clock_step_of_unit_cap {s j : ℕ}
    {A : Matrix (Fin s) (Fin s) K}
    (cap : finrank K (treeSpace A (j+1))≤finrank K (treeSpace A j)+1)
    (escape : ¬(annih (treeSpace A j)).map (diag (reflectedClock A))≤annih (treeSpace A j)) :
    treeSpace A (j+1)=treeSpace A j⊔(treeSpace A j).map (diag (nodes A)) ∧
      finrank K (treeSpace A (j+1))=finrank K (treeSpace A j)+1 := by
  let E := treeSpace A j
  let C := diag (nodes A)
  let Z := E⊔E.map C
  have forward : ¬E.map C≤E := by
    intro stable
    apply escape
    apply annih_map_diag
    intro v hv
    change diag (reflectedClock A) v∈E
    have y : diag (reflectedClock A) v=v-C v := by
      funext i
      simp only [C,diag_apply,reflectedClock,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul]
    rw [y]
    exact E.sub_mem hv (stable (Submodule.mem_map_of_mem hv))
  have strict : E<Z := lt_of_le_of_ne le_sup_left (fun e=>forward (le_sup_right.trans e.ge))
  have growth := Submodule.finrank_lt_finrank_of_lt strict
  have sub : Z≤treeSpace A (j+1) :=
    sup_le (treeSpace_mono A (Nat.le_succ j)) (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A j))
  have inequality := Submodule.finrank_mono sub
  change finrank K (treeSpace A (j+1))≤finrank K E+1 at cap
  have eq := (Submodule.eq_of_le_of_finrank_le sub (by omega)).symm
  refine ⟨eq,?_⟩
  change finrank K (treeSpace A (j+1))=finrank K E+1
  omega

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Original nonalignment of the first reflected seed forces all
three numerical forward flags from six to nine to be clock-tight. -/
structure MinimumNonalignedClockTight (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) : Prop where
  measured : MeasuredReverseCapacity A b 6 4
  seven : treeSpace A 7=treeSpace A 6⊔(treeSpace A 6).map (diag (nodes A))
  eight : treeSpace A 8=treeSpace A 7⊔(treeSpace A 7).map (diag (nodes A))
  nine : treeSpace A 9=treeSpace A 8⊔(treeSpace A 8).map (diag (nodes A))
  rankSeven : WidthTreeRank A 7=14
  rankEight : WidthTreeRank A 8=15
  rankNine : WidthTreeRank A 9=16
  backThree : back A b 3=annih (treeSpace A 7)
  backTwo : back A b 2=annih (treeSpace A 8)
  backOne : back A b 1=annih (treeSpace A 9)

theorem actual_minimum_nonaligned_clock_tight
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0) :
    MinimumNonalignedClockTight A b := by
  have r6 : WidthTreeRank A 6=13 := by
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have b0 := first_dim_one nonaligned
  have cap0 : 18≤finrank K (treeSpace A 6)+finrank K (back A b 0)+4 := by
    change 18≤WidthTreeRank A 6+finrank K (back A b 0)+4
    omega
  have F := reverse_capacity_paid_measured strict ho (j:=6) (n:=4) (by decide) cap0
  have rankBack (n : ℕ) (small : n≤4) : finrank K (back A b n)=1+n := by
    rw [(F.flagExact n small).2.1,b0]
  have rankPrim (n : ℕ) (small : n≤4) : finrank K (primitiveBack A b n)=1+n := by
    rw [(F.flagExact n small).2.2,b0]
  have backEscape (n : ℕ) (lo : 2≤n) (hi : n≤3) :
      ¬(back A b n).map (diag (reflectedClock A))≤back A b n := by
    rw [(F.flagExact n (by omega)).1]
    intro inv
    have gain := reverse_clock_invariant_gain strict ho n (by omega) inv
    rw [rankPrim n (by omega),rankPrim (n+1) (by omega)] at gain
    omega
  have rankCap (j n : ℕ) (pay : j+n+2≤12) : WidthTreeRank A j+1+n≤18 := by
    have h := backward_count strict ho j n pay
    rw [b0] at h
    exact h
  have full (j n : ℕ) (pay : j+n+2≤12) (small : n≤4) (dim : WidthTreeRank A j+1+n=18) :
      back A b n=annih (treeSpace A j) := by
    have a := finrank_annih (treeSpace A j)
    rw [Fintype.card_fin] at a
    change WidthTreeRank A j+finrank K (annih (treeSpace A j))=18 at a
    have b := rankBack n small
    exact Submodule.eq_of_le_of_finrank_le (back_annih ho j n pay) (by omega)
  have cap7 : finrank K (treeSpace A (6+1))≤finrank K (treeSpace A 6)+1 := by
    have z := rankCap 7 3 (by decide)
    change WidthTreeRank A 7≤WidthTreeRank A 6+1
    omega
  obtain ⟨e7,r7⟩ := actual_tree_clock_step_of_unit_cap cap7
    (actual_minimum_E6_annihilator_not_clock_invariant strict ho f6)
  change WidthTreeRank A 7=WidthTreeRank A 6+1 at r7
  have b3 := full 7 3 (by decide) (by decide) (by omega)
  have e7out : ¬(annih (treeSpace A 7)).map (diag (reflectedClock A))≤annih (treeSpace A 7) := by
    rw [←b3]
    exact backEscape 3 (by decide) (by decide)
  have cap8 : finrank K (treeSpace A (7+1))≤finrank K (treeSpace A 7)+1 := by
    have z := rankCap 8 2 (by decide)
    change WidthTreeRank A 8≤WidthTreeRank A 7+1
    omega
  obtain ⟨e8,r8⟩ := actual_tree_clock_step_of_unit_cap cap8 e7out
  change WidthTreeRank A 8=WidthTreeRank A 7+1 at r8
  have b2 := full 8 2 (by decide) (by decide) (by omega)
  have e8out : ¬(annih (treeSpace A 8)).map (diag (reflectedClock A))≤annih (treeSpace A 8) := by
    rw [←b2]
    exact backEscape 2 (by decide) (by decide)
  have cap9 : finrank K (treeSpace A (8+1))≤finrank K (treeSpace A 8)+1 := by
    have z := rankCap 9 1 (by decide)
    change WidthTreeRank A 9≤WidthTreeRank A 8+1
    omega
  obtain ⟨e9,r9⟩ := actual_tree_clock_step_of_unit_cap cap9 e8out
  change WidthTreeRank A 9=WidthTreeRank A 8+1 at r9
  have b1 := full 9 1 (by decide) (by decide) (by omega)
  exact ⟨F,e7,e8,e9,by omega,by omega,by omega,b3,b2,b1⟩

#print axioms actual_tree_clock_step_of_unit_cap
#print axioms actual_minimum_nonaligned_clock_tight

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
