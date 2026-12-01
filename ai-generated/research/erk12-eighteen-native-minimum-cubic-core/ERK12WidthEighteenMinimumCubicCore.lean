module
public import ERK12WidthEighteenMinimumSilentFibrePurity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Four actual living nonunit active h-clocks force every cubic
pure into the invariant low core. This theorem does not presume
the necessary active-clock census for every original real tableau. -/
theorem actual_minimum_four_off_unit_marks_force_cubic_core
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w)
    (S : Finset K) (four : 4≤S.card)
    (actual : ∀ a∈S,∃ i : Fin 18, b i≠0 ∧ nodes A i≠1 ∧
      quadraticSeed A b i≠0 ∧ reflectedClock A i=a) :
    zeroSpace A 3≤U ∧ r≤3 := by
  let h := quadraticSeed A b
  have all : zeroSpace A 3≤U := by
    intro v hv
    have v6 := zeroSpace_mono A (by decide : 3≤6) hv
    let g := diag h v
    have paid : g∈annih (treeSpace A 6) := by
      apply mem_annih.mpr
      intro u hu
      change row (diag h v) u=0
      have e : diag h v=diag v h := by
        funext i
        simp only [diag_apply,mul_comm]
      rw [e,row_diag]
      have p := treeSpace_mul (zeroSpace_le_treeSpace A 3 hv) hu
      change diag v u∈treeSpace A 9 at p
      exact reflectedStageRow_treeSpace ho 9 1 (by decide) p
    have p0 : g t=0 := by simp [g,h,D.hTerminalZero]
    have band : g∈zeroAt (annih (treeSpace A 6)) t := mem_zeroAt.mpr ⟨paid,p0⟩
    rw [←D.measured.backFull,D.hBand 4 (by decide)] at band
    obtain ⟨P,degree,rep⟩ := mem_weightedBand.mp band
    have z : P=0 := by
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      · exact degree.trans_le (by exact_mod_cast four)
      · intro a m
        obtain ⟨i,bi,off,hi,label⟩ := actual a m
        have f := congrFun rep i
        change weightedEval (reflectedClock A) (quadraticSeed A b) P i =
          diag (quadraticSeed A b) v i at f
        rw [weightedEval_apply,diag_apply,label,F.pure_off_unit v6 bi off,mul_zero] at f
        exact (mul_eq_zero.mp f).resolve_right hi
    rw [z,map_zero] at rep
    have point (i : Fin 18) : quadraticSeed A b i*v i=0 := by
      have e := congrFun rep i
      change (0:K)=quadraticSeed A b i*v i at e
      exact e.symm
    exact actual_minimum_silent_sextic_in_core strict ho F Head v6 point
  have rank : 2≤WidthPureRank A 3 := by
    have h := erk_paid_rank_interval strict ho (a:=1) (q:=3) (by decide) (by decide) (by decide)
    change finrank K (zeroSpace A 1)+2≤WidthPureRank A 3 at h
    omega
  have upper := Submodule.finrank_mono all
  change WidthPureRank A 3≤finrank K U at upper
  have h := Head.rank
  exact ⟨all,by omega⟩

#print axioms actual_minimum_four_off_unit_marks_force_cubic_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
