module
public import ERK12WidthEighteenVisibleRetainedFold
public import ERK12NativeProtectedPoolSlotDebit
public import ERK12WidthEighteenSaturatedSpillExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A late genuine F6 column with balanced ordinary pools
has balanced h pools on the original retained six-slot suffix.
Chronological projection preserves both pools, not ordinary
order on the shortened matrix. -/
theorem actual_sharp_retained_late_sextic_b_pools_pay_h
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18 → K} (vF : v ∈ zeroSpace A 6) (late : LateAt cut.val v)
    (bPool : ∀ x,clockCharge b (reflectedClock A) v x=0) :
    ∀ x,clockCharge (quadraticSeed A b) (reflectedClock A) v x=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let S := retainedAtOrAfter Q.kept cut
  let w := Q.project v
  have six : S.card=6 := by
    change (retainedAtOrAfter Q.kept cut).card=6
    rw [retainedAtOrAfter_card C.kept,C.five]
  have sup (i : Fin 18) (off : i ∉ S) : w i=0 := by
    by_cases hi : i ∈ Q.kept
    · have lt : i < cut := lt_of_not_ge (fun le=>off (mem_retainedAtOrAfter.mpr ⟨hi,le⟩))
      apply Q.chronological
      intro j ji
      exact late j (ji.trans_lt lt)
    · exact Q.support _ _ hi
  have pr := actual_sharp_protected_successors_native strict ho f6
  have ip : penultimate18 ∈ S := mem_retainedAtOrAfter.mpr
    ⟨Q.living_kept pr.penLive,C.beforePen.le⟩
  have jP : Fin.last 17 ∈ S := mem_retainedAtOrAfter.mpr
    ⟨Q.living_kept pr.lastLive,C.beforePen.le.trans (by decide)⟩
  have diff : y penultimate18 ≠ y (Fin.last 17) := by
    intro eq
    apply pr.penOffUnit
    change (1:K)-nodes A penultimate18=1-nodes A (Fin.last 17) at eq
    rw [pr.lastUnit,sub_self] at eq
    exact (sub_eq_zero.mp eq).symm
  have bW (x : K) : clockCharge b y w x=0 := by
    rw [clockCharge_of_weight_product_eq (Q.weight v) x]
    exact bPool x
  have pays := protected_two_slot_debit_for_h_pools b h y w S sup ip jP pr.penLive pr.lastLive diff bW
  rw [six] at pays
  have few : (allPoolSites h y w).card ≤ 4 := by omega
  have hEq (x : K) : clockCharge h y w x=clockCharge h y v x := Q.pool v x
  have siteEq : allPoolSites h y w=allPoolSites h y v := by
    ext x
    rw [allPoolSites,allPoolSites,Finset.mem_filter,Finset.mem_filter,hEq x]
  have hW : ∀ x,clockCharge h y w x=0 := by
    apply clock_pools_zero_of_moments h y w 4 few
    intro k hk
    have vtest := (actual_sharp_E6_iff_h_marks strict ho f6 v).mp
      (zeroSpace_le_treeSpace A 6 vF) ⟨k,hk⟩
    rw [sharp_h_mark_eq_clockMoment] at vtest
    change clockMoment h y v k=0 at vtest
    rw [allPoolMoment_grouped,siteEq]
    rw [allPoolMoment_grouped] at vtest
    exact (Finset.sum_congr rfl (fun x _=>by rw [hEq x])).trans vtest
  exact fun x=>(hEq x).symm.trans (hW x)

/-- The existing original late spill detected in a real retained
tail is already outside the true clock spread. No new assumption
on its internal support or on individual peer values is needed. -/
theorem actual_sharp_promote_retained_late_spill
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (spill : ActualSharpLateSpill A b cut) : ActualSharpLateSpreadSpill A b cut := by
  obtain ⟨v,pure,late,visible,bPool⟩ := spill
  have hPool := actual_sharp_retained_late_sextic_b_pools_pay_h strict ho f6 Q C pure late bPool
  exact ⟨v,pure,late,fun q=>visible (actual_sharp_spread_joint_pools_raw strict ho f6 q bPool hPool)⟩

#print axioms actual_sharp_retained_late_sextic_b_pools_pay_h
#print axioms actual_sharp_promote_retained_late_spill
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
