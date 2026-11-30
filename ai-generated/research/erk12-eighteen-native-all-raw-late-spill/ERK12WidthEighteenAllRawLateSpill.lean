module
public import ERK12WidthEighteenAllRawSpillSaturation
public import ERK12WidthEighteenSaturatedSpillExit
public import ERK12WidthEighteenAllRawUniquePair

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

/-- Consumption of a unique literal living repeat. With each
ordinary pool zero, any observable weighted coordinate has
another one at its own label; the only two possible coordinates
are therefore both used, and no nonzero weight is created. -/
theorem two_live_peers_support_of_balanced {s : ℕ} {b y v : Fin s → K} {i j : Fin s}
    (pairs : ∀ k l,b k ≠ 0 → b l ≠ 0 → y k=y l → k=l ∨ (k=i ∧ l=j) ∨ (k=j ∧ l=i))
    (visible : v ∉ ghostSpace b) (pool : ∀ z,clockCharge b y v z=0) :
    b i*v i ≠ 0 ∧ b j*v j ≠ 0 ∧ ∀ k,k ≠ i → k ≠ j → b k*v k=0 := by
  have partner (k : Fin s) (vk : b k*v k ≠ 0) :
      (k=i ∧ b j*v j ≠ 0) ∨ (k=j ∧ b i*v i ≠ 0) := by
    obtain ⟨l,ne,clock,vl⟩ := zero_clock_pool_has_other (pool (y k)) rfl vk
    rcases pairs k l (mul_ne_zero_iff.mp vk).1 (mul_ne_zero_iff.mp vl).1 clock.symm with eq|p|p
    · exact (ne eq.symm).elim
    · exact Or.inl ⟨p.1,p.2 ▸ vl⟩
    · exact Or.inr ⟨p.1,p.2 ▸ vl⟩
  have existsLive : ∃ k,b k*v k ≠ 0 := by
    by_contra none
    apply visible
    exact mem_ghostSpace.mpr (fun k=>by by_contra read; exact none ⟨k,read⟩)
  obtain ⟨k,vk⟩ := existsLive
  have nonzero : b i*v i ≠ 0 ∧ b j*v j ≠ 0 := by
    rcases partner k vk with ⟨e,other⟩|⟨e,other⟩
    · exact ⟨e ▸ vk,other⟩
    · exact ⟨other,e ▸ vk⟩
  refine ⟨nonzero.1,nonzero.2,fun l li lj=>?_⟩
  by_contra found
  rcases partner l found with ⟨eq,_⟩|⟨eq,_⟩
  · exact li eq
  · exact lj eq

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The all-raw sharp chart always has a literal original late
grade-six pure spill, after a genuine measured retained cut with
no erased original row before it. The all-raw assumption is essential
to the fold dispatcher, even though the saturated exit is more general. -/
theorem actual_sharp_all_raw_retained_late_spill
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b) :
    ∃ Q : SharpPaidRetraction A b,Q.TailDeletionsOnly ∧ ∃ cut : Fin 18,
      SharpRetainedCut Q.kept cut ∧ (∀ i : Fin 18,i<cut → i ∈ Q.kept) ∧
      ActualSharpLateSpill A b cut := by
  obtain ⟨Q,tidy,cut,C,old,sat|spill⟩ :=
    actual_sharp_all_raw_saturated_or_actual_late_spill strict ho f6 allRaw
  · exact ⟨Q,tidy,cut,C,old,actual_sharp_saturated_tail_forces_late_spill strict ho f6 Q sat⟩
  · exact ⟨Q,tidy,cut,C,old,spill⟩

/-- Any such physical spill actually uses the two peers, both
late, and is exactly a complementary line to the raw F6 bank. -/
theorem actual_sharp_all_raw_late_spill_pair
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut : Fin 18} (spill : ActualSharpLateSpill A b cut) :
    ∃ (η : Fin 18 → K) (i j : Fin 18),η ∈ zeroSpace A 6 ∧ LateAt cut.val η ∧
      i ≠ j ∧ cut ≤ i ∧ cut ≤ j ∧ reflectedClock A i=reflectedClock A j ∧
      b i*η i ≠ 0 ∧ b j*η j ≠ 0 ∧ (∀ k,k ≠ i → k ≠ j → b k*η k=0) ∧
      zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η := by
  obtain ⟨η,pure,late,visible,pools⟩ := spill
  obtain ⟨i,j,ne,_,_,clock,pairs⟩ := actual_sharp_all_raw_unique_live_pair strict ho f6 allRaw
  obtain ⟨vi,vj,support⟩ := two_live_peers_support_of_balanced (v:=η) pairs visible pools
  have after (k : Fin 18) (nonzero : b k*η k ≠ 0) : cut ≤ k := by
    by_contra tooEarly
    have t : (k:ℕ)<(cut:ℕ) := lt_of_not_ge tooEarly
    exact (mul_ne_zero_iff.mp nonzero).2 (late k t)
  have no : η ∉ sharpRawSextic A b := fun mem=>visible (Submodule.mem_inf.mp mem).2
  have rank : finrank K (sharpRawSextic A b)=6 := by
    rw [actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw]
    exact (actual_sharp_spill_spread_frame strict ho f6).1
  have cap : sharpRawSextic A b ⊔ K ∙ η ≤ zeroSpace A 6 := sup_le inf_le_left
    ((Submodule.span_singleton_le_iff_mem _ _).mpr pure)
  have same : sharpRawSextic A b ⊔ K ∙ η=zeroSpace A 6 :=
    Submodule.eq_of_le_of_finrank_le cap (by
      rw [Submodule.finrank_sup_span_singleton no,rank]
      exact f6.le)
  exact ⟨η,i,j,pure,late,ne,after i vi,after j vj,clock,vi,vj,support,same.symm⟩

#print axioms two_live_peers_support_of_balanced
#print axioms actual_sharp_all_raw_retained_late_spill
#print axioms actual_sharp_all_raw_late_spill_pair

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
