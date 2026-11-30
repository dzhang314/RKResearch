module
public import ERK12WidthEighteenAllRawLateSpill
public import ERK12WidthEighteenAllRawOrigin
public import ERK12WidthEighteenTerminalModel
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Original early living nonorigin rows already see a genuine
nonzero fixed model clock. This uses only literal late spill support,
literal terminal model, and actual physical census, not a projected
tableau or any assertion about the new row sums. -/
theorem actual_all_raw_early_live_model_detector
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (spill : ActualSharpLateSpill A b cut) :
    ∃ i : Fin 18, i < cut ∧ i≠0 ∧ b i≠0 ∧ nodes A i≠0 ∧ nodes A i≠1 ∧
      132*(nodes A i)^5-330*(nodes A i)^4+300*(nodes A i)^3-
        120*(nodes A i)^2+20*(nodes A i)-1=0 := by
  classical
  have origLive := actual_sharp_all_raw_origin_living strict ho f6 allRaw
  have eight := (actual_sharp_all_raw_census strict ho f6 allRaw).2.1
  have existsEarly : ∃ i : Fin 18,i < cut ∧ i≠0 ∧ b i≠0 := by
    by_contra none
    have sub : (physicalLivingSites b).erase 0 ⊆ retainedAtOrAfter Q.kept cut := by
      intro i hi
      obtain ⟨noOrigin,il⟩ := Finset.mem_erase.mp hi
      have live := mem_physicalLivingSites.mp il
      have after : cut ≤ i := le_of_not_gt (fun early=>none ⟨i,early,noOrigin,live⟩)
      exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept live,after⟩
    have rank := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (mem_physicalLivingSites.mpr origLive),eight,
      retainedAtOrAfter_card C.kept,C.five] at rank
    omega
  obtain ⟨i,early,io,live⟩ := existsEarly
  obtain ⟨η,pure,late,vis,pools⟩ := spill
  obtain ⟨a,d,_,_,_,_,pairs⟩ := actual_sharp_all_raw_unique_live_pair strict ho f6 allRaw
  obtain ⟨aa,dd,_⟩ := two_live_peers_support_of_balanced (v:=η) pairs vis pools
  have offA : i≠a := fun e=>aa (by rw [←e,late i early,mul_zero])
  have offD : i≠d := fun e=>dd (by rw [←e,late i early,mul_zero])
  have c0 : nodes A 0=0 := by
    have ar (j : Fin 18) : A 0 j=0 := strict 0 j (Fin.zero_le j)
    simp [nodes,Matrix.mulVec,dotProduct,ar]
  have nzi : nodes A i≠0 := by
    intro ci
    have clock : reflectedClock A i=reflectedClock A 0 := by
      change (1:K)-nodes A i=1-nodes A 0
      rw [ci,c0]
    rcases pairs i 0 live origLive clock with same|same|same
    · exact io same
    · exact offA same.1
    · exact offD same.1
  have disjoint : η∉sharpRawSextic A b := fun mem=>vis (Submodule.mem_inf.mp mem).2
  have rankRaw : finrank K (sharpRawSextic A b)=6 := by
    rw [actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw]
    exact (actual_sharp_spill_spread_frame strict ho f6).1
  have split : sharpRawSextic A b ⊔ K∙η=zeroSpace A 6 :=
    Submodule.eq_of_le_of_finrank_le
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr pure))
      (by rw [Submodule.finrank_sup_span_singleton disjoint,rankRaw]; exact f6.le)
  let t := Fin.last 17
  have p := actual_sharp_protected_successors_native strict ho f6
  have terminalUnit : ∀ j,nodes A j≠1 → coordinate (K:=K) t j=0 := by
    intro j off
    have jt : j≠t := fun eq=>off (eq ▸ p.lastUnit)
    simp [coordinate,jt]
  have defct := actual_unit_clock_marker_model strict ho p.lastAxis terminalUnit
  rw [row_coordinate,←split] at defct
  obtain ⟨h,hg,w,hw,rep⟩ := Submodule.mem_sup.mp defct
  obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have eval := congrFun rep i
  have h0 : h i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (Submodule.mem_inf.mp hg).2 i)).resolve_left live
  have it : i≠Fin.last 17 := fun eq=>not_lt_of_ge (Fin.le_last cut) (eq ▸ early)
  have awayUnit : nodes A i≠1 := by
    intro atUnit
    have clock : reflectedClock A i=reflectedClock A (Fin.last 17) := by
      change (1:K)-nodes A i=1-nodes A (Fin.last 17)
      rw [atUnit,p.lastUnit]
    rcases pairs i (Fin.last 17) live p.lastLive clock with same|same|same
    · exact it same
    · exact offA same.1
    · exact offD same.1
  have term : coordinate (K:=K) (Fin.last 17) i=0 := terminalUnit i awayUnit
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h0,late i early,
    zero_add,mul_zero,term,zero_sub,zero_eq_neg] at eval
  have β : (42:K)*b t≠0 := mul_ne_zero (by norm_num) p.lastLive
  have model : unitSixModel A i=0 := (mul_eq_zero.mp eval).resolve_left β
  rw [unitSixModel_at] at model
  exact ⟨i,early,io,live,nzi,awayUnit,(mul_eq_zero.mp model).resolve_left nzi⟩

#print axioms actual_all_raw_early_live_model_detector

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
