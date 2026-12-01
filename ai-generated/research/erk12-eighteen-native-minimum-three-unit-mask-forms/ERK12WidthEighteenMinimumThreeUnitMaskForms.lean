module
public import ERK12WidthEighteenMinimumNonuniformThreeUnitFalse
public import ERK12WidthEighteenMinimumUniformPairCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The surviving original three-unit core consists entirely of
literal uniform masks. The clean third peer and opposite weights
are kept explicit in the nonraw branch. -/
theorem actual_real_minimum_three_unit_uniform_forms
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) :
    let S := minimumSilentRawSites A b
    let R := scoreSpace ℝ S
    (U=R ∧ S.card=3) ∨
      ∃ j k : Fin 18,j<t ∧ k<t ∧ j≠k ∧ minimumLivingUnit A b={j,k,t} ∧
        b j+b t=0 ∧ (∀ v∈zeroSpace A 6,v j=v t ∧ v k=0) ∧
        U=R⊔ℝ∙minimumUnitPairMask ℝ j t ∧ S.card=2 := by
  dsimp only
  let S := minimumSilentRawSites A b
  let R := scoreSpace ℝ S
  by_cases raw : U≤ghostSpace b
  · have eq : U=R := (inf_eq_left.mpr raw).symm.trans
      (actual_minimum_silent_raw_core_exact strict ho F Head quiet)
    have r3 := Head.rank
    change finrank ℝ U+2=5 at r3
    rw [eq,show finrank ℝ R=S.card from score_space_rank S] at r3
    have count : S.card=3 := by omega
    exact Or.inl ⟨eq,count⟩
  have existsU : ∃ u∈U,u t≠0 := by
    by_contra! none
    apply raw
    intro u uU
    have l : diag b u∈(zeroSpace A 5).map (diag b) := Submodule.mem_map_of_mem (Head.inside uU)
    have z : (diag b u) t=0 := by rw [diag_apply,none u uU,mul_zero]
    have eq := F.weightedTerminal _ l z
    exact mem_ghostSpace.mpr (fun i=>by simpa only [diag_apply,Pi.zero_apply] using congrFun eq i)
  obtain ⟨u,uU,ut⟩ := existsU
  obtain ⟨p,q,pq,qt,peers⟩ := actual_minimum_three_unit_physical_peers last D three
  have pt := pq.trans qt
  obtain h|h|h := actual_minimum_three_unit_amplitude_fork strict ho f6 last D F pq qt peers (Head.inside uU) ut
  · obtain ⟨up,uq,oppose⟩ := h
    obtain ⟨same,eq,two⟩ := actual_minimum_three_unit_uniform_pair_core_form strict ho last F
      peers pt (ne_of_gt pq) (ne_of_lt qt) Head quiet uU ut up uq
    exact Or.inr ⟨p,q,pt,qt,ne_of_lt pq,peers,oppose,same,eq,two⟩
  · obtain ⟨uq,up,oppose⟩ := h
    have swapped : minimumLivingUnit A b={q,p,t} :=
      peers.trans (by ext i; simp [or_comm,or_left_comm])
    obtain ⟨same,eq,two⟩ := actual_minimum_three_unit_uniform_pair_core_form strict ho last F
      swapped qt (ne_of_lt pq) (ne_of_lt pt) Head quiet uU ut uq up
    exact Or.inr ⟨q,p,qt,pt,ne_of_gt pq,swapped,oppose,same,eq,two⟩
  · exact (actual_real_minimum_three_unit_nonuniform_core_false strict ho f6 last D F
      pq qt peers Head uU ut h.1 h.2.1 h.2.2.1).elim

#print axioms actual_real_minimum_three_unit_uniform_forms

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
