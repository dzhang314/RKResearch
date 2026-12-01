module
public import ERK12WidthEighteenMinimumThreeUnitAmplitude
public import ERK12WidthEighteenMinimumTwoUnitCoreCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If one actual core vector reads the nonzero equal-amplitude
unit pair and zero on the clean third peer, the core is the
two literal raw silent axes plus that actual equal mask. Every
genuine pure F6 reads the same way on all three living peers. -/
theorem actual_minimum_three_unit_uniform_pair_core_form
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t j k : Fin 18} (last : LastActive b t) (F : MinimumDelayedVisibleGrowth A b t)
    (peers : minimumLivingUnit A b={j,k,t}) (jt : j<t) (kj : k≠j) (kt : k≠t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0)
    {u : Fin 18→K} (uU : u∈U) (ut : u t≠0) (uj : u j=u t) (uk : u k=0) :
    (∀ v∈zeroSpace A 6,v j=v t ∧ v k=0) ∧
      U=scoreSpace K (minimumSilentRawSites A b)⊔K∙minimumUnitPairMask K j t ∧
      (minimumSilentRawSites A b).card=2 := by
  let S := minimumSilentRawSites A b
  let R := scoreSpace K S
  let s := minimumUnitPairMask K j t
  have jP : j∈minimumLivingUnit A b := by rw [peers]; simp
  have kP : k∈minimumLivingUnit A b := by rw [peers]; simp
  have tP : t∈minimumLivingUnit A b := by rw [peers]; simp
  have ct := ((minimum_mem_living_unit t).mp tP).2
  obtain ⟨bj,cj⟩ := (minimum_mem_living_unit j).mp jP
  obtain ⟨bk,ck⟩ := (minimum_mem_living_unit k).mp kP
  have same (v : Fin 18→K) (v6 : v∈zeroSpace A 6) : v j=v t ∧ v k=0 := by
    obtain ⟨a,rel⟩ := actual_minimum_visible_pure_living_proportional last F (Head.inside uU) ut v6
    rw [rel j bj,rel k bk,rel t last.live,uj,uk,mul_zero]
    exact ⟨rfl,rfl⟩
  have all (v : Fin 18→K) (vU : v∈U) : v=scorePad S v+v t•s := by
    have v5 := Head.inside vU
    have v6 := zeroSpace_mono A (by decide : 5≤6) v5
    have v0 := origin_zeroSpace strict 5 v5
    funext i
    change v i=scorePad S v i+v t*minimumUnitPairMask K j t i
    rw [score_pad_at,minimum_unit_pair_mask_at (ne_of_lt jt)]
    by_cases raw : b i=0
    · have away : ¬(i=j∨i=t) := by rintro (rfl|rfl); exact bj raw; exact last.live raw
      rw [ite_eq_right away,mul_zero,add_zero]
      by_cases has : i∈S
      · rw [ite_eq_left has]
      · rw [ite_eq_right has]
        by_cases i0 : i=0
        · rwa [i0]
        · have nz : quadraticSeed A b i≠0 := fun z=>has ((mem_minimumSilentRawSites i).mpr ⟨i0,raw,z⟩)
          exact (mul_eq_zero.mp (quiet v vU i)).resolve_left nz
    · have no : i∉S := fun has=>raw ((mem_minimumSilentRawSites i).mp has).2.1
      rw [ite_eq_right no,zero_add]
      by_cases unit : nodes A i=1
      · have iP := (minimum_mem_living_unit i).mpr ⟨raw,unit⟩
        rw [peers] at iP
        simp only [Finset.mem_insert,Finset.mem_singleton] at iP
        rcases iP with ij|ik|it
        · rw [ij,ite_eq_left (Or.inl rfl),mul_one]
          exact (same v v6).1
        · rw [ik,ite_eq_right (by simp [kj,kt]),mul_zero]
          exact (same v v6).2
        · rw [it,ite_eq_left (Or.inr rfl),mul_one]
      · have away : ¬(i=j∨i=t) := by
          rintro (rfl|rfl)
          · exact unit cj
          · exact unit ct
        rw [ite_eq_right away,mul_zero]
        exact F.pure_off_unit v6 raw unit
  have Rs : R≤U := actual_minimum_silent_raw_space_in_core strict ho F Head
  have uMask : u t•s∈U := by
    have e := congrArg (fun z=>z-scorePad S u) (all u uU)
    change u-scorePad S u=scorePad S u+u t•s-scorePad S u at e
    rw [add_sub_cancel_left] at e
    exact e ▸ U.sub_mem uU (Rs (score_pad_mem_score_space S u))
  have mask : s∈U := (U.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr ut)).mp uMask
  have eq : U=R⊔K∙s := by
    apply le_antisymm ?_ (sup_le Rs ((Submodule.span_singleton_le_iff_mem _ _).mpr mask))
    intro v vU
    exact Submodule.mem_sup.mpr ⟨_,score_pad_mem_score_space S v,_,
      Submodule.mem_span_singleton.mpr ⟨v t,rfl⟩,(all v vU).symm⟩
  have tS : t∉S := fun has=>last.live ((mem_minimumSilentRawSites t).mp has).2.1
  have st : s t=1 := minimum_unit_pair_mask_at (ne_of_lt jt) |>.trans (if_pos (Or.inr rfl))
  have no : R⊓K∙s=⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨vR,vS⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp vS
    have gone := mem_score_space.mp vR t tS
    change a*s t=0 at gone
    rw [st,mul_one] at gone
    rw [gone,zero_smul]
    exact (⊥ : Submodule K (Fin 18→K)).zero_mem
  have sNZ : s≠0 := by
    intro z
    rw [z,Pi.zero_apply] at st
    exact zero_ne_one st
  have sum := Submodule.finrank_sup_add_finrank_inf_eq R (K∙s)
  have dr := Head.rank
  have sc := score_space_rank (K:=K) S
  change finrank K R=S.card at sc
  rw [←eq,no,finrank_bot,add_zero,finrank_span_singleton sNZ,sc] at sum
  have s2 : S.card=2 := by
    change finrank K U+2=5 at dr
    change finrank K U=S.card+1 at sum
    omega
  exact ⟨same,eq,s2⟩

#print axioms actual_minimum_three_unit_uniform_pair_core_form

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
