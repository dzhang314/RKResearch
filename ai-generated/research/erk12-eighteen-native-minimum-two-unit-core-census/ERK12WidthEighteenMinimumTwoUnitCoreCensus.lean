module
public import ERK12WidthEighteenMinimumTwoUnitCoreDecomposition

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem score_pad_mem_score_space {s : ℕ} (S : Finset (Fin s)) (v : Fin s→K) :
    scorePad S v∈scoreSpace K S := by
  apply mem_score_space.mpr
  intro i outside
  rw [score_pad_at,ite_eq_right outside]

/-- The length-two original core uses precisely three uniform masks:
either the three internal h-silent raw axes, or two such axes
and the equal-amplitude living unit pair. The mask positions
are not yet claimed early. -/
theorem actual_minimum_rank_two_two_unit_core_masks
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (two : (minimumLivingUnit A b).card=2)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) :
    ∃ j : Fin 18, j<t ∧ b j≠0 ∧ nodes A j=1 ∧ minimumLivingUnit A b={t,j} ∧ b t+b j=0 ∧
      (∀ v∈zeroSpace A 6,v t=v j) ∧
      let S := minimumSilentRawSites A b
      let R := scoreSpace K S
      (U=R ∧ S.card=3) ∨ (U=R⊔K∙minimumUnitPairMask K j t ∧ S.card=2) := by
  classical
  obtain ⟨j,jt,bj,cj,peers,oppose,same,decomp⟩ :=
    actual_minimum_two_unit_core_coordinate_decomposition strict ho last D F two Head quiet
  refine ⟨j,jt,bj,cj,peers,oppose,same,?_⟩
  let S := minimumSilentRawSites A b
  let R := scoreSpace K S
  let s := minimumUnitPairMask K j t
  have r3 : finrank K U=3 := by have n:=Head.rank; omega
  have sub : R≤U := actual_minimum_silent_raw_space_in_core strict ho F Head
  have dR := score_space_rank (K:=K) S
  have atT : s t=1 := by
    change minimumUnitPairMask K j t t=1
    rw [minimum_unit_pair_mask_at (ne_of_lt jt),ite_eq_left (Or.inr rfl)]
  change (U=R ∧ S.card=3) ∨ (U=R⊔K∙s ∧ S.card=2)
  by_cases no : ∀ v∈U,v t=0
  · have eq : U=R := by
      apply (le_antisymm _ sub)
      intro v hv
      have co := decomp v hv
      rw [no v hv,zero_smul,add_zero] at co
      rw [co]
      exact score_pad_mem_score_space S v
    change finrank K R=S.card at dR
    rw [eq,dR] at r3
    exact Or.inl ⟨eq,r3⟩
  · obtain ⟨v,hv,nz⟩ : ∃ v∈U,v t≠0 := by
      by_contra! all
      exact no all
    have co := decomp v hv
    have vf : v t•s∈U := by
      have r := U.sub_mem hv (sub (score_pad_mem_score_space S v))
      have e := congrArg (fun u=>u-scorePad S v) co
      change v-scorePad S v=(scorePad S v+v t•s)-scorePad S v at e
      rw [add_sub_cancel_left] at e
      exact e ▸ r
    have su : s∈U := (U.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr nz)).mp vf
    have eq : U=R⊔K∙s := by
      apply le_antisymm ?_ (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr su))
      intro x hx
      exact Submodule.mem_sup.mpr ⟨_,score_pad_mem_score_space S x,_,
        Submodule.mem_span_singleton.mpr ⟨x t,rfl⟩,(decomp x hx).symm⟩
    have dis : R⊓K∙s=⊥ := by
      apply bot_unique
      intro x hx
      obtain ⟨xr,line⟩ := Submodule.mem_inf.mp hx
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp line
      have outside : t∉S := fun yes=>last.live ((mem_minimumSilentRawSites t).mp yes).2.1
      have az := mem_score_space.mp xr t outside
      change a*s t=0 at az
      rw [atT,mul_one] at az
      rw [az,zero_smul]
      exact (⊥ : Submodule K (Fin 18→K)).zero_mem
    have ns : s≠0 := by
      intro z
      rw [z,Pi.zero_apply] at atT
      exact zero_ne_one atT
    have dims := Submodule.finrank_sup_add_finrank_inf_eq R (K∙s)
    rw [←eq,dis,finrank_bot,add_zero,r3,finrank_span_singleton ns] at dims
    change finrank K R=S.card at dR
    exact Or.inr ⟨eq,by omega⟩

#print axioms actual_minimum_rank_two_two_unit_core_masks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
