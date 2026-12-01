module
public import ERK12WidthEighteenScoreSupportMask
public import ERK12WidthEighteenMinimumRawQuinticBand
public import ERK12WidthEighteenMinimumOffUnitDistinct

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- All original quintic pure reads vanish on the literal origin and
on every true living nonunit row in the delayed visible chart. -/
theorem minimum_visible_quintic_score_pure_zero
    (strict : ∀ i k,i≤k → A i k=0) {t : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t) {v : Fin 18→K}
    (pure : v∈zeroSpace A 5) {i : Fin 18}
    (src : b i≠0 ∨ i=0) (off : nodes A i≠1) : v i=0 := by
  rcases src with live|origin
  · exact F.pure_off_unit (zeroSpace_mono A (by decide : 5≤6) pure) live off
  · subst i
    exact origin_zeroSpace strict 5 pure

/-- The seventh genuine annihilator direction is supported on the
seven original scores. It is independent of the five h marks and
the living unit line because it vanishes on every internal ghost. -/
theorem actual_minimum_seven_score_annihilator_basis
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1) :
    ∃ γ : Fin 18→K,γ∈scoreSpace K S ∧ γ≠0 ∧
      γ∈annih (LinearMap.range (coeffEval A 5)) ∧
      annih (treeSpace A 5)=
        weightedBand (reflectedClock A) (quadraticSeed A b) 5⊔
          (zeroSpace A 5).map (diag b)⊔K∙γ := by
  classical
  let y := reflectedClock A
  let h := quadraticSeed A b
  let H := weightedBand y h 5
  let L := (zeroSpace A 5).map (diag b)
  let U := H⊔L
  let W := annih (treeSpace A 5)
  obtain ⟨γ,γG,γNZ,γPoly⟩ := exists_score_supported_nominal_annihilator
    (q:=5) A S (by omega)
  have γW : γ∈W := by
    apply mem_annih.mpr
    intro u hu
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hu
    obtain ⟨f,hf,v,hv,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add,mem_annih.mp γPoly f hf,zero_add]
    simp only [row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases has : i∈S
    · rw [minimum_visible_quintic_score_pure_zero strict F hv (scores i has) (offUnit i has),mul_zero]
    · rw [mem_score_space.mp γG i has,zero_mul]
  have hu : H≤W := actual_minimum_delayed_h_five_marks_paid D
  have lw : L≤W := (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)).trans
    (annih_antitone (treeSpace_mono A (by decide)))
  have dimH : finrank K H=5 := weightedBand_rank _ _ _ D.hSites
  have dimL : finrank K L=1 := F.weightedRank
  have hzero (v : Fin 18→K) (hv : v∈H) : v t=0 := by
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hv
    rw [weightedEval_apply,show h t=0 from D.hTerminalZero,mul_zero]
  have empty : H⊓L=⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨vh,vl⟩ := Submodule.mem_inf.mp hv
    exact (Submodule.mem_bot K).mpr (F.weightedTerminal v vl (hzero v vh))
  have dimU := Submodule.finrank_sup_add_finrank_inf_eq H L
  rw [empty,finrank_bot,add_zero,dimH,dimL] at dimU
  change finrank K U=6 at dimU
  have rawMany := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).2
  have new : γ∉U := by
    intro inside
    obtain ⟨u,uH,v,vL,eq⟩ := Submodule.mem_sup.mp inside
    obtain ⟨P,Pdeg,rfl⟩ := mem_weightedBand.mp uH
    let T := weightedSites y (minimumInternalH A b)
    have pzero : P=0 := by
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      · have enough : 5≤T.card := by
          change 6≤T.card at rawMany
          omega
        exact Pdeg.trans_le (by exact_mod_cast enough)
      · intro a found
        obtain ⟨i,active,atA⟩ := mem_weightedSites.mp found
        have mask : minimumInternalMaskWeights b i=0 := by
          by_contra off
          exact active (by simp [minimumInternalH,ghostRestrictRow,off])
        have i0 : i≠0 := by
          intro origin
          subst i
          simpa [minimumInternalMaskWeights] using mask
        have bi : b i=0 := by simpa [minimumInternalMaskWeights,i0] using mask
        have hs : h i≠0 := by simpa only [minimumInternalH,ghostRestrictRow,ite_eq_left mask,h] using active
        have notScore : i∉S := fun here=>(scores i here).elim (fun live=>live bi) i0
        have zeroγ : γ i=0 := mem_score_space.mp γG i notScore
        have zeroL : v i=0 := by
          obtain ⟨l,_,rfl⟩ := vL
          rw [diag_apply,bi,zero_mul]
        have m := congrFun eq i
        change y i=a at atA
        change weightedEval y h P i+v i=γ i at m
        rw [weightedEval_apply,atA,zeroL,add_zero,zeroγ] at m
        exact (mul_eq_zero.mp m).resolve_right hs
    change weightedEval y h P+v=γ at eq
    rw [pzero,map_zero,zero_add] at eq
    apply γNZ
    funext i
    by_cases has : i∈S
    · rw [←eq]
      exact F.weightedUnit v vL i (offUnit i has)
    · exact mem_score_space.mp γG i has
  have dimW := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin] at dimW
  change WidthTreeRank A 5+finrank K W=18 at dimW
  rw [(actual_width_eighteen_frame strict ho).numerical5,actual_width18_quintic_pure_rank_five strict ho] at dimW
  have full : U⊔K∙γ≤W :=
    sup_le (sup_le hu lw) ((Submodule.span_singleton_le_iff_mem _ _).mpr γW)
  have dim := Submodule.finrank_sup_span_singleton new
  refine ⟨γ,γG,γNZ,γPoly,?_⟩
  change W=U⊔K∙γ
  exact (Submodule.eq_of_le_of_finrank_le full (by omega)).symm

#print axioms actual_minimum_seven_score_annihilator_basis

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
