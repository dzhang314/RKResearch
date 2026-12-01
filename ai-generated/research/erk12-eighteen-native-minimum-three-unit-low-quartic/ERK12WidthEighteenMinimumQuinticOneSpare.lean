module
public import ERK12WidthEighteenMinimumRawQuinticRowFit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The original terminal-zero E5 annihilator has exactly one
spare line besides the five paid h moments. A generator of that
line can be chosen to vanish on *every* internal raw row, not
just on a selected interpolating set. No assumption on the
origin or living mask is used. -/
theorem actual_minimum_quintic_zero_terminal_one_spare
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t) :
    ∃ γ : Fin 18→K,γ≠0 ∧
      (∀ i : Fin 18,i≠0 → b i=0 → γ i=0) ∧
      zeroAt (annih (treeSpace A 5)) t=
        weightedBand (reflectedClock A) (quadraticSeed A b) 5⊔K∙γ := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let H := weightedBand y h 5
  let L := (zeroSpace A 5).map (diag b)
  let W := annih (treeSpace A 5)
  let Z := zeroAt W t
  have hw : H≤W := actual_minimum_delayed_h_five_marks_paid D
  have hz : H≤Z := by
    intro v hV
    refine mem_zeroAt.mpr ⟨hw hV,?_⟩
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hV
    rw [weightedEval_apply,show h t=0 from D.hTerminalZero,mul_zero]
  have lw : L≤W := (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)).trans
    (annih_antitone (treeSpace_mono A (by decide)))
  have outside : coordinate (K:=K) t∉treeSpace A 5 := by
    intro e
    have all : L≤⊥ := by
      intro v hv
      have solve := mem_annih.mp (lw hv) _ e
      rw [row_coordinate] at solve
      exact (Submodule.mem_bot K).mpr (F.weightedTerminal v hv solve)
    have rank := F.weightedRank
    change finrank K L=1 at rank
    rw [bot_unique all,finrank_bot] at rank
    omega
  have room := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin] at room
  change WidthTreeRank A 5+finrank K W=18 at room
  rw [(actual_width_eighteen_frame strict ho).numerical5,actual_width18_quintic_pure_rank_five strict ho] at room
  have rz : finrank K Z+1=finrank K W := finrank_zeroAt_annih (treeSpace A 5) t outside
  have h5 : finrank K H=5 := weightedBand_rank _ _ _ D.hSites
  have new : ∃ Lm : Fin 18→K,Lm∈Z ∧ Lm∉H := by
    by_contra! all
    have eq : H=Z := le_antisymm hz all
    rw [eq] at h5
    omega
  obtain ⟨Lm,lz,lh⟩ := new
  obtain ⟨P,p,fit⟩ := actual_minimum_quintic_annihilator_raw_fit strict ho f6 D F
    (mem_zeroAt.mp lz).1
  let v := weightedEval y h P
  have vh : v∈H := mem_weightedBand.mpr ⟨P,p,rfl⟩
  let γ := Lm-v
  have γz : γ∈Z := Z.sub_mem lz (hz vh)
  have γNew : γ∉H := by
    intro yes
    apply lh
    have back := H.add_mem yes vh
    change Lm-v+v∈H at back
    rwa [sub_add_cancel] at back
  have γnz : γ≠0 := fun z=>γNew (z.symm ▸ H.zero_mem)
  have space : Z=H⊔K∙γ := by
    have sub : H⊔K∙γ≤Z := sup_le hz ((Submodule.span_singleton_le_iff_mem _ _).mpr γz)
    have rank := Submodule.finrank_sup_span_singleton γNew
    exact (Submodule.eq_of_le_of_finrank_le sub (by omega)).symm
  refine ⟨γ,γnz,?_,space⟩
  intro i no raw
  change Lm i-weightedEval y h P i=0
  rw [weightedEval_apply,fit i no raw,sub_self]

/-- A single raw-cleared annihilator direction works
simultaneously for every genuine quartic pure. -/
theorem actual_minimum_quintic_quartics_paid_one_spare
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t) :
    ∃ γ : Fin 18→K,γ≠0 ∧ γ∈zeroAt (annih (treeSpace A 5)) t ∧
      (∀ i : Fin 18,i≠0 → b i=0 → γ i=0) ∧
      ∀ v∈zeroSpace A 4,∃ P : K[X],P.degree<(5:WithBot ℕ) ∧
        ∃ a : K,diag (quadraticSeed A b) v=
          weightedEval (reflectedClock A) (quadraticSeed A b) P+a•γ := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  obtain ⟨γ,nz,raw,space⟩ := actual_minimum_quintic_zero_terminal_one_spare strict ho f6 D F
  have yes : γ∈zeroAt (annih (treeSpace A 5)) t := by
    rw [space]
    exact (show K∙γ≤weightedBand (reflectedClock A) (quadraticSeed A b) 5⊔K∙γ from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  refine ⟨γ,nz,yes,raw,?_⟩
  intro v hv
  have paid : diag h v∈annih (treeSpace A 5) := by
    apply mem_annih.mpr
    intro u hu
    rw [show diag h v=diag v h by ext i; simp only [diag_apply,mul_comm],row_diag]
    have p := treeSpace_mul (zeroSpace_le_treeSpace A 4 hv) hu
    change diag v u∈treeSpace A 9 at p
    exact reflectedStageRow_treeSpace ho 9 1 (by decide) p
  have terminal : (diag h v) t=0 := by simp [diag_apply,h,D.hTerminalZero]
  have model : diag h v∈zeroAt (annih (treeSpace A 5)) t := mem_zeroAt.mpr ⟨paid,terminal⟩
  rw [space] at model
  obtain ⟨a,ah,g,gh,eq⟩ := Submodule.mem_sup.mp model
  obtain ⟨P,deg,rfl⟩ := mem_weightedBand.mp ah
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp gh
  exact ⟨P,deg,s,eq.symm⟩

#print axioms actual_minimum_quintic_zero_terminal_one_spare
#print axioms actual_minimum_quintic_quartics_paid_one_spare

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
