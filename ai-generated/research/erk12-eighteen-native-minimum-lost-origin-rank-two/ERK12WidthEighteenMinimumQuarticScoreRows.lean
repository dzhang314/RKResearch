module
public import ERK12WidthEighteenMinimumSevenScoreBasis

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The shared supported E5 annihilator works for every actual
quartic pure. A terminal-zero h product has *no* coefficient on
the living unit line, because its terminal read is injective. -/
theorem actual_minimum_seven_scores_weighted_quartics
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1) :
    ∃ γ : Fin 18→K,γ∈scoreSpace K S ∧ γ≠0 ∧ row γ 1=0 ∧
      ∀ v∈zeroSpace A 4,∃ P : K[X], P.degree<(5:WithBot ℕ) ∧
        ∃ a : K,diag (quadraticSeed A b) v=
          weightedEval (reflectedClock A) (quadraticSeed A b) P+a•γ := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let H := weightedBand y h 5
  let L := (zeroSpace A 5).map (diag b)
  obtain ⟨γ,γs,γn,γpoly,basis⟩ := actual_minimum_seven_score_annihilator_basis
    strict ho f6 D F S seven scores offUnit
  have no : t∉S := fun here=>(offUnit t here) D.terminalUnit
  have γt := mem_score_space.mp γs t no
  have γmean : row γ 1=0 := by
    apply mem_annih.mp γpoly
    rw [show (1:Fin 18→K)=evalNodes A 1 by ext i; simp,evalNodes_eq_coeffEval (q:=5) A 1 (by simp)]
    exact LinearMap.mem_range_self _ _
  refine ⟨γ,γs,γn,γmean,?_⟩
  intro v hv
  let k := diag h v
  have paid : k∈annih (treeSpace A 5) := by
    apply mem_annih.mpr
    intro u hu
    change row (diag h v) u=0
    rw [show diag h v=diag v h by ext i; simp only [diag_apply,mul_comm],row_diag]
    have p := treeSpace_mul (zeroSpace_le_treeSpace A 4 hv) hu
    change diag v u∈treeSpace A 9 at p
    exact reflectedStageRow_treeSpace ho 9 1 (by decide) p
  rw [basis] at paid
  change k∈H⊔L⊔K∙γ at paid
  obtain ⟨u,hu,l,hl,eq⟩ := Submodule.mem_sup.mp paid
  obtain ⟨d,dH,f,fL,defn⟩ := Submodule.mem_sup.mp hu
  rw [←defn] at eq
  obtain ⟨P,Pdegree,rfl⟩ := mem_weightedBand.mp dH
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hl
  have atT := congrFun eq t
  change (weightedEval y h P t+f t)+a*γ t=h t*v t at atT
  simp only [weightedEval_apply,show h t=0 from D.hTerminalZero,γt,mul_zero,zero_mul,zero_add,add_zero] at atT
  rw [F.weightedTerminal f fL atT,add_zero] at eq
  exact ⟨P,Pdegree,a,eq.symm⟩

#print axioms actual_minimum_seven_scores_weighted_quartics

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
