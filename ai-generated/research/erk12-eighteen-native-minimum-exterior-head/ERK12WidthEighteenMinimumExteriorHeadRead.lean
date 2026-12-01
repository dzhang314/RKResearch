module
public import ERK12WidthEighteenMinimumActiveRawSextic
public import ERK12WidthEighteenMinimumTwoUnitCoreCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A quiet core cannot absorb an actual active raw mark; therefore
the actual head reads nonzero at every such original stage. -/
theorem actual_minimum_head_nonzero_on_internal_raw_active
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    {i : Fin 18} (active : minimumInternalH A b i≠0) : w i≠0 := by
  intro gone
  obtain ⟨_,_,hi⟩ := minimum_internal_h_active active
  obtain ⟨v,vg,vNZ⟩ := actual_minimum_raw_active_coordinate_has_sextic strict ho f6 F active
  have v6 := (Submodule.mem_inf.mp vg).1
  rw [Head.six] at v6
  obtain ⟨u,uU,P,_,expr⟩ := HeadFiber.exists_poly v6
  have zeroU : u i=0 := (mul_eq_zero.mp (quiet u uU i)).resolve_left hi
  have z := congrFun expr i
  change v i=u i+weightedEval (nodes A) w P i at z
  rw [zeroU,weightedEval_apply,gone,mul_zero,zero_add] at z
  exact vNZ z

/-- If the whole core is raw, the living terminal observation
must come from the head itself. The nonzero image is an actual
property of the F5 weighting, not a chosen normalization. -/
theorem actual_minimum_raw_core_terminal_head_nonzero
    {t : Fin 18} (last : LastActive b t) (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (coreRaw : U≤ghostSpace b) : w t≠0 := by
  intro gone
  let L := (zeroSpace A 5).map (diag b)
  have bot : L=⊥ := by
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    apply (Submodule.mem_bot K).mpr
    apply F.weightedTerminal
    · exact Submodule.mem_map_of_mem hv
    · have read := hv
      rw [Head.five] at read
      obtain ⟨u,hu,P,_,expr⟩ := HeadFiber.exists_poly read
      have ut := (mul_eq_zero.mp (mem_ghostSpace.mp (coreRaw hu) t)).resolve_left last.live
      rw [diag_apply,expr,Pi.add_apply,ut,weightedEval_apply,gone,mul_zero,zero_add,mul_zero]
  have rank := F.weightedRank
  change finrank K L=1 at rank
  rw [bot,finrank_bot] at rank
  omega

/-- In the all-raw quiet core branch no internal active raw clock
can equal numerical one. A genuine raw sextic would then force
a root of its head multiplier at that very clock. -/
theorem actual_minimum_raw_core_raw_active_nonunit
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (last : LastActive b t) (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (coreRaw : U≤ghostSpace b)
    (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    {i : Fin 18} (active : minimumInternalH A b i≠0) : nodes A i≠1 := by
  intro unit
  obtain ⟨_,_,hi⟩ := minimum_internal_h_active active
  obtain ⟨v,vH,vNZ⟩ := actual_minimum_raw_active_coordinate_has_sextic strict ho f6 F active
  obtain ⟨pv,raw⟩ := Submodule.mem_inf.mp vH
  have wt := actual_minimum_raw_core_terminal_head_nonzero last F Head coreRaw
  rw [Head.six] at pv
  obtain ⟨u,uU,P,_,expr⟩ := HeadFiber.exists_poly pv
  have ut := (mul_eq_zero.mp (mem_ghostSpace.mp (coreRaw uU) t)).resolve_left last.live
  have vt := (mul_eq_zero.mp (mem_ghostSpace.mp raw t)).resolve_left last.live
  have atT := congrFun expr t
  change v t=u t+weightedEval (nodes A) w P t at atT
  rw [ut,vt,zero_add,weightedEval_apply,D.terminalUnit] at atT
  have pOne : P.eval 1=0 := (mul_eq_zero.mp atT.symm).resolve_right wt
  have ui := (mul_eq_zero.mp (quiet u uU i)).resolve_left hi
  have atI := congrFun expr i
  change v i=u i+weightedEval (nodes A) w P i at atI
  rw [ui,zero_add,weightedEval_apply,unit,pOne,zero_mul] at atI
  exact vNZ atI

#print axioms actual_minimum_head_nonzero_on_internal_raw_active
#print axioms actual_minimum_raw_core_terminal_head_nonzero
#print axioms actual_minimum_raw_core_raw_active_nonunit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
