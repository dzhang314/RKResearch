module
public import ERK12WidthEighteenMinimumExteriorHeadRead
public import ERK12WidthEighteenMinimumActiveRawDistinct

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def minimumActiveRawSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Finset (Fin 18) :=
  ((physicalZeroSites b).erase 0).filter (fun i=>quadraticSeed A b i≠0)

theorem mem_minimumActiveRawSites (i : Fin 18) :
    i∈minimumActiveRawSites A b ↔ i≠0 ∧ b i=0 ∧ quadraticSeed A b i≠0 := by
  simp [minimumActiveRawSites,and_assoc]

theorem actual_minimum_active_plus_silent_raw_count
    (strict : ∀ i k,i≤k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) :
    (minimumActiveRawSites A b).card+(minimumSilentRawSites A b).card=9 := by
  let S := (physicalZeroSites b).erase (0:Fin 18)
  have H : S.filter (fun i=>¬quadraticSeed A b i≠0)=minimumSilentRawSites A b := by
    ext i
    simp [S,mem_minimumSilentRawSites,and_assoc]
  have split := Finset.card_filter_add_card_filter_not (s:=S) (fun i=>quadraticSeed A b i≠0)
  rw [H] at split
  have n := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).1
  exact split.trans n

/-- On the all-raw three-mask branch with two living unit scores,
the first living unit peer must carry nonzero h. Otherwise a
genuine paid scalar cardinal probe would isolate a nonzero
component of h times the quartic head on the six internal raw sites. -/
theorem actual_minimum_two_unit_raw_core_peer_h_active
    (strict : ∀ i k,i≤k→ A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t j : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (peers : minimumLivingUnit A b={t,j})
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (quartic : w∈zeroSpace A 4) (silentThree : (minimumSilentRawSites A b).card=3) :
    quadraticSeed A b j≠0 := by
  intro bad
  let R := minimumActiveRawSites A b
  let h := quadraticSeed A b
  let c := nodes A
  have six : R.card=6 := by
    have n := actual_minimum_active_plus_silent_raw_count strict ho f6 F
    change R.card+(minimumSilentRawSites A b).card=9 at n
    omega
  have Rinj : Set.InjOn c R := by
    intro i hi k hk eq
    have good (u : Fin 18) (hu : u∈R) : minimumInternalH A b u≠0 := by
      obtain ⟨u0,ub,uh⟩ := (mem_minimumActiveRawSites u).mp hu
      simpa [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,u0,ub] using uh
    exact actual_minimum_quiet_raw_active_distinct strict ho F Head quiet (good i hi) (good k hk) eq
  have only (i : Fin 18) (off : i∉R) : h i*w i=0 := by
    by_cases origin : i=0
    · have w0 : w 0=0 := origin_zeroSpace strict 4 quartic
      rw [origin,w0,mul_zero]
    · by_cases raw : b i=0
      · have zero : h i=0 := by
          by_contra hn
          exact off ((mem_minimumActiveRawSites i).mpr ⟨origin,raw,hn⟩)
        rw [zero,zero_mul]
      · by_cases unit : c i=1
        · have q : i∈minimumLivingUnit A b := Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr raw,unit⟩
          rw [peers] at q
          have hits : i=t∨i=j := by simpa using q
          rcases hits with it|ij
          · rw [it,show h t=0 from D.hTerminalZero,zero_mul]
          · rw [ij,show h j=0 from bad,zero_mul]
        · rw [F.pure_off_unit (zeroSpace_mono A (by decide : 4≤6) quartic) raw unit,mul_zero]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<R.card)
  obtain ⟨i0,bi,ih⟩ := (mem_minimumActiveRawSites i).mp hi
  have iActive : minimumInternalH A b i≠0 := by
    simpa [minimumInternalH,ghostRestrictRow,minimumInternalMaskWeights,i0,bi] using ih
  have wi := actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet iActive
  let T := (R.erase i).image c
  have no : c i∉T := by
    intro found
    obtain ⟨k,kin,eq⟩ := Finset.mem_image.mp found
    exact (Finset.mem_erase.mp kin).1 (Rinj ((Finset.mem_erase.mp kin).2) hi eq)
  let P := nodalHull T
  have dP : P.natDegree≤5 := by
    change (nodalHull T).natDegree≤5
    rw [natDegree_nodalHull]
    exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hi,six])
  have charged := treeSpace_mul (zeroSpace_le_treeSpace A 4 quartic)
    (evalNodes_mem_treeSpace A P dP)
  change diag w (evalNodes A P)∈treeSpace A 9 at charged
  have pay := reflectedStageRow_treeSpace ho 9 1 (by decide) charged
  change row h (diag w (evalNodes A P))=0 at pay
  simp only [row_apply,dotProduct,diag_apply,evalNodes_apply,mul_assoc] at pay
  have isolate : (∑ k : Fin 18,h k*(w k*P.eval (c k)))=h i*(w i*P.eval (c i)) := by
    apply Finset.sum_eq_single i
    · intro k _ diff
      by_cases inR : k∈R
      · have into : c k∈T := Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨diff,inR⟩,rfl⟩
        rw [show P.eval (c k)=0 from nodalHull_eval_of_mem into,mul_zero,mul_zero]
      · rw [←mul_assoc,only k inR,zero_mul]
    · simp
  have nonzero : P.eval (c i)≠0 := by
    change (∏ x∈T,(X-C x)).eval (c i)≠0
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun e=>no (e.symm ▸ hx))
  change (∑ k : Fin 18,h k*(w k*P.eval (c k)))=0 at pay
  rw [isolate] at pay
  exact (mul_ne_zero ih (mul_ne_zero wi nonzero)) pay

#print axioms actual_minimum_active_plus_silent_raw_count
#print axioms actual_minimum_two_unit_raw_core_peer_h_active

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
