module
public import ERK12WidthEighteenMinimumInternalRawKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The full sixth flag is not stable. Its largest stable subspace
is still exactly the original stable core of the quintic. -/
theorem MinimumLiveHead.invariant_six_inside {r : ℕ}
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (F : MinimumLiveHead A r U w)
    {V : Submodule K (Fin 18→K)} (stable : V.map (diag (nodes A))≤V)
    (inc : V≤zeroSpace A 6) : V≤U := by
  let c := nodes A
  have mask := clock_mask_invariant (fun _ hv=>stable (Submodule.mem_map_of_mem hv))
  intro v hv
  have e : assembleBlocks c (fun _=>v)=v := by
    funext i
    exact assembleBlocks_apply c _ i
  rw [←e,assembleBlocks]
  apply U.sum_mem
  intro a _
  exact F.localized (inc (mask a v hv)) (a:=a) (fun i no=>by
    change c i≠a at no
    simp [blockMask,no])

private theorem internal_raw_clock_stable (a : Fin 18→K) :
    (ghostSpace a).map (diag (nodes A))≤ghostSpace a := by
  rintro _ ⟨v,hv,rfl⟩
  apply mem_ghostSpace.mpr
  intro i
  have z := mem_ghostSpace.mp hv i
  rw [diag_apply,mul_left_comm,z,mul_zero]

variable [CharZero K]

/-- Actual aligned delayed and growing visible f6=6 has exactly
nine internal physical zero weights and at least six distinct
internal raw h-active clock labels. The original origin may be
raw or living. No prior lower bound on the zero count is used. -/
theorem actual_minimum_delayed_visible_internal_raw_census
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) :
    ((physicalZeroSites b).erase 0).card=9 ∧
      6≤(weightedSites (reflectedClock A) (minimumInternalH A b)).card := by
  classical
  let a := minimumInternalMaskWeights b
  let y := reflectedClock A
  let h := minimumInternalH A b
  let ell := (weightedSites y h).card
  let H : Submodule K (Fin 18→K) := zeroSpace A 6⊓ghostSpace b
  let R := (weightedEval y h).range
  let V := ghostSpace a⊓annih R
  let z := (physicalZeroSites a).card
  obtain ⟨r,U,w,L⟩ := actual_minimum_live_head strict ho f6
  have dU := L.rank
  have r2 := L.lengthLower
  have rRank : finrank K R=ell := by
    rw [show R=(weightedEval y h).range from rfl,←weightedBand_eq_range y h ell le_rfl]
    exact weightedBand_rank _ _ _ le_rfl
  have basis : weightedBand y h 4≤R := by
    intro v hv
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hv
    exact ⟨P,rfl⟩
  have into : V≤H := by
    change V≤(zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))
    rw [actual_minimum_internal_raw_six_kernel strict ho F]
    exact inf_le_inf le_rfl (annih_antitone basis)
  have rs : R.map (diag (nodes A))≤R := by
    rintro _ ⟨u,hu,rfl⟩
    have uy : diag y u∈R := weighted_range_clock y h hu
    have e : diag (nodes A) u=u-diag y u := by
      funext i
      simp only [y,reflectedClock,diag_apply,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,sub_sub_cancel]
    rw [e]
    exact R.sub_mem hu uy
  have anInv : (annih R).map (diag (nodes A))≤annih R :=
    annih_map_diag (Submodule.map_le_iff_le_comap.mp rs)
  have inv : V.map (diag (nodes A))≤V := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨vraw,vR⟩ := Submodule.mem_inf.mp hv
    exact Submodule.mem_inf.mpr
      ⟨internal_raw_clock_stable a (Submodule.mem_map_of_mem vraw),
        anInv (Submodule.mem_map_of_mem vR)⟩
  have core := Submodule.finrank_mono (L.invariant_six_inside inv (into.trans inf_le_left))
  have rawR : R≤ghostSpace a := by
    rintro _ ⟨P,rfl⟩
    apply mem_ghostSpace.mpr
    intro i
    by_cases raw : a i=0
    · rw [raw,zero_mul]
    · change minimumInternalMaskWeights b i≠0 at raw
      simp only [h,minimumInternalH,weightedEval_apply,ghostRestrictRow,if_neg raw,mul_zero]
  have balance := finrank_ghost_restricted_annihilator rawR
  change finrank K V+finrank K R=finrank K (ghostSpace a) at balance
  rw [rRank,finrank_ghostSpace_eq_card] at balance
  change finrank K V+ell=z at balance
  have count := ghost_inf_masked_annihilator_rank a (treeSpace A 6)
  change _+finrank K ((annih (treeSpace A 6)).map
    (diag (ghostIndicator (minimumInternalMaskWeights b))))=_ at count
  rw [actual_minimum_delayed_internal_annihilator_mask F,weightedBand_rank_min,
    finrank_ghostSpace_eq_card] at count
  change finrank K (ghostSpace (minimumInternalMaskWeights b)⊓treeSpace A 6 :
    Submodule K (Fin 18→K))+min 4 ell=z at count
  rw [←actual_anchored_raw_six_eq_internal_mask strict ho] at count
  change WidthGhostRank A b 6+min 4 ell=z at count
  rw [F.rawSix] at count
  have el : 4≤ell := by omega
  rw [min_eq_left el] at count
  have z9 : z=9 := by omega
  change (physicalZeroSites (minimumInternalMaskWeights b)).card=9 at z9
  rw [minimum_internal_raw_mask_zero_sites] at z9
  exact ⟨z9,by change 6≤ell; omega⟩

#print axioms MinimumLiveHead.invariant_six_inside
#print axioms actual_minimum_delayed_visible_internal_raw_census

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
