module
public import ERK12WidthEighteenMinimumVisibleQuarticTerminal
public import ERK12WidthEighteenMinimumRawQuinticBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem minimum_reflected_clock_stability
    (E : Submodule K (Fin 18→K)) (stable : E.map (diag (nodes A))≤E) :
    ∀ v∈E,diag (reflectedClock A) v∈E := by
  intro v ve
  have r : diag (reflectedClock A) v=v-diag (nodes A) v := by
    funext i
    simp only [diag_apply,Pi.sub_apply]
    change ((1:K)-nodes A i)*v i=v i-nodes A i*v i
    rw [sub_mul,one_mul]
  rw [r]
  exact E.sub_mem ve (stable (Submodule.mem_map_of_mem ve))

/-- The true first successor E7 is exactly the clock spread of
E6, of dimension fourteen, once the actual weighted sextic line
is already quartic-visible. The terminal-zero h band has three
paid marks at grade seven, not four; the living line gives the
fourth independent read. -/
theorem actual_minimum_visible_quartic_exact_grade_seven
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    {u : Fin 18→K} (u4 : u∈zeroSpace A 4) (ut : u t≠0) :
    WidthTreeRank A 7=14 ∧
      treeSpace A 7=treeSpace A 6⊔(treeSpace A 6).map (diag (nodes A)) := by
  let E := treeSpace A 6
  let S := E⊔E.map (diag (nodes A))
  let y := reflectedClock A
  let h := quadraticSeed A b
  let H := weightedBand y h 4
  let L := (zeroSpace A 5).map (diag b)
  let B := weightedBand y h 3
  have hBand : H=zeroAt (annih E) t := (D.hBand 4 (by decide)).symm.trans D.measured.backFull
  have nonstable : ¬ E.map (diag (nodes A))≤E := by
    intro stable
    have paid : (annih E).map (diag y)≤annih E :=
      annih_map_diag (minimum_reflected_clock_stability E stable)
    have shift : H.map (diag y)≤H := by
      rintro _ ⟨v,vH,rfl⟩
      rw [hBand] at vH ⊢
      have vPay := mem_zeroAt.mp vH
      exact mem_zeroAt.mpr ⟨paid (Submodule.mem_map_of_mem vPay.1),by rw [diag_apply,vPay.2,mul_zero]⟩
    have next : H⊔H.map (diag y)=weightedBand y h 5 := by
      change weightedBand y h 4⊔(weightedBand y h 4).map (diag y)=weightedBand y h (4+1)
      simp only [weightedBand_eq_actual_clock_chain]
      exact clock_chain_next (T:=diag y) (U:=⊥) (w:=h) (by simp) (by decide)
    rw [sup_eq_left.mpr shift] at next
    have r := congrArg (fun V : Submodule K (Fin 18→K)=>finrank K V) next
    change finrank K (weightedBand y h 4)=finrank K (weightedBand y h 5) at r
    rw [weightedBand_rank _ _ _ ((by decide : 4≤5).trans D.hSites),weightedBand_rank _ _ _ D.hSites] at r
    omega
  have gain : E<S := lt_of_le_of_ne le_sup_left (fun eq=>nonstable (le_sup_right.trans eq.ge))
  have rS := Submodule.finrank_lt_finrank_of_lt gain
  have exact6 : finrank K E=13 := by
    change WidthTreeRank A 6=13
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have toSeven : S≤treeSpace A 7 := sup_le (treeSpace_mono A (by decide))
    (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A 6))
  have L7 : L≤annih (treeSpace A 7) := by
    change (zeroSpace A 5).map (diag b)≤_
    rw [←actual_minimum_visible_quartic_weighted_eq_five last F u4 ut]
    exact paid_pure_weighted_image (m:=4) (n:=7) ho (by decide)
  have B7 : B≤annih (treeSpace A 7) := by
    change weightedBand y h 3≤_
    rw [←D.hBand 3 (by decide)]
    exact back_annih ho 7 3 (by decide)
  have independent : B⊓L=⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨a,l⟩ := Submodule.mem_inf.mp hv
    have rz : v t=0 := by
      obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp a
      rw [weightedEval_apply,show h t=0 from D.hTerminalZero,mul_zero]
    exact (Submodule.mem_bot K).mpr (F.weightedTerminal _ l rz)
  have dB : finrank K B=3 := weightedBand_rank _ _ _ ((by decide : 3≤5).trans D.hSites)
  have dL : finrank K L=1 := F.weightedRank
  have dBorel := Submodule.finrank_sup_add_finrank_inf_eq B L
  rw [independent,finrank_bot,add_zero,dB,dL] at dBorel
  have cap := Submodule.finrank_mono (sup_le B7 L7)
  have dual := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at dual
  have inc := Submodule.finrank_mono toSeven
  rw [exact6] at rS
  have exact7 : WidthTreeRank A 7=14 := by
    change finrank K (treeSpace A 7)=14
    omega
  refine ⟨exact7,(Submodule.eq_of_le_of_finrank_le toSeven ?_).symm⟩
  change finrank K (treeSpace A 7)≤finrank K S
  change WidthTreeRank A 7≤finrank K S
  rw [exact7]
  omega

#print axioms actual_minimum_visible_quartic_exact_grade_seven

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
