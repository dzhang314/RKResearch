module
public import ERK12WidthEighteenMinimumThreeUnitAmplitude
public import ERK12WidthEighteenMinimumExteriorGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Actual exterior geometry for all surviving three-unit masks.
A repeated nonterminal exterior head can occur only at unit,
with two different nonzero living amplitudes. An exterior
dormant clock zero must be the original live physical origin. -/
theorem actual_minimum_three_unit_exterior_geometry
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t p q : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    (pt : p<t) (qt : q<t) (pq : p≠q) (peers : minimumLivingUnit A b={p,q,t})
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (hasPair : Prop)
    (rawCore : ¬hasPair→U≤ghostSpace b)
    (pairClean : hasPair→w q=0)
    (cover : ∀ i,live U i↔i∈minimumSilentRawSites A b∨(hasPair∧(i=p∨i=t))) :
    (∀ {i j : Fin 18}, i < t → j < t → ¬live U i → ¬live U j →
      w i≠0 → w j≠0 → nodes A i=nodes A j → i≠j → nodes A i=1 ∧ w i≠w j) ∧
    (∀ i,¬live U i→ w i=0→nodes A i=0→i=0) := by
  have three : (minimumLivingUnit A b).card=3 := by simp [peers,pq,ne_of_lt pt,ne_of_lt qt]
  obtain ⟨b0,i0,six,inj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  have w5 := zeroSpace_mono A (by decide : 4≤5) w4
  have w6 := zeroSpace_mono A (by decide : 4≤6) w4
  have rawActive {i : Fin 18} (ext : ¬live U i) (bi : b i=0) : minimumInternalH A b i≠0 := by
    have no : i≠0 := fun e=>b0 (e ▸ bi)
    have h : quadraticSeed A b i≠0 :=
      fun s=>ext ((cover i).mpr (Or.inl ((mem_minimumSilentRawSites i).mpr ⟨no,bi,s⟩)))
    exact minimum_internal_h_of_actual_raw no bi h
  have noUnitLiveWithPair {i : Fin 18} (pre : i<t) (ext : ¬live U i)
      (nz : w i≠0) (bi : b i≠0) : nodes A i=1 ∧ ¬hasPair := by
    have unit : nodes A i=1 := by
      by_contra nonunit
      exact nz (F.pure_off_unit w6 bi nonunit)
    refine ⟨unit,fun yes=>?_⟩
    have r := (minimum_mem_living_unit i).mpr ⟨bi,unit⟩
    rw [peers] at r
    simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with ip|iq|it
    · exact ext ((cover i).mpr (Or.inr ⟨yes,Or.inl ip⟩))
    · exact nz (iq.symm ▸ pairClean yes)
    · exact (ne_of_lt pre) it
  have pDiff {i j : Fin 18} (it : i<t) (jt : j<t) (neq : i≠j)
      (bi : b i≠0) (bj : b j≠0) (ci : nodes A i=1) (cj : nodes A j=1)
      (wi : w i≠0) (wj : w j≠0) (raw : ¬hasPair) : w i≠w j := by
    obtain ⟨a,d,ad,dt,set⟩ := actual_minimum_three_unit_physical_peers last D three
    have wt := actual_minimum_raw_core_terminal_head_nonzero last F Head (rawCore raw)
    have fork := actual_minimum_three_unit_amplitude_fork strict ho f6 last D F ad dt set w5 wt
    have hit (k : Fin 18) (kt : k<t) (bk : b k≠0) (ck : nodes A k=1) : k=a∨k=d := by
      have s := (minimum_mem_living_unit k).mpr ⟨bk,ck⟩
      rw [set] at s
      simp only [Finset.mem_insert,Finset.mem_singleton] at s
      rcases s with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact ((ne_of_lt kt) h).elim
    have inI := hit i it bi ci
    have inJ := hit j jt bj cj
    rcases inI with ia|id <;> rcases inJ with ja|jd
    · exact (neq (ia.trans ja.symm)).elim
    · rw [ia] at wi ⊢
      rw [jd] at wj ⊢
      rcases fork with h|h|h
      · exact (wj h.2.1).elim
      · exact (wi h.2.1).elim
      · exact h.2.2.1
    · rw [id] at wi ⊢
      rw [ja] at wj ⊢
      rcases fork with h|h|h
      · exact (wi h.2.1).elim
      · exact (wj h.2.1).elim
      · exact Ne.symm h.2.2.1
    · exact (neq (id.trans jd.symm)).elim
  refine ⟨?_,?_⟩
  · intro i j it jt ix jx wi wj same ne
    by_cases bi : b i=0
    · by_cases bj : b j=0
      · exact (ne (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
          (rawActive ix bi) (rawActive jx bj) same)).elim
      · obtain ⟨unit,raw⟩ := noUnitLiveWithPair jt jx wj bj
        exact (actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F Head (rawCore raw)
          quiet (rawActive ix bi) (same.trans unit)).elim
    · obtain ⟨ci,raw⟩ := noUnitLiveWithPair it ix wi bi
      by_cases bj : b j=0
      · exact (actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F Head (rawCore raw)
          quiet (rawActive jx bj) (same.symm.trans ci)).elim
      · exact ⟨ci,pDiff it jt ne bi bj ci (same.symm.trans ci) wi wj raw⟩
  · intro i ext wi ci
    by_cases bi : b i=0
    · exact (actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet
        (rawActive ext bi) wi).elim
    · have off : nodes A i≠1 := fun z=>zero_ne_one (ci.symm.trans z)
      have loc := (minimum_mem_living_off_unit i).mpr ⟨bi,off⟩
      exact inj loc i0 (ci.trans (minimum_strict_origin_clock_zero strict).symm)

#print axioms actual_minimum_three_unit_exterior_geometry

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
