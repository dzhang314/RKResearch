module
public import ERK12WidthEighteenMinimumDelayedVisibleKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem MinimumDelayedVisibleGrowth.pure_off_unit {t i : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t) {v : Fin 18→K}
    (paid : v∈zeroSpace A 6) (live : b i≠0) (off : nodes A i≠1) :
    v i=0 := by
  have weighted : diag b v∈(zeroSpace A 6).map (diag b) := Submodule.mem_map_of_mem paid
  rw [F.weightedEquality] at weighted
  have z := F.weightedUnit _ weighted i off
  rw [diag_apply] at z
  exact (mul_eq_zero.mp z).resolve_left live

/-- Distinct living original rows cannot share a nonunit numerical
clock. Their weighted pure reads are zero; a literal contrast would
localize a nonzero row of the terminal-zero h band. -/
theorem minimum_delayed_distinct_living_off_unit
    (ho : HasOrder 12 A b) {t i j : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (bi : b i≠0) (bj : b j≠0) (off : nodes A i≠1)
    (same : nodes A i=nodes A j) :
    i=j := by
  classical
  by_contra ne
  have offJ : nodes A j≠1 := same ▸ off
  let q := coordinate (K:=K) i-coordinate j
  have eq : ∀v∈treeSpace A 6,v i=v j := by
    intro v hv
    rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
    obtain ⟨_,⟨a,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    change coeffEval A 6 a i+w i=coeffEval A 6 a j+w j
    rw [F.pure_off_unit hw bi off,F.pure_off_unit hw bj offJ]
    simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,same]
  have w : q∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro v hv
    change row (coordinate i-coordinate j) v=0
    rw [row_apply,dotProduct_comm,←row_apply,map_sub,row_coordinate,row_coordinate,sub_eq_zero]
    exact eq v hv
  have ni : t≠i := fun e=>off (e ▸ D.terminalUnit)
  have nj : t≠j := fun e=>offJ (e ▸ D.terminalUnit)
  have cut : q∈zeroAt (annih (treeSpace A 6)) t := mem_zeroAt.mpr
    ⟨w,by simp [q,coordinate,ni,nj]⟩
  rw [←D.measured.backFull,D.hBand 4 (by decide)] at cut
  have er : reflectedClock A i=reflectedClock A j := by simp [reflectedClock,same]
  have z := weightedBand_single_clock_eq_zero D.hSites cut (a:=reflectedClock A i)
    (fun k hk=>by
      have ki : k≠i := fun e=>hk (by rw [e])
      have kj : k≠j := fun e=>hk (by rw [e]; exact er.symm)
      simp [q,coordinate,ki,kj])
  have n := congrFun z i
  simp [q,coordinate,ne] at n

/-- The true nonzero unit-supported weighted line cannot have only
the selected last-active row as a nonzero weighted peer. -/
theorem minimum_delayed_visible_unit_has_peer
    (ho : HasOrder 12 A b) {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) :
    ∃ j : Fin 18,j≠t ∧ b j≠0 ∧ nodes A j=1 := by
  classical
  let L := (zeroSpace A 5).map (diag b)
  have nonbot : L≠⊥ := by
    intro eq
    have d := F.weightedRank
    change finrank K L=1 at d
    rw [eq,finrank_bot] at d
    omega
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonbot
  have vt : v t≠0 := fun z=>nz (F.weightedTerminal v hv z)
  have paid : v∈annih (treeSpace A 6) :=
    paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) hv
  have read := mem_annih.mp paid _ (one_mem_treeSpace A 6)
  have total : ∑ i,v i=0 := by
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using read
  by_contra no
  have quiet (i : Fin 18) (it : i≠t) : v i=0 := by
    by_cases bi : b i=0
    · obtain ⟨u,_,rfl⟩ := hv
      rw [diag_apply,bi,zero_mul]
    · exact F.weightedUnit v hv i (fun atUnit=>no ⟨i,it,bi,atUnit⟩)
  rw [Finset.sum_eq_single t (fun i _ it=>quiet i it) (by simp)] at total
  exact vt total

#print axioms MinimumDelayedVisibleGrowth.pure_off_unit
#print axioms minimum_delayed_distinct_living_off_unit
#print axioms minimum_delayed_visible_unit_has_peer

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
