module
public import ERK12WidthEighteenMinimumNonuniformLobattoPivot
public import ERK12WidthEighteenMinimumThreeUnitQuarticFour

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual nonuniform living-core phase of the real
minimum three-unit chart is impossible. No polynomial or
cleared-coordinate hypothesis remains in this physical wrapper. -/
theorem actual_real_minimum_three_unit_nonuniform_core_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t p q : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    (pq : p < q) (qt : q < t) (peers : minimumLivingUnit A b={p,q,t})
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A r U w)
    {u : Fin 18→ℝ} (uU : u∈U) (ut : u t≠0) (up : u p≠0) (uq : u q≠0)
    (difference : u p≠u q) :
    False := by
  have three : (minimumLivingUnit A b).card=3 := by
    rw [peers]
    simp [ne_of_lt pq,ne_of_lt qt,ne_of_lt (pq.trans qt)]
  obtain ⟨_,_,_,eq,w4,wOut,quiet,T,four,marks⟩ :=
    actual_real_minimum_three_unit_quartic_four strict ho f6 last D F three Head
  have inside : U≤zeroSpace A 4 := by rw [eq]; exact le_sup_left
  have u4 := inside uU
  have u5 := Head.inside uU
  have hQuiet (i : Fin 18) (hi : i∈minimumLivingUnit A b) : quadraticSeed A b i=0 := by
    have iu : u i≠0 := by
      rw [peers] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with h|h|h
      · rwa [h]
      · rwa [h]
      · rwa [h]
    exact (mul_eq_zero.mp (quiet u uU i)).resolve_right iu
  obtain ⟨l,rel⟩ := actual_minimum_visible_pure_living_proportional last F u5 ut
    (zeroSpace_mono A (by decide : 4≤6) w4)
  let v := w-l•u
  have v4 : v∈zeroSpace A 4 := (zeroSpace A 4).sub_mem w4 ((zeroSpace A 4).smul_mem l u4)
  have vNew : v∉U := by
    intro vU
    apply wOut
    have h := U.add_mem vU (U.smul_mem l uU)
    change w-l•u+l•u∈U at h
    rwa [sub_add_cancel] at h
  have raw : v∈ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    change b i*(w i-l*u i)=0
    by_cases bi : b i=0
    · rw [bi,zero_mul]
    · rw [rel i bi,sub_self,mul_zero]
  obtain ⟨S,fourS,labels,P,nz,degree,shape,matching⟩ :=
    actual_minimum_quiet_unit_quartic_profile strict ho f6 last D F three Head v4 raw vNew hQuiet T four marks
  have b0 := (actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three).1
  have pI : p∈minimumLivingUnit A b := by rw [peers]; simp
  obtain ⟨bp,cp⟩ := (minimum_mem_living_unit p).mp pI
  obtain ⟨x,paid,cleared,atP,reads⟩ := actual_minimum_nonuniform_three_unit_paid_input
    strict ho F Head inside b0 v4 raw uU up bp cp (quiet u uU) P matching
  exact actual_minimum_nonuniform_lobatto_paid_pivot_false strict ho f6 last D F pq qt peers
    u5 ut difference P nz degree S fourS shape labels paid cleared atP reads

#print axioms actual_real_minimum_three_unit_nonuniform_core_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
