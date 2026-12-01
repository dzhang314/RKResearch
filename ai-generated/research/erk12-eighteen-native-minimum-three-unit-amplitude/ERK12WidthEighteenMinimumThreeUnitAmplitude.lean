module
public import ERK12ThreeUnitAmplitudeFork
public import ERK12WidthEighteenMinimumThreeUnitLobattoGrid

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem actual_minimum_three_unit_physical_peers {t : Fin 18}
    (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (three : (minimumLivingUnit A b).card=3) :
    ∃ p q : Fin 18,p < q ∧ q < t ∧ minimumLivingUnit A b={p,q,t} := by
  let S := minimumLivingUnit A b
  have tm : t∈S := (minimum_mem_living_unit t).mpr ⟨last.live,D.terminalUnit⟩
  have two : (S.erase t).card=2 := by
    rw [Finset.card_erase_of_mem tm,show S.card=3 from three]
  obtain ⟨u,v,uv,pair⟩ := Finset.card_eq_two.mp two
  have gt (i : Fin 18) (old : i∈S.erase t) : i < t := by
    obtain ⟨notT,clean⟩ := Finset.mem_erase.mp old
    exact lt_of_le_of_ne (le_of_not_gt (fun above=>((minimum_mem_living_unit i).mp clean).1
      (last.after i above))) notT
  have uT : u<t := gt u (by rw [pair]; simp)
  have vT : v<t := gt v (by rw [pair]; simp)
  have all : S=insert t (S.erase t) := (Finset.insert_erase tm).symm
  rw [pair] at all
  rcases lt_or_gt_of_ne uv with before|after
  · exact ⟨u,v,before,vT,all.trans (by ext i; simp [or_assoc,or_comm,or_left_comm])⟩
  · exact ⟨v,u,after,uT,all.trans (by ext i; simp [or_assoc,or_comm,or_left_comm])⟩

/-- Any original grade-five pure with nonzero terminal component
matches every actual grade-six pure on the living rows, up to
one scalar. This does not identify any raw components. -/
theorem actual_minimum_visible_pure_living_proportional {t : Fin 18} (last : LastActive b t)
    (F : MinimumDelayedVisibleGrowth A b t) {u : Fin 18→K}
    (u5 : u∈zeroSpace A 5) (ut : u t≠0) {v : Fin 18→K} (v6 : v∈zeroSpace A 6) :
    ∃ l : K,∀ i : Fin 18,b i≠0 → v i=l*u i := by
  let L := (zeroSpace A 5).map (diag b)
  let g := diag b u
  have gL : g∈L := Submodule.mem_map_of_mem u5
  have gn : g≠0 := by
    intro z
    have zero := congrFun z t
    change b t*u t=0 at zero
    exact (mul_ne_zero last.live ut) zero
  have line : K∙g=L := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr gL)
    (by rw [finrank_span_singleton gn,F.weightedRank])
  have vg : diag b v∈L := by
    change diag b v∈(zeroSpace A 5).map (diag b)
    rw [←F.weightedEquality]
    exact Submodule.mem_map_of_mem v6
  rw [←line] at vg
  obtain ⟨l,e⟩ := Submodule.mem_span_singleton.mp vg
  refine ⟨l,fun i bi=>?_⟩
  have read := congrFun e i
  change l*(b i*u i)=b i*v i at read
  apply mul_left_cancel₀ bi
  rw [←read,mul_left_comm]


/-- Actual first and square pure moments, on the literal
three living unit peers. The nonzero total weight is paid by
the original Lobatto grid moment, not assumed as a sign filter. -/
theorem actual_minimum_three_unit_amplitude_fork
    (strict : ∀ i j,i≤j→ A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    {p q : Fin 18} (pq : p < q) (qt : q < t) (peers : minimumLivingUnit A b={p,q,t})
    {u : Fin 18→K} (u5 : u∈zeroSpace A 5) (ut : u t≠0) :
    (u p=u t ∧ u q=0 ∧ b p+b t=0) ∨ (u q=u t ∧ u p=0 ∧ b q+b t=0) ∨
      (u p≠0 ∧ u q≠0 ∧ u p≠u q ∧ u p≠u t ∧ u q≠u t) := by
  have pn : p≠q := ne_of_lt pq
  have qn : q≠t := ne_of_lt qt
  have pt : p≠t := ne_of_lt (pq.trans qt)
  have pI : p∈minimumLivingUnit A b := by rw [peers]; simp
  have qI : q∈minimumLivingUnit A b := by rw [peers]; simp
  have bp := ((minimum_mem_living_unit p).mp pI).1
  have bq := ((minimum_mem_living_unit q).mp qI).1
  have three : (minimumLivingUnit A b).card=3 := by rw [peers]; simp [pn,pt,qn]
  have pool := (actual_minimum_three_unit_lobatto_grid strict ho f6 last D F three).2
  rw [peers,Finset.sum_insert (by simp [pn,pt]),Finset.sum_insert (by simp [qn]),
    Finset.sum_singleton] at pool
  have poolNz : b p+b q+b t≠0 := by
    intro zero
    have rr : b p+(b q+b t)=0 := by simpa [add_assoc] using zero
    rw [rr] at pool
    exact (div_ne_zero (by norm_num) (by norm_num) : (1/42:K)≠0) pool.symm
  have six := zeroSpace_mono A (by decide : 5≤6) u5
  have sum (n : ℕ) (pos : n≠0) :
      (∑ i,b i*(u i)^n)=b p*(u p)^n+b q*(u q)^n+b t*(u t)^n := by
    have e : (∑ i ∈ ({p,q,t}:Finset (Fin 18)),b i*(u i)^n)=∑ i,b i*(u i)^n := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ outside
      by_cases raw : b i=0
      · rw [raw,zero_mul]
      · have off : nodes A i≠1 := fun val=>outside (peers ▸ ((minimum_mem_living_unit i).mpr ⟨raw,val⟩))
        rw [F.pure_off_unit six raw off,zero_pow pos,mul_zero]
    rw [Finset.sum_insert (by simp [pn,pt]),Finset.sum_insert (by simp [qn]),
      Finset.sum_singleton,←add_assoc] at e
    exact e.symm
  have one : probe A b 0 u=0 := probe_zeroSpace (k:=0) ho (by decide) six
  have two : probe A b 0 (u*u)=0 := probe_zeroSpace (k:=0) ho (by decide) (zeroSpace_mul u5 u5)
  have a : (∑ i,b i*(u i)^1)=0 := by
    simpa only [probe,row_apply,dotProduct,pow_zero,mul_one,pow_one] using one
  have d : (∑ i,b i*(u i)^2)=0 := by
    simpa only [probe,row_apply,dotProduct,pow_zero,mul_one,Pi.mul_apply,pow_two] using two
  rw [sum 1 (by decide)] at a
  rw [sum 2 (by decide)] at d
  simp only [pow_one] at a
  exact three_unit_amplitude_fork _ _ _ _ _ _ bp bq last.live ut poolNz a d

#print axioms actual_minimum_three_unit_physical_peers
#print axioms actual_minimum_visible_pure_living_proportional
#print axioms actual_minimum_three_unit_amplitude_fork

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
