module

public import ERK12WidthEighteenCyclicRankTwoDormantMoments
public import RKPaidPhysicalPrimitiveSite

@[expose] public section

/-! # Original first and second nonorigin dormant sites of a quiet living origin -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Under a quiet living original origin, the first and last
actual nonorigin dormant sites give separately paid ordinary
forward and backward primitives of the quartic trace. -/
theorem CyclicActualHeadFrame.rank_two_quiet_living_dormant_ports
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) (living : b 0≠0) (quiet : firstSeed A b 0=0)
    {R H : K[X]} (T : CyclicPaidQuarticHead A b w R H) :
    ∃ i j : Fin 18,i≠0 ∧ j≠0 ∧ i<j ∧
      nodes A i≠0 ∧ nodes A j≠0 ∧ nodes A i≠nodes A j ∧
      originalCyclicDormantClocks A b={0,nodes A i,nodes A j} ∧
        (primitive (X*R)).eval (nodes A i)=0 ∧
        (paidBackwardPolynomial R).eval (nodes A j)=0 := by
  classical
  let D := originalCyclicDormantSites A b
  let S := originalCyclicDormantClocks A b
  let B := D.erase 0
  let a := cyclicInternalNullWeights A b
  have S3 : S.card=3 := M.rank_two_dormant_clocks_three strict ho f6
    nonaligned noEigen escape (Or.inl living)
  have D3 : D.card=3 :=
    (M.dormant_clocks_card_eq_sites strict ho f6 nonaligned noEigen escape).symm.trans S3
  have d0 : (0:Fin 18)∈D := (mem_originalCyclicDormantSites 0).mpr ⟨living,quiet⟩
  have B2 : B.card=2 := by change (D.erase 0).card=2; rw [Finset.card_erase_of_mem d0,D3]
  have existsSite : B.Nonempty := Finset.card_pos.mp (by omega)
  let i := B.min' existsSite
  let j := B.max' existsSite
  obtain ⟨i0,id⟩ := Finset.mem_erase.mp (Finset.min'_mem B existsSite)
  obtain ⟨j0,jd⟩ := Finset.mem_erase.mp (Finset.max'_mem B existsSite)
  obtain ⟨ib,ig⟩ := (mem_originalCyclicDormantSites i).mp id
  obtain ⟨jb,jg⟩ := (mem_originalCyclicDormantSites j).mp jd
  have bound (k : Fin 18) (hd : k∈D) (k0 : k≠0) : i≤k ∧ k≤j :=
    ⟨Finset.min'_le B k (Finset.mem_erase.mpr ⟨k0,hd⟩),
      Finset.le_max' B k (Finset.mem_erase.mpr ⟨k0,hd⟩)⟩
  have lines : i<j := by
    by_contra! wrong
    have only : B⊆({i}:Finset (Fin 18)) := by
      intro k hk
      obtain ⟨k0,kd⟩ := Finset.mem_erase.mp hk
      have both := bound k kd k0
      exact Finset.mem_singleton.mpr (le_antisymm (both.2.trans wrong) both.1)
    have h := Finset.card_le_card only
    rw [B2,Finset.card_singleton] at h
    omega
  have ci := M.dormant_nonorigin_clock_ne_zero strict ho f6 nonaligned noEigen escape i0 ib ig
  have cj := M.dormant_nonorigin_clock_ne_zero strict ho f6 nonaligned noEigen escape j0 jb jg
  have io : a i≠0 := fun e=>ib ((cyclic_internal_null_weights_zero i).mp e).2.1
  have jo : a j≠0 := fun e=>jb ((cyclic_internal_null_weights_zero j).mp e).2.1
  have apart : nodes A i≠nodes A j := fun e=> (ne_of_lt lines)
    (M.off_core_head_zero_clock_injective strict ho f6 nonaligned noEigen escape
      io jo (M.dormant_head_zero ib ig) (M.dormant_head_zero jb jg) e)
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  have S0 : 0∈S := Finset.mem_image.mpr ⟨0,d0,c0⟩
  have Si : nodes A i∈S := Finset.mem_image.mpr ⟨i,id,rfl⟩
  have Sj : nodes A j∈S := Finset.mem_image.mpr ⟨j,jd,rfl⟩
  have exactS : S={0,nodes A i,nodes A j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · exact S0
      · exact Si
      · exact Sj
    · have oout : (0:K)∉({nodes A i,nodes A j}:Finset K) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨ci.symm,cj.symm⟩
      have iout : nodes A i∉({nodes A j}:Finset K) := by
        simpa only [Finset.mem_singleton] using apart
      rw [S3,Finset.card_insert_of_notMem oout,Finset.card_insert_of_notMem iout,
        Finset.card_singleton]
  let u : Fin 18→K := fun i=>if a i=0 then evalNodes A R i-w i else 0
  let s := evalNodes A R-w-u
  have uU : u∈U := by
    rw [M.physicalCore]
    apply mem_ghostSpace.mpr
    intro k
    change a k*u k=0
    by_cases z : a k=0 <;> simp [u,z]
  obtain ⟨_,_,_,eq4⟩ := actual_minimum_cyclic_rank_two_quartic_four strict ho f6
    nonaligned noEigen escape M.head
  have u4 : u∈zeroSpace A 4 := by rw [eq4]; exact (show U≤U⊔K∙w from le_sup_left) uU
  have se : s-evalNodes A R=-w-u := by dsimp only [s]; abel
  have s4 : s-evalNodes A R∈zeroSpace A 4 := by
    rw [se]
    exact (zeroSpace A 4).sub_mem ((zeroSpace A 4).neg_mem T.quartic) u4
  have support (k : Fin 18) (kD : k∉D) : s k=0 := by
    by_cases ak : a k=0
    · simp [s,u,ak]
    · by_cases active : firstSeed A b k=0
      · have k0 : k≠0 := fun e=>kD (e.symm ▸ d0)
        have kb : b k=0 := by
          by_contra nonzero
          exact kD ((mem_originalCyclicDormantSites k).mpr ⟨nonzero,active⟩)
        exact False.elim (ak ((cyclic_internal_null_weights_zero k).mpr ⟨k0,kb,active⟩))
      · simp [s,u,ak,T.trace k active]
  let C := diag (nodes A)
  have cp : evalNodes A (X*R)=C (evalNodes A R) := by
    funext k
    simp only [evalNodes_apply,eval_mul,eval_X,C,diag_apply]
  have s5 : C s-evalNodes A (X*R)∈zeroSpace A 5 := by
    rw [cp,←map_sub]
    exact diag_zeroSpace A 4 s4
  have prior (k : Fin 18) (ki : k < i) : C s k=0 := by
    rw [show C s k=nodes A k*s k from rfl]
    by_cases k0 : k=0
    · rw [k0,c0,zero_mul]
    · rw [support k (fun kd=> (not_le_of_gt ki) (bound k kd k0).1),mul_zero]
  have later (k : Fin 18) (jk : j < k) : s k=0 := by
    have k0 : k≠0 := fun e=>(not_lt_of_ge (Fin.zero_le j)) (e ▸ jk)
    exact support k (fun kd=>(not_le_of_gt jk) (bound k kd k0).2)
  have degree : (X*R).natDegree≤5 := natDegree_mul_le_of_le (by simp) T.degree
  have j6 := actual_minimum_cyclic_seed_null_axis strict ho f6 nonaligned noEigen escape jg
  refine ⟨i,j,i0,j0,lines,ci,cj,apart,exactS,?_,?_⟩
  · exact paid_causal_primitive_zero strict degree s5 prior (fun _ h=>M.dormant_pure_sixth ib ig h)
  · exact paid_backward_primitive_zero_of_edited_support strict ho (m:=4) (n:=6) (by decide)
      T.degree s4 j6 jb (d:=(0:Fin 18→K)) (by simp) (fun k hk=>by simpa only [sub_zero] using later k hk)

#print axioms CyclicActualHeadFrame.rank_two_quiet_living_dormant_ports

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
