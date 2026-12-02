module

public import ERK12WidthEighteenCyclicFlag
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section

/-! # Actual cyclic fibres are free and the invariant head core is silent -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The saturated cyclic annihilator has no single-clock row. -/
theorem actual_minimum_cyclic_no_local_annihilator
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b) ≠ x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    {z : Fin 18 → K} (hz : z ∈ annih (treeSpace A 6))
    (x : K) (off : ∀ i, reflectedClock A i ≠ x → z i=0) : z=0 := by
  classical
  let y := reflectedClock A
  let g := firstSeed A b
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  obtain ⟨bands,many⟩ := actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape
  rw [←T.measured.backFull,bands 4 (by decide)] at hz
  obtain ⟨P,d,rfl⟩ := mem_weightedBand.mp hz
  let S := (weightedSites y g).erase x
  have enough : 5 ≤ S.card := by
    have lose := Finset.pred_card_le_card_erase (s:=weightedSites y g) (a:=x)
    change 6≤(weightedSites y g).card at many
    change 5≤((weightedSites y g).erase x).card
    omega
  have pz : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      (d.trans_le (by exact_mod_cast enough))
    intro t ht
    have ht' := Finset.mem_erase.mp ht
    obtain ⟨i,ni,read⟩ := mem_weightedSites.mp ht'.2
    have z := off i (by rw [show reflectedClock A i=t from read]; exact ht'.1)
    rw [weightedEval_apply,show reflectedClock A i=t from read] at z
    exact (mul_eq_zero.mp z).resolve_right ni
  rw [pz,map_zero]

/-- The actual numerical E5 space can prescribe arbitrary entries on
any whole physical clock fibre in the cyclic chart. -/
theorem actual_minimum_cyclic_full_fibre
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b) ≠ x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    (x : K) (v : Fin 18 → K) :
    ∃ w ∈ treeSpace A 5, ∀ i, reflectedClock A i=x → w i=v i := by
  classical
  let N : Submodule K (Fin 18 → K) :=
    ⨅ i : {j : Fin 18 // reflectedClock A j=x}, LinearMap.ker (LinearMap.proj i.val)
  have nmem {z : Fin 18 → K} : z∈N ↔ ∀ i, reflectedClock A i=x → z i=0 := by
    simp [N,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  have vanish : annih (treeSpace A 6 ⊔ N) = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    apply (Submodule.mem_bot K).mpr
    apply actual_minimum_cyclic_no_local_annihilator strict ho f6 nonaligned noEigen escape
      (annih_antitone le_sup_left hz) x
    intro i hi
    have miss : coordinate (K:=K) i∈N := nmem.mpr (fun j hj => by
      have ne : j ≠ i := fun eq => hi (eq ▸ hj)
      simp [coordinate,ne])
    simpa only [row_coordinate] using (mem_annih.mp hz _ ((show N≤treeSpace A 6⊔N from le_sup_right) miss))
  have ann0 : annih (⊥ : Submodule K (Fin 18 → K)) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    apply mem_annih.mpr
    intro w hw
    rw [(Submodule.mem_bot K).mp hw,map_zero]
  have full : treeSpace A 6⊔N = ⊤ := by
    rw [←annih_annih (treeSpace A 6⊔N),vanish,ann0]
  have vm : v∈treeSpace A 6⊔N := by rw [full]; exact trivial
  obtain ⟨u,hu,z,hz,eq⟩ := Submodule.mem_sup.mp vm
  obtain ⟨w,hw,read⟩ := actual_minimum_tree_six_fibre_lift strict ho f6 (1-x) hu
  refine ⟨w,hw,fun i hx => ?_⟩
  have cx : nodes A i=1-x := by
    have e := congrArg (fun t : K => 1-t) hx
    simpa only [reflectedClock,Pi.sub_apply,Pi.one_apply,sub_sub_cancel] using e
  rw [read i cx]
  simpa only [Pi.add_apply,nmem.mp hz i hx,add_zero] using congrFun eq i

/-- Any original clock-invariant part of the pure quintic space is
silent at every nonzero original weight or first residual coordinate. -/
theorem actual_minimum_cyclic_core_silent
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b) ≠ x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    {U : Submodule K (Fin 18 → K)}
    (stable : U.map (diag (nodes A))≤U) (inside : U≤zeroSpace A 5)
    {u : Fin 18 → K} (hu : u∈U) (i : Fin 18)
    (active : b i≠0 ∨ firstSeed A b i≠0) : u i=0 := by
  classical
  let g := firstSeed A b
  by_cases nz : g i≠0
  · let m := blockMask (nodes A) (nodes A i) u
    have core := clock_mask_invariant (fun v hv=> stable (Submodule.mem_map_of_mem hv))
    have m5 : m∈treeSpace A 5 := zeroSpace_le_treeSpace A 5 (inside (core _ _ hu))
    obtain ⟨v,hv,e⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
      (reflectedClock A i) (coordinate (K:=K) i)
    have paid : g ∈ annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
    have z := mem_annih.mp paid _ (treeSpace_mul m5 hv)
    have pair : row g (m*v) = g i*u i := by
      simp only [row_apply,dotProduct,Pi.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [m,blockMask,e i rfl,coordinate]
      · intro j _ ji
        by_cases clk : nodes A j = nodes A i
        · have yh : reflectedClock A j=reflectedClock A i := by simp [reflectedClock,clk]
          simp [e j yh,coordinate,ji]
        · simp [m,blockMask,clk]
      · simp
    rw [pair] at z
    exact (mul_eq_zero.mp z).resolve_left nz
  · have quiet : g i=0 := not_ne_iff.mp nz
    have live := active.resolve_right nz
    have bu : b*u∈annih (treeSpace A 6) := by
      apply mem_annih.mpr
      intro v hv
      have z := probe_zeroSpace (k:=0) ho (by decide : 0+(5+6)+1≤12)
        (zeroSpace_mul_treeSpace ho (by decide : 6+1≤12) (inside hu) hv)
      change probe A b 0 (u*v)=0 at z
      simpa only [probe,row_apply,dotProduct,Pi.mul_apply,pow_zero,mul_one,mul_assoc] using z
    have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
    have band := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
    rw [←T.measured.backFull,band 4 (by decide)] at bu
    obtain ⟨P,_,e⟩ := mem_weightedBand.mp bu
    have z : b i*u i=0 := by
      simpa only [weightedEval_apply,show firstSeed A b i=0 from quiet,mul_zero,Pi.mul_apply] using
        (congrFun e i).symm
    exact (mul_eq_zero.mp z).resolve_left live

#print axioms actual_minimum_cyclic_no_local_annihilator
#print axioms actual_minimum_cyclic_full_fibre
#print axioms actual_minimum_cyclic_core_silent

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
