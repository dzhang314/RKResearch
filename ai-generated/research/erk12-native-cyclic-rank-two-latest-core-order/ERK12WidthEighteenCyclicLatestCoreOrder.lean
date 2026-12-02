module

public import ERK12WidthEighteenCyclicActiveClocks
public import ERK12WidthEighteenMinimumNoDeadSource

@[expose] public section

/-! # The last quiet cyclic core axis precedes the second effective receiver -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- At length two, two distinct earlier active nonzero head
observations would kill the advance of the latest quiet core
axis. This is strict physical chronology, not ordering of the
clock values. No visible-mask or seven-zero assumption is used. -/
theorem actual_minimum_cyclic_rank_two_latest_core_before_second
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w)
    {k : Fin 18} (k0 : k≠0) (kr : b k=0) (kq : firstSeed A b k=0)
    (latest : ∀ j : Fin 18,j≠0 → b j=0 → firstSeed A b j=0 → j≤k)
    (S : Finset (Fin 18)) (two : 2≤S.card)
    (pre : ∀ i∈S,i < k) (live : ∀ i∈S,firstSeed A b i≠0 ∧ w i≠0) : False := by
  classical
  let c := nodes A
  let v := mat A (coordinate (K:=K) k)
  have vc (i : Fin 18) (il : i≤k) : v i=0 := by
    change row (A i) (coordinate (K:=K) k)=0
    rw [row_coordinate,strict _ _ il]
  have e := actual_minimum_cyclic_internal_null_axis strict ho f6 nonaligned noEigen escape H k0 kr kq
  have four := (actual_minimum_cyclic_rank_two_quartic_four strict ho f6
    nonaligned noEigen escape H).2.2.2
  have e4 : coordinate (K:=K) k∈zeroSpace A 4 := by
    rw [four]
    exact (show U≤U⊔K∙w from le_sup_left) e
  have pure : v∈zeroSpace A 5 := mat_zeroSpace ho 4 (by decide) e4
  have expr := pure
  rw [H.five] at expr
  obtain ⟨u,hu,P,dP,eP⟩ := HeadFiber.exists_poly expr
  let T := S.image c
  have inj := actual_minimum_cyclic_rank_two_residual_clocks_injective strict ho f6
    nonaligned noEigen escape H
  have card : T.card=S.card := Finset.card_image_of_injOn
    (fun i hi j hj eq=>inj ((HeadFiber.mem_physicalSupport i).mpr (live i hi).1)
      ((HeadFiber.mem_physicalSupport j).mpr (live j hj).1) eq)
  have size : (2:WithBot ℕ)≤(T.card:WithBot ℕ) := by
    rw [card]
    exact_mod_cast two
  have zero : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T (dP.trans_le size)
    intro a ha
    obtain ⟨i,hi,atA⟩ := Finset.mem_image.mp ha
    have ui := actual_minimum_cyclic_core_silent strict ho f6 nonaligned noEigen escape
      H.stable H.inside hu i (Or.inr (live i hi).1)
    have vi := congrFun eP i
    change v i=u i+weightedEval c w P i at vi
    rw [vc i (le_of_lt (pre i hi)),ui,zero_add,weightedEval_apply,atA] at vi
    exact (mul_eq_zero.mp vi.symm).resolve_right (live i hi).2
  have vU : v∈U := by rw [eP,zero,map_zero,add_zero]; exact hu
  obtain ⟨literal,_⟩ := actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H
  rw [literal] at vU
  have absent : v=0 := by
    funext i
    change v i=0
    by_cases early : i≤k
    · exact vc i early
    · have aNZ : cyclicInternalNullWeights A b i≠0 := by
        intro z
        obtain ⟨i0,ir,iq⟩ := (cyclic_internal_null_weights_zero i).mp z
        exact early (latest i i0 ir iq)
      exact (mul_eq_zero.mp (mem_ghostSpace.mp vU i)).resolve_left aNZ
  exact actual_width_eighteen_dead_raw_column_false strict ho k kr absent

/-- The actual latest nonorigin simultaneously raw and residual-null
site exists at length two, and has at most one strictly earlier
physical first-residual-active sites with nonzero head value. -/
theorem actual_minimum_cyclic_rank_two_latest_core_count
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    ∃ k : Fin 18,k≠0 ∧ b k=0 ∧ firstSeed A b k=0 ∧
      (∀ j : Fin 18,j≠0 → b j=0 → firstSeed A b j=0 → j≤k) ∧
      ((Finset.univ : Finset (Fin 18)).filter
        (fun i=>i < k ∧ firstSeed A b i≠0 ∧ w i≠0)).card≤1 := by
  classical
  let B := physicalZeroSites (cyclicInternalNullWeights A b)
  have b3 : B.card=3 := by
    have e := (actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H).2
    have f := H.rank
    change finrank K U=B.card at e
    omega
  have ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let k := B.max' ne
  have km : k∈B := Finset.max'_mem _ _
  obtain ⟨k0,kr,kq⟩ := (cyclic_internal_null_weights_zero k).mp (mem_physicalZeroSites.mp km)
  have latest (i : Fin 18) (i0 : i≠0) (ir : b i=0) (iq : firstSeed A b i=0) : i≤k :=
    Finset.le_max' B i (mem_physicalZeroSites.mpr ((cyclic_internal_null_weights_zero i).mpr ⟨i0,ir,iq⟩))
  refine ⟨k,k0,kr,kq,latest,?_⟩
  let S := (Finset.univ : Finset (Fin 18)).filter
    (fun i=>i < k ∧ firstSeed A b i≠0 ∧ w i≠0)
  change S.card≤1
  by_contra! big
  apply actual_minimum_cyclic_rank_two_latest_core_before_second strict ho f6 nonaligned
    noEigen escape H k0 kr kq latest S (by omega)
  · exact fun i hi=>(Finset.mem_filter.mp hi).2.1
  · exact fun i hi=>(Finset.mem_filter.mp hi).2.2

#print axioms actual_minimum_cyclic_rank_two_latest_core_before_second
#print axioms actual_minimum_cyclic_rank_two_latest_core_count

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
