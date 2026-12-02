module

public import ERK12WidthEighteenCyclicRankTwoQuartic
public import RKSmallClockHeadSupport

@[expose] public section

/-! # Distinct physical residual clocks in the surviving length-two chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.OneEscape
open RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual first residual sees each fourth-grade input through a
single polynomial of degree at most four on its distinct active sites.
This does not assert agreement on first-residual-null coordinates. -/
theorem actual_minimum_cyclic_fourth_active_scalar_trace
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {v : Fin 18→K} (in4 : v∈treeSpace A 4) :
    ∃ P : K[X], P.natDegree≤4 ∧
      ∀ i, firstSeed A b i≠0 → v i=P.eval (reflectedClock A i) := by
  let g := firstSeed A b
  have act : g*v∈annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro u hu
    have q := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _ (treeSpace_mul in4 hu)
    change row g (v*u)=0 at q
    simpa only [row_apply,dotProduct,Pi.mul_apply,mul_assoc] using q
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have F := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
  rw [←T.measured.backFull,F 4 (by decide)] at act
  obtain ⟨P,deg,read⟩ := mem_weightedBand.mp act
  have d : P.natDegree≤4 := by
    by_cases p0 : P=0
    · simp [p0]
    · have z := (natDegree_lt_iff_degree_lt p0).mpr deg
      omega
  refine ⟨P,d,fun i nz=>?_⟩
  have e := congrFun read i
  simp only [weightedEval_apply,Pi.mul_apply] at e
  apply mul_right_cancel₀ nz
  linear_combination -e

/-- In the length-two cyclic case all physical first-residual-live
coordinates have distinct clocks. The rank-four quartic pays the
genuine head, and the full fifth-grade fibre separates each active row. -/
theorem actual_minimum_cyclic_rank_two_residual_clocks_injective
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    Set.InjOn (nodes A) (HeadFiber.physicalSupport (firstSeed A b)) := by
  classical
  obtain ⟨_,_,_,F4⟩ := actual_minimum_cyclic_rank_two_quartic_four strict ho f6 nonaligned noEigen escape H
  have w4 : w∈zeroSpace A 4 := by
    rw [F4]
    exact (show K∙w≤U⊔K∙w from le_sup_right) (Submodule.mem_span_singleton_self _)
  obtain ⟨P,_,wFit⟩ := actual_minimum_cyclic_fourth_active_scalar_trace strict ho f6
    nonaligned noEigen escape (zeroSpace_le_treeSpace A 4 w4)
  intro i hi j hj same
  by_contra ne
  have zi : firstSeed A b i≠0 := (HeadFiber.mem_physicalSupport i).mp hi
  have zj : firstSeed A b j≠0 := (HeadFiber.mem_physicalSupport j).mp hj
  have yEq : reflectedClock A i=reflectedClock A j := by simp [reflectedClock,same]
  have wEq : w i=w j := by rw [wFit i zi,wFit j zj,yEq]
  have sameOnFive (v : Fin 18→K) (hv : v∈treeSpace A 5) : v i=v j := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
    obtain ⟨_,⟨p,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hv
    rw [H.five] at hf
    obtain ⟨u,hu,Q,_,e⟩ := HeadFiber.exists_poly hf
    have ui := actual_minimum_cyclic_core_silent strict ho f6 nonaligned noEigen escape
      H.stable H.inside hu i (Or.inr zi)
    have uj := actual_minimum_cyclic_core_silent strict ho f6 nonaligned noEigen escape
      H.stable H.inside hu j (Or.inr zj)
    simp only [Pi.add_apply,e,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      normTree_clockTree,weightedEval_apply,ui,uj,zero_add,same,wEq]
  obtain ⟨u,hu,read⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
    (reflectedClock A i) (coordinate (K:=K) i)
  have eq := (read i rfl).symm.trans ((sameOnFive u hu).trans (read j yEq.symm))
  have ji : j≠i := fun e=>ne e.symm
  exact (one_ne_zero : (1:K)≠0) (by simpa [coordinate,ji] using eq)

#print axioms actual_minimum_cyclic_fourth_active_scalar_trace
#print axioms actual_minimum_cyclic_rank_two_residual_clocks_injective

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
