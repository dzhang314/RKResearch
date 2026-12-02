module

public import ERK12WidthEighteenCyclicQuietRawThreeDormant
public import RKWeightXFourDormantQuadraticGate

@[expose] public section

/-! # A real quiet living origin has a true cubic if the dormant hull has four clocks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial
open scoped Classical Matrix

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- In either actual raw mask, with a quiet living origin and
four distinct dormant living clocks, the scalar trace cannot
be quadratic. The original five moments suffice even when the
weighted profile has degree two; the first nonorigin dormant
stage provides the single forbidden weight-X Jacobi primitive. -/
theorem CyclicActualHeadFrame.real_four_dormant_living_trace_degree
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→ℝ} {P H : ℝ[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (four : (originalCyclicDormantClocks A b).card=4)
    (living : b 0≠0) (quiet : firstSeed A b 0=0) : P.natDegree=3 := by
  by_contra not3
  have pd : P.natDegree≤2 := by have := T.cubic; omega
  obtain ⟨i,ig,iv⟩ := M.pure_noncore_has_active_value strict
    (zeroSpace_mono A (by decide) T.quartic) T.outside
  have pn : P≠0 := by intro z; exact iv (by rw [T.active i ig,z,eval_zero])
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  let D := originalCyclicDormantClocks A b
  have origin : (0:ℝ)∈D := Finset.mem_image.mpr
    ⟨0,(mem_originalCyclicDormantSites 0).mpr ⟨living,quiet⟩,c0⟩
  obtain ⟨x,_,_,_,xd,_,_,xc,_,fw,_⟩ :=
    M.first_last_dormant_cubic_ports strict ho f6 nonaligned noEigen escape T
  have member : nodes A x∈D := Finset.mem_image.mpr
    ⟨x,(mem_originalCyclicDormantSites x).mpr xd,rfl⟩
  have gate := real_weight_x_four_dormant_quadratic_first_primitive_ne_zero
    D four origin pn pd
    (fun k=>T.dormant_hull_moments ho k.val (by rw [four]; have := k.isLt; omega))
    member xc
  exact gate (by simpa only [pow_one] using fw 1 (by decide) (by decide))

/-- In the real quiet-living length-three case, the actual dormant
clock hull has exactly four sites and the true trace has degree three.
This is a restriction, not a complete exclusion of the cubic. -/
theorem CyclicActualHeadFrame.real_quiet_living_length_three_cubic_profile
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 3 U w)
    (living : b 0≠0) (quiet : firstSeed A b 0=0) :
    ∃ (v : Fin 18→ℝ) (P H : ℝ[X]),CyclicPaidCubicProfile A b 3 U w v P H ∧
      (originalCyclicDormantClocks A b).card=4 ∧ P.natDegree=3 := by
  obtain ⟨v,P,H,T⟩ := M.exists_paid_cubic_profile strict ho f6 nonaligned noEigen escape
    (by decide) (by decide)
  obtain ⟨lo,hi,_⟩ := M.dormant_cubic_site_bounds strict ho f6 nonaligned noEigen escape
    (by decide) T
  have notThree : (originalCyclicDormantClocks A b).card≠3 :=
    M.real_three_dormant_cubic_false strict ho f6 nonaligned noEigen escape T
  have four : (originalCyclicDormantClocks A b).card=4 := by omega
  exact ⟨v,P,H,T,four,M.real_four_dormant_living_trace_degree strict ho f6
    nonaligned noEigen escape T four living quiet⟩

#print axioms CyclicActualHeadFrame.real_four_dormant_living_trace_degree
#print axioms CyclicActualHeadFrame.real_quiet_living_length_three_cubic_profile

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
