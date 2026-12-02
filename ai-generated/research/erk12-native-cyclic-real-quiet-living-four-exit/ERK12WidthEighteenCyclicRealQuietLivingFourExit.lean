module

public import ERK12WidthEighteenCyclicRealQuietLivingCubic
public import RKWeightXCubicDivisorGate

@[expose] public section

/-! # The quiet living original origin cannot have four distinct dormant clocks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial WeightXCubic
open scoped Matrix Classical

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- At original width 18 and order 12, four distinct dormant clocks
with a quiet nonzero-weight origin are impossible in either common
actual cyclic mask. The first genuine dormant row above the origin
gives both incompatible scalar marks. -/
theorem CyclicActualHeadFrame.real_four_dormant_living_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→ℝ} {P H : ℝ[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (four : (originalCyclicDormantClocks A b).card=4)
    (living : b 0≠0) (quiet : firstSeed A b 0=0) : False := by
  have pd := M.real_four_dormant_living_trace_degree strict ho f6
    nonaligned noEigen escape T four living quiet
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
  exact weight_x_four_dormant_cubic_false D four origin pd
    (fun k hk=>T.dormant_hull_moments ho k (by rw [four]; omega)) member xc
    (by simpa only [pow_one] using fw 1 (by decide) (by decide))
    (fw 2 (by decide) (by decide))

/-- No real length-three common cyclic head has a quiet living
physical origin. This closes that original chart but not the r=4
case with five dormant clocks. -/
theorem CyclicActualHeadFrame.real_length_three_quiet_living_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 3 U w)
    (living : b 0≠0) (quiet : firstSeed A b 0=0) : False := by
  obtain ⟨v,P,H,T,four,_⟩ :=
    M.real_quiet_living_length_three_cubic_profile strict ho f6 nonaligned noEigen escape living quiet
  exact M.real_four_dormant_living_false strict ho f6 nonaligned noEigen escape T four living quiet

#print axioms CyclicActualHeadFrame.real_four_dormant_living_false
#print axioms CyclicActualHeadFrame.real_length_three_quiet_living_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
