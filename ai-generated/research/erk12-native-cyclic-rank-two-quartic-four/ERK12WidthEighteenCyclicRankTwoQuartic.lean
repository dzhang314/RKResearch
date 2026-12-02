module

public import ERK12WidthEighteenCyclicRawCensus
public import ERK12WidthEighteenMinimumRankTwoQuarticGeometry
public import RKCert.ReviewedNative.ERKGradeEightOffCore

@[expose] public section

/-! # The rank-three pure quartic chart cannot occur in the cyclic case -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.OneEscape
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- For the true length-two head, two successive clock marks force
the actual cubic pures into the invariant core. No raw mask or
order-six sign condition is involved. -/
theorem actual_minimum_rank_two_cubic_core
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) :
    zeroSpace A 3≤U := by
  let D := diag (nodes A)
  let V := chain D U w 1
  have two : (D^2) w∉chain D U w 2 := actual_minimum_head_next_unpaid strict ho f6 H
  have one : (D^1) w∉V := by
    intro e
    have eq : chain D U w 2=V := by
      change V⊔K∙((D^1) w)=V
      exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr e)
    have stable : V.map D≤V := by
      calc
        V.map D≤V⊔V.map D := le_sup_right
        _ = chain D U w 2 := clock_chain_next H.stable (n:=1) (by decide)
        _ = V := eq
    have z : D ((D^1) w)∈V := stable (Submodule.mem_map_of_mem e)
    apply two
    rw [eq]
    simpa only [pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply,pow_one] using z
  have four : zeroSpace A 4≤V := by
    intro v hv
    have in5 := zeroSpace_mono A (by decide : 4≤5) hv
    have next := diag_zeroSpace A 4 hv
    rw [H.five] at in5 next
    exact clock_chain_drop_of_next_unpaid H.stable 1 two in5 next
  intro v hv
  exact clock_chain_drop_of_next_unpaid H.stable 0 one
    (four (zeroSpace_mono A (by decide : 3≤4) hv)) (four (diag_zeroSpace A 3 hv))

/-- A non-eigenrow first residual and escaping second adjoint
make the genuine length-two cyclic core a literal coordinate
algebra. Its quartic cannot equal that algebra at rank three.
Hence the rank-four quartic contains the true head and the cubic
rank is two. This holds in both raw-mask arms. -/
theorem actual_minimum_cyclic_rank_two_quartic_four
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    zeroSpace A 3≤U ∧ WidthPureRank A 3=2 ∧ WidthPureRank A 4=4 ∧
      zeroSpace A 4=U⊔K∙w := by
  have cub := actual_minimum_rank_two_cubic_core strict ho f6 H
  obtain ⟨dU,d3,rect⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 H cub
  obtain ⟨literal,_⟩ := actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H
  refine ⟨cub,d3,?_⟩
  rcases rect with ⟨f4,_⟩|four
  · exfalso
    have closed (x : Fin 18→K) (hx : x∈U) (y : Fin 18→K) (hy : y∈U) : x*y∈U := by
      rw [literal] at hx ⊢
      apply mem_ghostSpace.mpr
      intro i
      rw [Pi.mul_apply,←mul_assoc,mem_ghostSpace.mp hx i,zero_mul]
    exact no_rank_three_clock_core_at_order_ten strict ho (by decide) U H.stable f4 dU d3 closed
  · exact four

/-- Six or seven original zero weights in the visible cyclic arm
therefore force the rank-two head and the exact paid quartic, not
a speculative quartic-rank-three input. -/
theorem actual_minimum_cyclic_visible_six_zeros_quartic_four
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) (six : 6≤(physicalZeroSites b).card) :
    r=2 ∧ finrank K U=3 ∧ zeroSpace A 3≤U ∧ WidthPureRank A 3=2 ∧
      WidthPureRank A 4=4 ∧ zeroSpace A 4=U⊔K∙w := by
  have count := (actual_minimum_cyclic_visible_raw_count strict ho f6 nonaligned noEigen escape M).2.2.1
  have length := M.head.lengthLower
  have rank := M.head.rank
  have dU : finrank K U=3 := by omega
  have r2 : r=2 := by omega
  subst r
  exact ⟨rfl,dU,actual_minimum_cyclic_rank_two_quartic_four strict ho f6 nonaligned noEigen escape M.head⟩

#print axioms actual_minimum_rank_two_cubic_core
#print axioms actual_minimum_cyclic_rank_two_quartic_four
#print axioms actual_minimum_cyclic_visible_six_zeros_quartic_four

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
