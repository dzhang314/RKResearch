module

public import ERK12WidthEighteenCyclicDormantCubicHull
public import ERK12WidthEighteenCyclicCommonCubicPorts
public import RKLegendreSixCubicPrimitiveGate

@[expose] public section

/-! # A three-site dormant hull is impossible in the real cubic cyclic chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial
open scoped Matrix Classical

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual cubic model cannot have exactly three dormant
living clocks. The physical first nonorigin dormant site gives
the forbidden marked primitive of its complementary Legendre hull. -/
theorem CyclicActualHeadFrame.real_three_dormant_cubic_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→ℝ} {P H : ℝ[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (three : (originalCyclicDormantClocks A b).card=3) : False := by
  obtain ⟨i,ig,iv⟩ := M.pure_noncore_has_active_value strict
    (zeroSpace_mono A (by decide) T.quartic) T.outside
  have nz : P≠0 := by intro z; exact iv (by rw [T.active i ig,z,eval_zero])
  obtain ⟨x,_,_,_,xd,_,_,_,_,fw,_⟩ :=
    M.first_last_dormant_cubic_ports strict ho f6 nonaligned noEigen escape T
  have member : nodes A x∈originalCyclicDormantClocks A b := Finset.mem_image.mpr
    ⟨x,(mem_originalCyclicDormantSites x).mpr xd,rfl⟩
  have gate := real_three_dormant_cubic_primitive_ne_zero
    (originalCyclicDormantClocks A b) three nz T.cubic
    (fun k=>T.dormant_hull_moments ho k.val (by rw [three]; have := k.isLt; omega)) member
  exact gate (by simpa only [pow_one] using fw 1 (by decide) (by decide))

/-- At real head length three the original quiet raw origin is
impossible in either common actual raw mask. -/
theorem CyclicActualHeadFrame.real_length_three_quiet_raw_origin_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 3 U w) (raw : b 0=0) (quiet : firstSeed A b 0=0) : False := by
  obtain ⟨v,P,H,T⟩ := M.exists_paid_cubic_profile strict ho f6 nonaligned noEigen escape
    (by decide) (by decide)
  obtain ⟨lower,_,upper⟩ := M.dormant_cubic_site_bounds strict ho f6 nonaligned noEigen escape
    (by decide) T
  exact M.real_three_dormant_cubic_false strict ho f6 nonaligned noEigen escape T
    (Nat.le_antisymm (upper raw quiet) lower)

#print axioms CyclicActualHeadFrame.real_three_dormant_cubic_false
#print axioms CyclicActualHeadFrame.real_length_three_quiet_raw_origin_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
