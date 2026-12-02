module

public import ERK12WidthEighteenCyclicQuietRawThreeDormant
public import RKLegendreSixFourDormantCubicGate

@[expose] public section

/-! # Quiet raw physical origins at every higher cyclic head length -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The true numerical sixth coordinate at a quiet and raw physical
origin gives every original dormant living clock a shifted-Legendre
root. This is a field-level, physical-stage statement. -/
theorem CyclicActualHeadFrame.dormant_clock_legendre_of_quiet_raw_origin
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) (raw : b 0=0) (quiet : firstSeed A b 0=0)
    (x : K) (hx : x∈originalCyclicDormantClocks A b) :
    (minimumLegendreSix K).eval x=0 := by
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hx
  obtain ⟨ib,ig⟩ := (mem_originalCyclicDormantSites i).mp hi
  have i0 : i≠0 := by intro h; exact ib (h.symm ▸ raw)
  have e6 := actual_minimum_cyclic_seed_null_axis strict ho f6 nonaligned noEigen escape quiet
  have model := actual_raw_origin_legendre_six_model strict ho
    (axis_in_ghostSpace raw) e6 (by simp [coordinate])
  have coord0 : coordinate (K:=K) (0:Fin 18) i=0 := by
    simp [coordinate,i0,Ne.symm i0]
  have measured := M.dormant_pure_sixth ib ig model
  simp only [Pi.sub_apply,evalNodes_apply,coord0,zero_sub,neg_eq_zero] at measured
  rw [←e]
  exact measured

variable {Aᵣ : Matrix (Fin 18) (Fin 18) ℝ} {bᵣ : Fin 18→ℝ}

/-- Lengths three, four and five cannot have both original origin
weights zero in either actual raw mask. The only new scalar step
over the three-dormant case is the real affine pair determinant. -/
theorem CyclicActualHeadFrame.real_quiet_raw_origin_length_ge_three_false
    (strict : ∀ i j,i≤j → Aᵣ i j=0) (ho : HasOrder 12 Aᵣ bᵣ)
    (f6 : WidthPureRank Aᵣ 6=6) (nonaligned : firstSeed Aᵣ bᵣ≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock Aᵣ) (firstSeed Aᵣ bᵣ)≠a • firstSeed Aᵣ bᵣ)
    (escape : ¬(back Aᵣ bᵣ 1).map (diag (reflectedClock Aᵣ))≤back Aᵣ bᵣ 1)
    {r : ℕ} (r3 : 3≤r) {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame Aᵣ bᵣ r U w) (raw : bᵣ 0=0) (quiet : firstSeed Aᵣ bᵣ 0=0) : False := by
  have rank := M.head.rank
  obtain rfl|rfl|rfl : r=3 ∨ r=4 ∨ r=5 := by omega
  · exact M.real_length_three_quiet_raw_origin_false strict ho f6 nonaligned noEigen escape raw quiet
  · obtain ⟨v,P,H,T⟩ := M.exists_paid_cubic_profile strict ho f6 nonaligned noEigen escape
      (by decide) (by decide)
    obtain ⟨lo,_,hi⟩ := M.dormant_cubic_site_bounds strict ho f6 nonaligned noEigen escape
      (by decide) T
    let D := originalCyclicDormantClocks Aᵣ bᵣ
    have card : D.card=3 ∨ D.card=4 := by
      change 3≤D.card at lo
      have upper : D.card≤4 := hi raw quiet
      omega
    rcases card with three|four
    · exact M.real_three_dormant_cubic_false strict ho f6 nonaligned noEigen escape T three
    · obtain ⟨i,ig,iv⟩ := M.pure_noncore_has_active_value strict
        (zeroSpace_mono Aᵣ (by decide) T.quartic) T.outside
      have pn : P≠0 := by intro z; exact iv (by rw [T.active i ig,z,eval_zero])
      obtain ⟨x,_,_,_,xd,_,_,_,_,fw,_⟩ :=
        M.first_last_dormant_cubic_ports strict ho f6 nonaligned noEigen escape T
      have hx : nodes Aᵣ x∈D := Finset.mem_image.mpr
        ⟨x,(mem_originalCyclicDormantSites x).mpr xd,rfl⟩
      exact real_four_dormant_cubic_marks_false D four pn T.cubic
        (fun k=>T.dormant_hull_moments ho k.val (by change k.val+D.card≤8; have := k.isLt; omega))
        (M.dormant_clock_legendre_of_quiet_raw_origin strict ho f6 nonaligned noEigen escape raw quiet)
        hx (by simpa only [pow_one] using fw 1 (by decide) (by decide))
        (fw 2 (by decide) (by decide))
  · exact M.length_five_false strict ho f6 nonaligned noEigen escape

#print axioms CyclicActualHeadFrame.dormant_clock_legendre_of_quiet_raw_origin
#print axioms CyclicActualHeadFrame.real_quiet_raw_origin_length_ge_three_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
