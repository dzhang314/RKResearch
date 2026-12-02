module

public import ERK12WidthEighteenCyclicFiveDormantNoUnitIngress
public import ERK12WidthEighteenCyclicRealFiveDormantUnit
public import ERK12WidthEighteenCyclicRealQuietLivingFourExit
public import ERK12WidthEighteenCyclicQuietRawHighHeads
public import ERK12WidthEighteenCyclicCommonActiveOrigin
public import RKNoUnitCubicProjectionExit

@[expose] public section

/-! # All real higher heads in the original common cyclic width-eighteen chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The no-unit part of the original five-dormant quiet living
origin exits over any characteristic-zero field. -/
theorem CyclicActualHeadFrame.five_dormant_no_unit_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (five : (originalCyclicDormantClocks A b).card=5)
    (living : b 0≠0) (quiet : firstSeed A b 0=0)
    (noUnit : (1:K)∉originalCyclicDormantClocks A b) : False := by
  obtain ⟨x,y,u,_,_,_,_,nz,fit,F,H2,H3⟩ := M.five_dormant_no_unit_cubic_ingress
    strict ho f6 nonaligned noEigen escape T five living quiet noUnit
  exact NoUnitCubic.nonzero_slope_cubic_hankel_false nz fit F H2 H3

variable {B : Matrix (Fin 18) (Fin 18) ℝ} {β : Fin 18→ℝ}

/-- Every actual real common cyclic head of length at least three
is excluded in both raw masks. This does not exclude length two
or assert a new unconditional stage bound. -/
theorem CyclicActualHeadFrame.real_length_ge_three_false
    (strict : ∀ i j,i≤j → B i j=0) (ho : HasOrder 12 B β)
    (f6 : WidthPureRank B 6=6) (nonaligned : firstSeed B β≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock B) (firstSeed B β)≠a • firstSeed B β)
    (escape : ¬(back B β 1).map (diag (reflectedClock B))≤back B β 1)
    {r : ℕ} (r3 : 3≤r) {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame B β r U w) : False := by
  by_cases quiet : firstSeed B β 0=0
  · by_cases raw : β 0=0
    · exact M.real_quiet_raw_origin_length_ge_three_false strict ho f6
        nonaligned noEigen escape r3 raw quiet
    · have rk := M.head.rank
      rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl
      · exact M.real_length_three_quiet_living_false strict ho f6 nonaligned noEigen escape raw quiet
      · obtain ⟨v,P,H,T⟩ := M.exists_paid_cubic_profile strict ho f6 nonaligned noEigen escape
          (by decide) (by decide)
        obtain ⟨lo,hi,_⟩ := M.dormant_cubic_site_bounds strict ho f6
          nonaligned noEigen escape (by decide) T
        let D := originalCyclicDormantClocks B β
        change 3≤D.card at lo
        change D.card≤5 at hi
        rcases (show D.card=3 ∨ D.card=4 ∨ D.card=5 by omega) with three|four|five
        · exact M.real_three_dormant_cubic_false strict ho f6 nonaligned noEigen escape T three
        · exact M.real_four_dormant_living_false strict ho f6 nonaligned noEigen escape T four raw quiet
        · by_cases one : (1:ℝ)∈D
          · exact M.real_five_dormant_living_unit_clock_false strict ho f6
              nonaligned noEigen escape T five raw quiet one
          · exact M.five_dormant_no_unit_false strict ho f6 nonaligned noEigen escape T five raw quiet one
      · exact M.length_five_false strict ho f6 nonaligned noEigen escape
  · exact M.active_origin_length_ge_three_false strict ho f6 nonaligned noEigen escape r3 quiet

/-- Hence any remaining original real common cyclic head is of
length two. This is a reduction, not a length-two contradiction. -/
theorem actual_minimum_real_cyclic_head_length_two
    (strict : ∀ i j,i≤j → B i j=0) (ho : HasOrder 12 B β)
    (f6 : WidthPureRank B 6=6) (nonaligned : firstSeed B β≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock B) (firstSeed B β)≠a • firstSeed B β)
    (escape : ¬(back B β 1).map (diag (reflectedClock B))≤back B β 1) :
    ∃ U w,CyclicActualHeadFrame B β 2 U w := by
  obtain ⟨r,U,w,M⟩ := actual_minimum_cyclic_common_head_frame strict ho f6 nonaligned noEigen escape
  have lower := M.head.lengthLower
  have upper : r<3 := by
    by_contra! large
    exact M.real_length_ge_three_false strict ho f6 nonaligned noEigen escape large
  have eq : r=2 := by omega
  subst r
  exact ⟨U,w,M⟩

#print axioms CyclicActualHeadFrame.five_dormant_no_unit_false
#print axioms CyclicActualHeadFrame.real_length_ge_three_false
#print axioms actual_minimum_real_cyclic_head_length_two

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
