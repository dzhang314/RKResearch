module
public import ERK12WidthEighteenVisibleRawOriginRank
public import ERK12WidthEighteenVisibleCensusArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Exact visible finite ingress at six or more genuine zero
weights. The ordered tuple is (physical zero weights, visible
quintic rank, active raw h clocks, physical raw-origin rank). -/
theorem actual_sharp_visible_high_zero_cases
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠⊥) (six : 6 ≤ (physicalZeroSites b).card) :
    let z := (physicalZeroSites b).card
    let r := finrank K ((zeroSpace A 5).map (diag b))
    let l := (sharpRawHClockSites A b).card
    let o := sharpRawOriginReadRank A b
    (z=6 ∧ r=2 ∧ l=2 ∧ o=1) ∨ (z=6 ∧ r=1 ∧ l=1 ∧ o=1) ∨
      (z=6 ∧ r=1 ∧ l=2 ∧ o=0) ∨ (z=7 ∧ r=1 ∧ l=2 ∧ o=1) ∨
      (z=7 ∧ r=1 ∧ l=3 ∧ o=0) ∨ (z=8 ∧ r=1 ∧ l=3 ∧ o=1) := by
  let z := (physicalZeroSites b).card
  let l := (sharpRawHClockSites A b).card
  let o := sharpRawOriginReadRank A b
  dsimp only
  obtain ⟨r,w,r0,_,rr,coreRank,_,_,debit,labels⟩ :=
    actual_sharp_visible_moving_head_rank strict ho f6 live
  have core := actual_sharp_visible_quintic_raw_core strict ho f6 live
  have raw := actual_sharp_visible_quintic_raw_kernel_stable strict ho f6 live
  have rawCore : sharpRawSextic A b=sharpRawAnchoredBalanced A b := raw.trans core
  obtain ⟨oCap,_,origin⟩ := actual_sharp_raw_origin_rank_exact strict ho
  rw [rawCore] at origin
  have mask := actual_sharp_masked_numerical_rank_general strict ho f6 b
  rw [actual_raw_h_sites_eq_masked,finrank_ghostSpace_eq_card,origin,
    min_eq_right (by omega : (sharpRawHClockSites A b).card ≤ 4)] at mask
  rw [rr]
  change l+r≤4 at labels
  change z+2*r≤10 at debit
  change o≤1 at oCap
  change 6≤z at six
  change finrank K (sharpRawAnchoredBalanced A b)+o+l=z at mask
  have law : z=5-r+l+o := by omega
  exact visible_high_zero_tuple_nat z r l o six r0 oCap debit labels law

#print axioms actual_sharp_visible_high_zero_cases
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
