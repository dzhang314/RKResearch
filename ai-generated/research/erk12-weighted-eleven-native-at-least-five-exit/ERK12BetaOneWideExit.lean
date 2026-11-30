module
public import ERK12BetaOneUnmarkedDetector
public import ERK12BetaOneNewtonExitCore

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}

/-- This wide unmarked chart is impossible on the actual shift-one row.
The preceding files separately earn each input to the weighted-nine
exit; no terminal or tap liveness is stipulated by the conclusion. -/
theorem beta_one_wide_sixteen_false (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (wide : 6≤(betaOneSites A b).card) : False := by
  have mid := beta_one_eleven_width_sixteen_frame ha ho paid
  have liveH : betaOneH A b≠0 := by
    intro zero
    change 6≤(weightedSites (reflectedClock A) (betaOneH A b)).card at wide
    rw [zero] at wide
    simp [weightedSites] at wide
  have off := (mid.unmarked liveH).1
  obtain ⟨v,hv,late,⟨N⟩⟩ := beta_one_actual_unmarked_newton ha ho paid wide
  exact beta_one_newton_frame_impossible N ha ho paid hv mid.last.live off
    (beta_one_fin16_penultimate_zero ha ho paid hv late)

/-- Only this at-least-five label subset is needed by the protected
original tableau. No assertion is made for a general small-label
or marked shift-one output. -/
theorem beta_one_at_least_five_labels_false (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (enough : 5≤(betaOneSites A b).card) : False := by
  by_cases exactFive : (betaOneSites A b).card=5
  · exact beta_one_exact_five_labels_false ha ho paid exactFive
  · exact beta_one_wide_sixteen_false ha ho paid (by omega)

#print axioms beta_one_wide_sixteen_false
#print axioms beta_one_at_least_five_labels_false

end
end RKResearch.Certified.Graded.WeightedNative
end
