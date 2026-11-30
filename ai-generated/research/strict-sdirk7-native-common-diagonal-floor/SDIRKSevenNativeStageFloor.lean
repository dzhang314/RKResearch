module
public import SDIRKSevenWidthEightCompiled
public import SDIRKSevenCommonDiagonalPad

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.StagePadding

/-- The transport with explicit replays adds no compiler assumption. -/
theorem strict_sdirk_order_seven_stage_floor_of_replays {K : Type} [Field K] [CharZero K]
    (r : WidthEightCompleteReplays)
    {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : 9≤s :=
  strict_sdirk_stages_gt_of_exact_exclusion
    (fun _ _ _ ho ha hd hγ=>no_actual_width_eight_order_seven_of_replays r ho ha hd hγ) ho ha hd hγ

#print axioms strict_sdirk_order_seven_stage_floor_of_replays

/-- Characteristic-zero strict SDIRK O(7) requires at least nine stages.
This compiler-filled corollary uses the same nonzero diagonal in every
appended row. There are no weight signs, supports or clocks in its premises. -/
theorem strict_sdirk_order_seven_stage_floor {K : Type} [Field K] [CharZero K]
    {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : 9≤s :=
  strict_sdirk_stages_gt_of_exact_exclusion
    (fun _ _ _ ho ha hd hγ=>no_actual_width_eight_order_seven ho ha hd hγ) ho ha hd hγ

#print axioms strict_sdirk_order_seven_stage_floor

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
