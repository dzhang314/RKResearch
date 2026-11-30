module
public import SDIRKSevenFourClockFinalGSound
public import SDIRKSevenFourClockFinalGData

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Standard-only exclusion of every at-most-four-live-label terminal
ghost chart from the literal original HasOrder predicate. The two
front phases have separate exact finite receipts. -/
theorem no_actual_four_live_final_G_of_replays
    (z : fourClockGZPass fourClockGZExact=true) (tail : fourGTailPassed=true)
    (nz : fourGUnitNorm≠0) (arith : fourGUnitPassed fourGUnitInverse fourGUnitNorm=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5=0) : False := by
  by_cases f : A 2 1=0
  · exact no_actual_four_live_GZ_of_replay z ho ha hd hγ cap cover b5 f
  · have fg : FrontTapGuard γ A true := div_ne_zero f hγ
    have hD := (actual_four_clock_rear_cuts ho ha hd hγ cap cover).1
    have j := (actual_terminal_ghost_phase ho ha hd hγ b5).cubic
    have c := actual_terminal_ghost_contacts ho ha hd hγ b5 true fg
    rw [A_causal_coeffs] at c
    exact no_four_G_arithmetic_contacts j hD c.nn (c.pivot_free (inv_ne_zero hγ))
      tail fourGUnitInverse fourGUnitNorm nz arith

#print axioms no_actual_four_live_final_G_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
