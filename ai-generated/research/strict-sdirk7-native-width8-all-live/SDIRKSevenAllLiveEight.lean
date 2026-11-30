module
public import SDIRKSevenAAOneExceptionalEndpoint
public import SDIRKSevenVisibleMixed
public import SDIRKSevenExactCrossContacts

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Complete native phase dispatcher on the actual all-live face.
Split the *raw* matrix entries. Conversion to a normalized rear tap
uses both literal local weights; it cannot be applied to zero weights. -/
theorem no_actual_all_live_width_eight_of_replays
    (s : AAJointSReplays) (t : AAWholeFiberReplays)
    (p : thirdPrimaryPassed=true) (r : thirdResiduePassed=true)
    (e : ∀ two : Bool, exceptionProjectionPassed (exceptionExact two)=true)
    (f : ∀ two : Bool, exceptionResiduePassed two=true)
    (md : allPassed=true) (mr : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) : False := by
  have vis := actual_visible_of_first_weight ha hd hγ (hb 0)
  have fnz (n : A 2 1≠0) : frontNearTap γ A≠0 := div_ne_zero n hγ
  have rnz (n : A 6 5≠0) : rearNearTap γ A b≠0 :=
    div_ne_zero (mul_ne_zero n (hb 6)) (mul_ne_zero hγ (hb 5))
  by_cases hF : A 2 1=0 <;> by_cases hR : A 6 5=0
  · exact no_actual_ZZ ho ha hd hγ hF hR
  · exact no_actual_ZA_mixed_of_literal_replays md mr ho ha hd hγ vis hF (rnz hR)
  · exact no_actual_AZ_mixed_of_literal_replays md mr ho ha hd hγ vis (fnz hF) hR
  · exact actual_all_live_AA_no_order_of_all_spacing_replays s t p r e f ho ha hd hγ hb (fnz hF) (rnz hR)

#print axioms no_actual_all_live_width_eight_of_replays

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
