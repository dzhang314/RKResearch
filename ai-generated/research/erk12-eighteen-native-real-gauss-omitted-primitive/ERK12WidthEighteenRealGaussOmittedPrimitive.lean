module
public import ERK12WidthEighteenGaussIntervalSubsets

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial RKCert.Endpoint GaussIntervals
noncomputable section

/-- The exact real arithmetic gate. Every actual root selection is
mapped to one of the enumerated finite interval tests. No numerical
tolerance or overlap of projections is an assumption. -/
theorem real_legendre_six_omitted_primitive
    (T : Finset ℝ) (x : ℝ) (few : T.card≤4)
    (roots : ∀ a∈T,(minimumLegendreSix ℝ).eval a=0)
    (target : (minimumLegendreSix ℝ).eval x=0) (omitted : x∉T) :
    (primitive (X*nodalHull T)).eval x≠0 := by
  obtain ⟨z,increasing,boxes,grid⟩ := real_shifted_legendre_six_exact_boxes
  obtain ⟨j,jx⟩ := (grid x).mp target
  have leftOut : z j∉T := by rw [jx]; exact omitted
  obtain ⟨xs,hit,size,valid,model⟩ := enumerated_mask_for_root_set z increasing.injective j T few
    (fun a ha=>(grid a).mp (roots a ha)) leftOut
  let f := realRootValue z
  have bound (i : Nat) (hi : i<6) : Holds (root i) (f i) := by
    change Holds (root i) (realRootValue z i)
    rw [real_root_value_valid z hi]
    exact root_bracket_holds (boxes ⟨i,hi⟩).1 (boxes ⟨i,hi⟩).2.1
  have carrier := primitive60_holds f j.val xs size (bound j.val j.isLt)
    (fun i hi=>bound i (valid i hi))
  change Holds _ (60*(primitive (X*rootProduct (realRootValue z) xs)).eval
    (realRootValue z j.val)) at carrier
  rw [model,real_root_value_valid z j.isLt,show z ⟨j.val,j.isLt⟩=x from jx] at carrier
  have nonzero := strong_sign_sound carrier (strong_sign_on_enumerated_mask j hit)
  intro vanish
  apply nonzero
  rw [vanish,mul_zero]

#print axioms real_legendre_six_omitted_primitive

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
