module

public import ERK12WidthEighteenGaussQuarticContactTape
public import ERK12WidthEighteenGaussIntervalSubsets

import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The real scalar primitive for a quartic Legendre factor -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial RKCert.Endpoint GaussIntervals
open scoped Classical

noncomputable section

private theorem mask_for_quartic_set (z : Fin 6→ℝ) (inj : Function.Injective z)
    (T : Finset ℝ) (four : T.card=4) (grid : ∀ a∈T,∃ i,z i=a) :
    ∃ xs : List Nat,xs∈quarticContactFactors ∧ xs.length=4 ∧
      (∀ i∈xs,i<6) ∧ rootProduct (realRootValue z) xs=nodalHull T := by
  let f := realRootValue z
  let base := List.range 6
  let test : Nat→Bool := fun i=>decide (f i∈T)
  let xs := base.filter test
  have prior (i : Nat) (hi : i∈xs) : i∈base := (List.mem_filter.mp hi).1
  have valid (i : Nat) (hi : i∈xs) : i<6 := List.mem_range.mp (prior i hi)
  have nd : xs.Nodup := List.nodup_range.filter _
  have ndMap : (xs.map f).Nodup := List.Nodup.map_on (fun i hi k hk eq=>by
    change realRootValue z i=realRootValue z k at eq
    rw [real_root_value_valid z (valid i hi),real_root_value_valid z (valid k hk)] at eq
    exact congrArg Fin.val (inj eq)) nd
  have clockSet : (xs.map f).toFinset=T := by
    ext a
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact of_decide_eq_true ((List.mem_filter.mp hi).2)
    · intro ha
      obtain ⟨i,eq⟩ := grid a ha
      have value : f i.val=a := (real_root_value_valid z i.isLt).trans eq
      exact ⟨i.val,List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,by simp [test,value,ha]⟩,value⟩
  have card : T.card=xs.length := by
    rw [←clockSet,List.toFinset_card_of_nodup ndMap,List.length_map]
  have n4 : xs.length=4 := card ▸ four
  have hit : xs∈quarticContactFactors :=
    List.mem_filter.mpr ⟨filtering_yields_enumerated_subset test base,by simp [n4]⟩
  refine ⟨xs,hit,n4,valid,?_⟩
  rw [nodalHull,←clockSet,List.prod_toFinset _ ndMap]
  simp only [rootProduct,List.map_map,Function.comp_def,f]

private theorem signed_quartic_contact_tape (j : Fin 6) {xs : List Nat}
    (m : xs∈quarticContactFactors) : intervalExcludesZero (primitive60 j.val xs)=true := by
  have t : quarticContactChecks j.val := by
    fin_cases j
    · exact quartic_contact_0
    · exact quartic_contact_1
    · exact quartic_contact_2
    · exact quartic_contact_3
    · exact quartic_contact_4
    · exact quartic_contact_5
  exact List.all_eq_true.mp t.2 _ (List.mem_map.mpr ⟨xs,m,rfl⟩)

/-- The target can be any of the six true real Legendre roots,
whether or not it belongs to the quartic hull. -/
theorem real_legendre_six_quartic_primitive
    (T : Finset ℝ) (x : ℝ) (four : T.card=4)
    (roots : ∀ a∈T,(minimumLegendreSix ℝ).eval a=0)
    (target : (minimumLegendreSix ℝ).eval x=0) :
    (primitive (X*nodalHull T)).eval x≠0 := by
  obtain ⟨z,increasing,boxes,grid⟩ := real_shifted_legendre_six_exact_boxes
  obtain ⟨j,jx⟩ := (grid x).mp target
  obtain ⟨xs,hit,size,valid,model⟩ := mask_for_quartic_set z increasing.injective T four
    (fun a ha=>(grid a).mp (roots a ha))
  let f := realRootValue z
  have bound (i : Nat) (hi : i<6) : Holds (root i) (f i) := by
    change Holds (root i) (realRootValue z i)
    rw [real_root_value_valid z hi]
    exact root_bracket_holds (boxes ⟨i,hi⟩).1 (boxes ⟨i,hi⟩).2.1
  have carrier := primitive60_holds f j.val xs size.le (bound j.val j.isLt)
    (fun i hi=>bound i (valid i hi))
  change Holds _ (60*(primitive (X*rootProduct (realRootValue z) xs)).eval
    (realRootValue z j.val)) at carrier
  rw [model,real_root_value_valid z j.isLt,show z ⟨j.val,j.isLt⟩=x from jx] at carrier
  have signed : 0<(primitive60 j.val xs).lo ∨ (primitive60 j.val xs).hi<0 :=
    of_decide_eq_true (signed_quartic_contact_tape j hit)
  intro zero
  have lo : ((primitive60 j.val xs).lo:ℝ)≤0 := by simpa [zero] using carrier.lower
  have hi : (0:ℝ)≤((primitive60 j.val xs).hi:ℝ) := by simpa [zero] using carrier.upper
  rcases signed with q|q
  · exact not_lt_of_ge lo (by exact_mod_cast q)
  · exact not_lt_of_ge hi (by exact_mod_cast q)

#print axioms real_legendre_six_quartic_primitive

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
