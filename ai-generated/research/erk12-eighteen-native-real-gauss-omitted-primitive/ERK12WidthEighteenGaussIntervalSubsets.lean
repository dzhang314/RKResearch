module
public import ERK12WidthEighteenGaussIntervalPrimitiveTape
public import RKCert.NodalHermiteRank
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

open Polynomial RKCert.Endpoint
noncomputable section

theorem filtering_yields_enumerated_subset (p : Nat→Bool) (xs : List Nat) :
    xs.filter p∈rootSubsets xs := by
  induction xs with
  | nil => simp [rootSubsets]
  | cons a xs ih =>
    change (a::xs).filter p∈rootSubsets xs++(rootSubsets xs).map (a::·)
    rw [List.mem_append]
    cases value : p a with
    | false =>
      left
      simpa [List.filter_cons,value] using ih
    | true =>
      right
      exact List.mem_map.mpr ⟨xs.filter p,ih,by simp [value]⟩

/-- Extension off the six-entry grid is never used by a selected
factor or the primitive target. -/
def realRootValue (z : Fin 6→ℝ) (i : Nat) : ℝ :=
  if hi : i<6 then z ⟨i,hi⟩ else 0

theorem real_root_value_valid (z : Fin 6→ℝ) {i : Nat} (hi : i<6) :
    realRootValue z i=z ⟨i,hi⟩ := by simp [realRootValue,hi]

/-- Every actual set of at most four roots off the target is assigned
to an enumerated mask with exactly the same monic product. No
matching between projection boxes is assumed. -/
theorem enumerated_mask_for_root_set (z : Fin 6→ℝ) (inj : Function.Injective z)
    (j : Fin 6) (T : Finset ℝ) (few : T.card≤4)
    (inGrid : ∀ a∈T,∃ i,z i=a) (omitted : z j∉T) :
    ∃ xs : List Nat,xs∈factorsAt j.val ∧ xs.length≤4 ∧ (∀ i∈xs,i<6) ∧
      rootProduct (realRootValue z) xs=nodalHull T := by
  classical
  let f := realRootValue z
  let base := (List.range 6).filter (· != j.val)
  let test : Nat→Bool := fun i=>decide (f i∈T)
  let xs := base.filter test
  have prior (i : Nat) (hi : i∈xs) : i∈base := (List.mem_filter.mp hi).1
  have valid (i : Nat) (hi : i∈xs) : i<6 :=
    List.mem_range.mp (List.mem_filter.mp (prior i hi)).1
  have nd : xs.Nodup := (List.nodup_range.filter _).filter _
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
      obtain ⟨i,eq⟩ := inGrid a ha
      have fEq : f i.val=a := (real_root_value_valid z i.isLt).trans eq
      have outside : i.val≠j.val := by
        intro e
        obtain rfl : i=j := Fin.ext e
        exact omitted (eq.symm ▸ ha)
      refine ⟨i.val,List.mem_filter.mpr ⟨?_,by simp [test,fEq,ha]⟩,fEq⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,by simp [outside]⟩
  have card : T.card=xs.length := by
    rw [←clockSet,List.toFinset_card_of_nodup ndMap,List.length_map]
  have size : xs.length≤4 := card ▸ few
  have hit : xs∈factorsAt j.val :=
    List.mem_filter.mpr ⟨filtering_yields_enumerated_subset test base,by simp [size]⟩
  refine ⟨xs,hit,size,valid,?_⟩
  rw [nodalHull,←clockSet,List.prod_toFinset _ ndMap]
  simp only [rootProduct,List.map_map,Function.comp_def,f]

theorem strong_sign_on_enumerated_mask (j : Fin 6) {xs : List Nat}
    (hit : xs∈factorsAt j.val) : strongSign (primitive60 j.val xs)≠0 := by
  have t : targetChecks j.val := by
    fin_cases j
    · exact root_bracket_0
    · exact root_bracket_1
    · exact root_bracket_2
    · exact root_bracket_3
    · exact root_bracket_4
    · exact root_bracket_5
  have all := t.2.2.2.2.2
  have m := List.all_eq_true.mp all _ (List.mem_map.mpr ⟨xs,hit,rfl⟩)
  intro eq
  simp [eq] at m

#print axioms enumerated_mask_for_root_set
#print axioms strong_sign_on_enumerated_mask

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
