module
public import ERK12WidthEighteenLobattoIndexedGrid
public import ERK12WidthEighteenGaussIntervalSubsets

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals

open Polynomial RKCert.Endpoint GaussIntervals CardinalPair
noncomputable section

/-- An actual set of real factor values is identified with a
single finite mask. Both cardinality and the literal monic
product are preserved; no approximate matching is used. -/
theorem exact_lobatto_factor_mask {z : Nat→ℝ} (grid : IndexedRealLobattoGrid z)
    (ids : List Nat) (unique : ids.Nodup) (valid : ∀ i∈ids,i≤6)
    (j : Nat) (T : Finset ℝ) (omitted : z j∉T)
    (cover : ∀ a∈T,∃ i∈ids,z i=a) :
    ∃ xs : List Nat,xs∈rootSubsets (ids.filter (· != j)) ∧ xs.length=T.card ∧
      (∀ i∈xs,i≤6) ∧ rootProduct z xs=nodalHull T := by
  classical
  let base := ids.filter (· != j)
  let test : Nat→Bool := fun i=>decide (z i∈T)
  let xs := base.filter test
  have old (i : Nat) (hi : i∈xs) : i∈ids :=
    (List.mem_filter.mp (List.mem_filter.mp hi).1).1
  have nd : xs.Nodup := (unique.filter _).filter _
  have ndMap : (xs.map z).Nodup := List.Nodup.map_on (fun i hi k hk e=>
      grid.injective (valid i (old i hi)) (valid k (old k hk)) e) nd
  have setRewrite : (xs.map z).toFinset=T := by
    ext a
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact of_decide_eq_true ((List.mem_filter.mp hi).2)
    · intro ha
      obtain ⟨i,im,eq⟩ := cover a ha
      have ij : i≠j := by
        intro e
        subst i
        exact omitted (eq.symm ▸ ha)
      refine ⟨i,List.mem_filter.mpr ⟨?_,by simp [test,eq,ha]⟩,eq⟩
      exact List.mem_filter.mpr ⟨im,by simp [ij]⟩
  have len : T.card=xs.length := by
    rw [←setRewrite,List.toFinset_card_of_nodup ndMap,List.length_map]
  refine ⟨xs,filtering_yields_enumerated_subset test base,len.symm,
    fun i hi=>valid i (old i hi),?_⟩
  rw [nodalHull,←setRewrite,List.prod_toFinset _ ndMap]
  simp only [rootProduct,List.map_map,Function.comp_def]

private theorem reverse_at {j : Nat} (hit : j∈reverseIds) : reverseCheck j := by
  have h := reverseIds_mem.mp hit
  have f : j=1∨j=2∨j=3∨j=4∨j=5∨j=6 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl
  · exact lobatto_reverse_1
  · exact lobatto_reverse_2
  · exact lobatto_reverse_3
  · exact lobatto_reverse_4
  · exact lobatto_reverse_5
  · exact lobatto_reverse_6

private theorem forward_at {j : Nat} (hit : j∈reverseIds) : forwardCheck j := by
  have h := reverseIds_mem.mp hit
  have f : j=1∨j=2∨j=3∨j=4∨j=5∨j=6 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl
  · exact lobatto_forward_1
  · exact lobatto_forward_2
  · exact lobatto_forward_3
  · exact lobatto_forward_4
  · exact lobatto_forward_5
  · exact lobatto_forward_6

theorem reverse_lobatto_mask_nonzero {j : Nat} (target : j∈reverseIds) {xs : List Nat}
    (mask : xs∈rootSubsets (reverseIds.filter (· != j))) (size : xs.length≤3) :
    strongSign (primitive60Box lobattoBox j xs)≠0 := by
  have member : xs∈reverseMasks j :=
    List.mem_filter.mpr ⟨mask,by simp [size]⟩
  have test := List.all_eq_true.mp (reverse_at target).2 _
    (List.mem_map.mpr ⟨xs,member,rfl⟩)
  intro gone
  simp [gone] at test

theorem forward_lobatto_mask_nonzero {j : Nat} (target : j∈reverseIds) {xs : List Nat}
    (mask : xs∈rootSubsets (forwardIds.filter (· != j))) (size : xs.length=4) :
    strongSign (primitive60Box lobattoBox j xs)≠0 := by
  have member : xs∈forwardMasks j :=
    List.mem_filter.mpr ⟨mask,by simp [size]⟩
  have test := List.all_eq_true.mp (forward_at target).2 _
    (List.mem_map.mpr ⟨xs,member,rfl⟩)
  intro gone
  simp [gone] at test

/-- Transport a proved sign of the *same* enumerated mask to its
true real primitive, cancelling the exact integral scale 60. -/
theorem real_lobatto_nonzero_of_mask {z : Nat→ℝ} (grid : IndexedRealLobattoGrid z)
    {j : Nat} (target : j≤6) {xs : List Nat} (valid : ∀ i∈xs,i≤6)
    (size : xs.length≤4) (sign : strongSign (primitive60Box lobattoBox j xs)≠0) :
    (primitive (X*rootProduct z xs)).eval (z j)≠0 := by
  have receipt := primitive60_box_holds lobattoBox z j xs size (grid.bounded j target)
    (fun i hi=>grid.bounded i (valid i hi))
  have nz := strong_sign_sound receipt sign
  intro gone
  apply nz
  rw [gone,mul_zero]

#print axioms exact_lobatto_factor_mask
#print axioms reverse_lobatto_mask_nonzero
#print axioms forward_lobatto_mask_nonzero
#print axioms real_lobatto_nonzero_of_mask

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals
end
