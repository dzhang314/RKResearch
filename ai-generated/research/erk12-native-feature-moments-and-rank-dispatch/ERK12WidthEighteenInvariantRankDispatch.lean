module

public import ERK12WidthEighteenInvariantTwoClockPair
public import ERK12WidthEighteenCoordinateAlignment
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section

/-! # Reduction to the rank-three clock-eigenrow feature branch -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse RKCert.Endpoint Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem grade_nine_pair_row_mul_zero {r : Fin 18 → K} {x : K}
    (one : PhysicalGradeNinePair A r x)
    {u v : Fin 18→K} (hu : u∈treeSpace A 9) (hv : v∈treeSpace A 9) :
    row (u*v) r=0 := by
  classical
  obtain ⟨i,j,ij,_,_,_,_,neg,off,eq⟩ := one
  have vec : r=r i • coordinate i+r j • coordinate j := by
    funext k
    by_cases hi : k=i
    · subst k
      simp [coordinate,ij.ne]
    · by_cases hj : k=j
      · subst k
        simp [coordinate,ij.ne.symm]
      · simp [coordinate,hi,hj,off k hi hj]
  have zero : row (u*v) (r i • coordinate i+r j • coordinate j)=0 := by
    rw [map_add,map_smul,map_smul,row_coordinate,row_coordinate,Pi.mul_apply,Pi.mul_apply,
      eq _ hu,eq _ hv,neg]
    simp
  exact vec.symm ▸ zero

/-- The invariant non-eigen plane describes two exact physical pair
equalities. Its primal room is closed under pointwise multiplication
whether or not pure quartic rank is four. -/
theorem actual_minimum_invariant_noneigen_ninth_algebra
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (none : ∀ x : K, diag (nodes A) (firstSeed A b)≠x • firstSeed A b)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    ∀ u∈treeSpace A 9, ∀ v∈treeSpace A 9, u*v∈treeSpace A 9 := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have inv : (back A b 1).map (diag (nodes A))≤back A b 1 := by
    rwa [T.backOne]
  obtain ⟨x,y,_,_,plane,px,py⟩ :=
    actual_minimum_nonaligned_invariant_two_clock_pairs strict ho f6 nonaligned none inv
  intro u hu v hv
  rw [←annih_annih (treeSpace A 9),←T.backOne,plane]
  apply mem_annih.mpr
  intro r hr
  obtain ⟨g,hg,d,hd,rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hg
  obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hd
  simp only [map_add,map_smul,grade_nine_pair_row_mul_zero px hu hv,
    grade_nine_pair_row_mul_zero py hu hv,smul_zero,add_zero]

/-- The only unresolved invariant branch after the known native coordinate
alignment is the genuine rank-three branch with a nonzero clock eigenrow.
The result does not assert that a nonaligned tableau of that branch exists. -/
theorem actual_minimum_invariant_aligns_or_rank_three_eigen
    (floor : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i≤j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    (∃ (T : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K),
      (∀ i j, i≤j → T i j=0) ∧ HasOrder 12 T w ∧ firstSeed T w=0) ∨
    (WidthPureRank A 4=3 ∧ firstSeed A b≠0 ∧
      ∃ x : K, diag (nodes A) (firstSeed A b)=x • firstSeed A b) := by
  classical
  by_cases aligned : firstSeed A b=0
  · exact Or.inl ⟨A,b,strict,ho,aligned⟩
  by_cases four : WidthPureRank A 4=4
  · exact Or.inl (actual_minimum_quartic_four_invariant_aligns floor strict ho four f6 stable)
  by_cases eigen : ∃ x : K, diag (nodes A) (firstSeed A b)=x • firstSeed A b
  · have low := erk_paid_rank_interval strict ho (a:=1) (q:=4) (by decide) (by decide) (by decide)
    have high := erk_paid_rank_interval strict ho (a:=4) (q:=5) (by decide) (by decide) (by decide)
    change finrank K (zeroSpace A 1)+3≤WidthPureRank A 4 at low
    change WidthPureRank A 4+1≤WidthPureRank A 5 at high
    rw [actual_width18_quintic_pure_rank_five strict ho] at high
    exact Or.inr ⟨by omega,aligned,eigen⟩
  · exact Or.inl (actual_minimum_coordinate_grade_nine_aligns floor strict ho f6
      (actual_minimum_invariant_noneigen_ninth_algebra strict ho f6 aligned
        (fun x h=>eigen ⟨x,h⟩) stable))

#print axioms actual_minimum_invariant_noneigen_ninth_algebra
#print axioms actual_minimum_invariant_aligns_or_rank_three_eigen

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
