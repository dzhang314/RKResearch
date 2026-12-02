module

public import ERKClockLocalAdvance
public import ERK12WidthEighteenNonalignedClockFibers
public import ERK12WidthEighteenLatestPaidRead

@[expose] public section

/-! # The eigenrow's real second backward generator is its advance -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Even when the rank-two room is invariant, a clock-localized
first residual has a nonzero actual transpose advance. The genuine
second room is spanned by the first row and that advance. -/
theorem actual_minimum_nonaligned_one_clock_advance
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (x : K) (localAt : ∀ i, firstSeed A b i≠0 → nodes A i=x) :
    mat A.transpose (firstSeed A b)≠0 ∧
      back A b 1=K ∙ firstSeed A b ⊔ K ∙ mat A.transpose (firstSeed A b) := by
  let r := firstSeed A b
  let z := mat A.transpose r
  have paid : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have lift (v : Fin 18 → K) (hv : v∈treeSpace A 9) :
      ∃ w∈treeSpace A 5, ∀ i, nodes A i=x → w i=v i :=
    actual_minimum_nonaligned_grade_nine_fibre_lift strict ho f6 nonaligned x hv
  have nz : z≠0 := clock_local_top_advance_ne_zero (q:=6) (by decide) nonaligned x
    localAt paid lift (actual_width_eighteen_tree_eleven_top strict ho)
  obtain ⟨i,ni,_,last⟩ := actual_width_eighteen_latest_first_seed_live strict ho nonaligned
  have zi : z i=0 := transpose_tail_zero strict last le_rfl
  have no : z∉K ∙ r := by
    intro mem
    obtain ⟨k,h⟩ := Submodule.mem_span_singleton.mp mem
    have ati := congrFun h i
    have kz : k*r i=0 := by simpa only [Pi.smul_apply,smul_eq_mul,zi] using ati
    have k0 := (mul_eq_zero.mp kz).resolve_right ni
    rw [k0,zero_smul] at h
    exact nz h.symm
  have in0 : r∈back A b 0 := Submodule.mem_span_singleton_self _
  have in1 : r∈back A b 1 := adjointFlag_le_succ (pairCredit A b) 0 in0
  have inz : z∈back A b 1 :=
    adjointFlag_transpose (pairCredit A b) 0 (Submodule.mem_map_of_mem in0)
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have rank := (T.measured.flagExact 1 (by decide)).2.1
  rw [first_dim_one nonaligned] at rank
  refine ⟨nz,?_⟩
  change back A b 1=K ∙ r ⊔ K ∙ z
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr in1)
      ((Submodule.span_singleton_le_iff_mem ..).mpr inz)
  · rw [Submodule.finrank_sup_span_singleton no,finrank_span_singleton nonaligned,rank]

/-- If that second room is clock-invariant, its actual advance is
another clock eigenrow. Its abscissa is not assumed to be the first
one. Strict chronology supplies the coefficient discriminator. -/
theorem actual_minimum_nonaligned_one_clock_invariant_advance_eigen
    (strict : ∀ i j, i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (x : K) (localAt : ∀ i, firstSeed A b i≠0 → nodes A i=x)
    (stable : (back A b 1).map (diag (nodes A))≤back A b 1) :
    ∃ y : K, diag (nodes A) (mat A.transpose (firstSeed A b)) =
      y • mat A.transpose (firstSeed A b) := by
  let r := firstSeed A b
  let z := mat A.transpose r
  have shape := (actual_minimum_nonaligned_one_clock_advance strict ho f6 nonaligned x localAt).2
  change back A b 1=K ∙ r ⊔ K ∙ z at shape
  have inZ : z∈back A b 1 := by
    rw [shape]
    exact (show K ∙ z ≤ K ∙ r ⊔ K ∙ z from le_sup_right) (Submodule.mem_span_singleton_self _)
  have inv : diag (nodes A) z∈back A b 1 := stable (Submodule.mem_map_of_mem inZ)
  rw [shape] at inv
  obtain ⟨_,ha,_,hb,h⟩ := Submodule.mem_sup.mp inv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨i,ni,_,last⟩ := actual_width_eighteen_latest_first_seed_live strict ho nonaligned
  have zi : z i=0 := transpose_tail_zero strict last le_rfl
  have ai : a*r i=0 := by
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag_apply,zi,mul_zero,add_zero]
      using congrFun h i
  have az := (mul_eq_zero.mp ai).resolve_right ni
  rw [az,zero_smul,zero_add] at h
  exact ⟨y,h.symm⟩

#print axioms actual_minimum_nonaligned_one_clock_advance
#print axioms actual_minimum_nonaligned_one_clock_invariant_advance_eigen

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
