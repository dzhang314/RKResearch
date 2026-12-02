module

public import RKCert.ReviewedNative.SDIRK8TenCutFactors
public import RKCert.ReviewedNative.IntegerHornerRootCover

@[expose] public section
/-! A single explicit finite set contains every genuine strict diagonal
with active depth below eight.  This holds over any characteristic-zero
coefficient field. In an ordered field every member is positive. -/
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay ShiftedWords GradedPathHeight

theorem field_candidate_cover (K : Type*) [Field K] [CharZero K] :
    ∃ S : Finset K,S.card≤285 ∧ ∀ g,g∈S ↔ candidate g := by
  have ok : retained.all RootCover.headNonzero=true := by decide
  have degree : RootCover.sumBudget retained=285 := by decide
  simpa only [degree,candidate] using RootCover.root_finset (K:=K) retained ok

/-- The two walk relations coincide, not only for a nonzero stabilizing
sum. The strict increase uses exactly lower triangularity and the true
common diagonal. -/
theorem steps_iff_chronological {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {b : Fin s→K} (g : K) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i=g) (n : ℕ) (j : Fin s) :
    Steps (edgeMatrix A g) b n j ↔ ChronPath A b n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨i,h,tail⟩
      have diff : i≠j := by
        intro eq;subst j;exact h (by simp [edgeMatrix,hd])
      have tap : A i j≠0 := by simpa [edgeMatrix,diff] using h
      have inc : j < i := by
        by_contra! leq
        exact tap (ht (show i < j from lt_of_le_of_ne leq diff))
      exact ⟨i,inc,tap,(ih i).mp tail⟩
    · rintro ⟨i,inc,tap,tail⟩
      exact ⟨i,by simpa [edgeMatrix,inc.ne'] using tap,(ih i).mpr tail⟩

/-- The budget counts possible diagonals, not tableaux. In particular
a coefficient outside this explicit set forces a genuine increasing
eight-edge path to an individually nonzero physical output weight. -/
theorem finite_or_eight (K : Type*) [Field K] [CharZero K] :
    ∃ S : Finset K,S.card≤285 ∧ (∀ g,g∈S ↔ candidate g) ∧
      ∀ {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K},HasOrder 8 A b → s≤10 →
      ∀ g : K,g≠0 → A.IsLowerTriangular → (∀ i,A i i=g) → (g∈S ∨ ∃ j,ChronPath A b 8 j) := by
  obtain ⟨S,m,mem⟩:=field_candidate_cover K
  refine ⟨S,m,mem,?_⟩
  intro s A b ord width g nz ht hd
  by_cases live : ∃ j,ChronPath A b 8 j
  · exact Or.inr live
  · exact Or.inl ((mem g).mpr (retained_of_shallow ord (by simpa only [Fintype.card_fin] using width) g nz
      (fun j p=>live ⟨j,(steps_iff_chronological g ht hd 8 j).mp p⟩)))

theorem negative_diagonal_eight {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (ord : HasOrder 8 A b)
    (width : s≤10) (g : K) (neg : g<0) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i=g) :
    ∃ j,ChronPath A b 8 j := by
  obtain ⟨j,p⟩:=genuine_eight_steps_of_negative ord (by simpa only [Fintype.card_fin] using width) g neg
  exact ⟨j,(steps_iff_chronological g ht hd 8 j).mp p⟩

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
