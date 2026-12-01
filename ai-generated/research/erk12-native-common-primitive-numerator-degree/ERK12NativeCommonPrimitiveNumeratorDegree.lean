module
public import ERK12NativeCommonNormalizedNumerator
public import ERK12NativeCardinalDegree

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- An arbitrary genuinely anchored quintic may be factored before
passing to the common normalized polynomial. Its primitive has the
corresponding fixed degree-six factor with one exact scalar anchor. -/
theorem primitive_factor_of_anchored_quintic (f : K[X]) (fd : f.natDegree≤5)
    (f0 : f.eval 0=0) :
    ∃ G : K[X],G.natDegree≤5 ∧ primitive f=X*G := by
  have dvd : ((X:K[X])-C (0:K))∣f := dvd_iff_isRoot.mpr f0
  have fx : (X:K[X])∣f := by simpa only [C_0,sub_zero] using dvd
  obtain ⟨F,rep⟩ := fx
  have small : F.natDegree≤4 := by
    by_cases zero : F=0
    · simp [zero]
    rw [rep,natDegree_mul X_ne_zero zero,natDegree_X] at fd
    omega
  rw [rep]
  exact primitive_anchored_factored_quintic F small

/-- The output of a true one-row paid primitive has exactly one
extra numerator degree, with the same true common factor debit. -/
theorem common_primitive_numerator_degree
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (q G R : K[X]) {r : ℕ}
    (qd : q.natDegree+J.card≤r) (gd : G.natDegree≤5) (rd : R.natDegree≤r) :
    (commonNormalizedNumerator M J q G (-R)).natDegree+J.card≤r+5 := by
  have d : (originalDeflatedD M J).natDegree+J.card=5 := by
    rw [original_deflated_D_degree,Finset.card_sdiff_of_subset sub]
    exact (Nat.sub_add_cancel (Finset.card_le_card sub)).trans five
  have v : (q*G).natDegree+J.card≤r+5 := by
    have product : (q*G).natDegree≤q.natDegree+G.natDegree := natDegree_mul_le
    omega
  have w : (originalDeflatedD M J*(-R)).natDegree+J.card≤r+5 := by
    have product : (originalDeflatedD M J*(-R)).natDegree≤(originalDeflatedD M J).natDegree+R.natDegree := by
      simpa only [natDegree_neg] using (natDegree_mul_le (p:=originalDeflatedD M J) (q:=-R))
    omega
  exact (Nat.add_le_add_right (natDegree_add_le _ _) _).trans (by omega)

#print axioms primitive_factor_of_anchored_quintic
#print axioms common_primitive_numerator_degree
end
end RKResearch.Certified.Graded.ERK12
end
