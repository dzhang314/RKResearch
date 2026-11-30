module

public import DonorSchurPhysical
public import PrefixRankProfile

@[expose] public section

namespace ERKPhysical.Donor
open ERKPhysical.PrefixRank RKResearch ERKEndpoint.Reviewed Finset
open scoped Matrix

noncomputable def remainder (i : Nat) (j : Fin 17) :=
  (leftAdj i ᵥ* A) j-rightAdj i j

theorem remainder_support (i : Nat) (hi : i < 5) (j : Fin 17) (hj : 8≤j.val) :
    remainder i j=0 := by
  rw [remainder,literalSuffixAdjoints i hi j hj,sub_self]

/-- The suffix plus actual first-eight rooted rank leaves precisely the
old rooted annihilation test. The premise concerns normalized profiles
and is not a request for any of the adjoint row identities themselves. -/
theorem adjoint_from_rooted_prefix (i : Nat) (hi : i < 5)
    (h : ∀ t : FiniteRootedTree, (t.order:ℕ)≤5 → remainder i ⬝ᵥ ERKEndpoint.Reviewed.norm A t=0) :
    leftAdj i ᵥ* A=rightAdj i := by
  let z (j : Nat):ℝ := remainder i (pIndex j)
  have hof : ∀ t : FiniteRootedTree,(t.order:ℕ)≤5→
      ∑ j∈range 8,z j*Φ t A (pIndex j)=0 := by
    intro t ht
    let f (j : Nat) := z j*Φ t A (pIndex j)
    have total : (∑ j∈range 17,f j)=remainder i ⬝ᵥ Φ t A := by
      rw [←Fin.sum_univ_eq_sum_range f 17]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro j _
      have s : pIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      simp [f,z,s]
    have pull : (remainder i ⬝ᵥ ERKEndpoint.Reviewed.norm A t)=
        ((t.forestFactorial:ℕ):ℝ)*(remainder i ⬝ᵥ Φ t A) := by
      simp only [dotProduct,ERKEndpoint.Reviewed.norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hnorm := h t ht
    rw [pull,←total] at hnorm
    have d : ((t.forestFactorial:ℕ):ℝ)≠0 :=
      Nat.cast_ne_zero.mpr t.forestFactorial.ne_zero
    have f0 : (∑ j∈range 17,f j)=0 := (mul_eq_zero.mp hnorm).resolve_left d
    have cut : (∑ j∈range 8,f j)=∑ j∈range 17,f j := by
      apply Finset.sum_subset (by exact range_mono (by decide))
      intro j hj hnot
      have j17 := mem_range.mp hj
      have j8 : 8≤j := Nat.le_of_not_gt (by simpa [mem_range] using hnot)
      have hz : remainder i (pIndex j)=0 :=
        remainder_support i hi (pIndex j) (by simpa [pIndex,Nat.mod_eq_of_lt j17] using j8)
      simp [f,z,hz]
    exact cut.trans f0
  have hz := literalPrefixSeparates z hof
  funext j
  apply sub_eq_zero.mp
  change remainder i j=0
  by_cases low : j.val < 8
  · have en : pIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa [z,en] using hz j.val low
  · exact remainder_support i hi j (by omega)

#print axioms adjoint_from_rooted_prefix
end ERKPhysical.Donor
