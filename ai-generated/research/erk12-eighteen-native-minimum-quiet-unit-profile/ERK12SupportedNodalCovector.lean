module
public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.RowAnnihilator
public import RKCert.NodalPrimitive
import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- A covector supported on at most q+1 distinct physical clocks
cannot annihilate the original E_q except by vanishing. This
does not assume order or sign conditions. -/
theorem actual_small_supported_nodal_covector_zero
    {A : Matrix (Fin n) (Fin n) K} {q : ℕ} (S : Finset (Fin n))
    (small : S.card ≤ q+1) (inj : Set.InjOn (nodes A) S)
    {v : Fin n→K} (paid : v∈annih (treeSpace A q))
    (support : ∀ i,i∉S→v i=0) : v=0 := by
  funext i
  change v i=0
  by_cases yes : i∈S
  · let T := (S.erase i).image (nodes A)
    let P := nodalHull T
    have card : T.card≤q := by
      have h : ((S.erase i).image (nodes A)).card≤(S.erase i).card := Finset.card_image_le
      rw [Finset.card_erase_of_mem yes] at h
      have pos := Finset.card_pos.mpr ⟨i,yes⟩
      change T.card≤S.card-1 at h
      omega
    have degree : P.natDegree≤q := (natDegree_nodalHull T).le.trans card
    have notThere : nodes A i∉T := by
      intro hit
      obtain ⟨j,jT,eq⟩ := Finset.mem_image.mp hit
      obtain ⟨different,jS⟩ := Finset.mem_erase.mp jT
      exact different (inj jS yes eq)
    have nz : P.eval (nodes A i)≠0 := by
      change (nodalHull T).eval (nodes A i)≠0
      rw [nodalHull,eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro a aT
      simpa only [eval_sub,eval_X,eval_C,sub_ne_zero] using
        (show nodes A i≠a from fun equal=>notThere (equal.symm ▸ aT))
    have e := mem_annih.mp paid _ (evalNodes_mem_treeSpace A P degree)
    simp only [row_apply,dotProduct,evalNodes_apply] at e
    rw [Finset.sum_eq_single i] at e
    · exact (mul_eq_zero.mp e).resolve_right nz
    · intro j _ ji
      by_cases js : j∈S
      · have member : nodes A j∈T := Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨ji,js⟩,rfl⟩
        rw [show P.eval (nodes A j)=0 from nodalHull_eval_of_mem member,mul_zero]
      · rw [support j js,zero_mul]
    · simp
  · exact support i yes

theorem exact_nodal_factor_of_same_degree {P : K[X]} {T : Finset K}
    (small : P.natDegree≤T.card) (roots : ∀ x∈T,P.eval x=0) :
    P=C P.leadingCoeff*nodalHull T := by
  have dvd : nodalHull T∣P := by
    unfold nodalHull
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ neq
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr neq).isUnit
    · intro x xT
      exact dvd_iff_isRoot.mpr (roots x xT)
  exact eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_nodalHull T) dvd
    ((natDegree_nodalHull T).symm ▸ small)

#print axioms actual_small_supported_nodal_covector_zero
#print axioms exact_nodal_factor_of_same_degree

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
