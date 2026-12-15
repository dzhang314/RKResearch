module

import RKCert.ReviewedNative.ACWordForkAdjunction

open RKResearch FiniteRootedTree RKResearch.Certified.Graded
open scoped FiniteRootedTree Matrix BigOperators

private def twoTwigs : FiniteRootedTree :=
  (leaf ◂ (leaf ◂ leaf)) # (leaf ◂ (leaf ◂ leaf))

private theorem normalized_size5_fork_read {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordForkOrder 5 A b) :
    row b (normTree A twoTwigs) = (5 : K)⁻¹ := by
  have word : ACWordTree (leaf ◂ (leaf ◂ leaf)) := .primitive (.primitive .leaf)
  have fork : ACWordForkTree twoTwigs := .join word word
  have size : (twoTwigs.order : ℕ) = 5 := by decide +kernel
  have hy : b - (∑ k : Fin (0+1), (1 : K) • directStageWeight A b k.val) ∈
      reverseWordDefect A b 0 := by
    have stage : directStageWeight A b 0 = b := by
      funext i
      change b i * (nodes A i)^0 = b i
      rw [pow_zero, mul_one]
    rw [Fin.sum_univ_one]
    change b - (1 : K) • directStageWeight A b 0 ∈ (⊥ : Submodule K (Fin s → K))
    rw [one_smul, stage, sub_self]
    exact Submodule.zero_mem _
  have e := HasTreeOrderOn.direct_model_normTree_pair ho acWordFork_wrapClosed
    (u := (fun _ : Fin (0+1) => (1 : K))) hy fork
    (by simpa only [size, Nat.zero_add] using (le_rfl : 5 ≤ 5))
  simpa [Fin.sum_univ_one, size, one_div] using e

private theorem quadratic_defect_square_read {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b y : Fin s → K} {u : Fin 2 → K}
    (ho : HasACWordForkOrder 6 A b)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b 1) :
    row y (monomialStageDefect A 1 * monomialStageDefect A 1) = 0 := by
  have hd : monomialStageDefect A 1 ∈ acWordZeroSpace A 2 :=
    monomialStageDefect_mem_acWordZeroSpace A 1
  have hx : monomialStageDefect A 1 ∈ acWordSpace A 2 :=
    (le_sup_right.trans (acWordMidpoint_le_wordSpace A (q:=2) le_rfl)) hd
  exact ho.direct_model_wordDefect_mul_zero (h:=1) (a:=2) (l:=2) hy (by decide) hd hx

#check @HasTreeOrderOn.direct_model_normTree_pair
#check @HasACWordForkOrder.direct_model_wordDefect_mul_zero
#print axioms HasTreeOrderOn.map
#print axioms HasTreeOrderOn.direct_model_normTree_pair
#print axioms HasACWordForkOrder.direct_model_wordDefect_mul_zero
#print axioms normalized_size5_fork_read
#print axioms quadratic_defect_square_read
