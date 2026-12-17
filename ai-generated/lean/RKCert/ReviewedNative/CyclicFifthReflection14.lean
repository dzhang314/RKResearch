module

public import RKCert.ReviewedNative.MixedReflectedOrder
public import RKCert.ReviewedNative.ReflectedWordFlagExact
public import RKCert.ReviewedNative.RootedWordFirstPure
public import RKCert.ReviewedNative.Chronological.DIRKWordEarlyCount

import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.DIRKOrderSix
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The width-twenty application to the two cyclic fifths

The actual high-column rank is paid by the original-tableau complementary
five-clock cut. The sixth seam uses the real zero first row and does not
assume a rank of the full reflected numerical flags.
-/

namespace RKResearch.Certified.Graded.MixedLow

open RKResearch Reverse Module Polynomial
open scoped Matrix

variable {K : Type*} [Field K] {A : Matrix (Fin 20) (Fin 20) K} {b : Fin 20 → K}

private theorem clockPowers_independent_of_reads {ι : Type*} {m : ℕ} {x d : ι → K}
    (positive : 0 < m) (pick : Fin m → ι) (distinct : Function.Injective (x ∘ pick))
    (live : ∀ i, d (pick i) ≠ 0) :
    LinearIndependent K (fun j : Fin m => x^j.val * d) := by
  classical
  rw [linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero]
  intro a h
  let P := ofFn m a
  have eval (i : Fin m) : P.eval (x (pick i)) = 0 := by
    have atRow := congrFun h (pick i)
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, ←mul_assoc, ←Finset.sum_mul] at atRow
    have pure := (mul_eq_zero.mp atRow).resolve_right (live i)
    simpa only [P,ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial] using pure
  have P0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P distinct eval
    (by simpa only [Fintype.card_fin] using ofFn_natDegree_lt positive a)
  funext j
  simpa only [P,ofFn_coeff_eq_val_of_lt a j.isLt, coeff_zero, Pi.zero_apply] using
    congrArg (fun q : K[X] => q.coeff j.val) P0

private theorem cyclicHull_eq_of_small_rank {ι : Type*} [Fintype ι]
    {F : ℕ → Submodule K (ι → K)} {c d : ι → K}
    (mono : Monotone F) (advance : ∀ k, F k ≤ (F (k+1)).comap (diag c))
    (seed : d ∈ F 3) (cap : ∀ n ≤ 2, finrank K (F (3+n)) ≤ n+1)
    (indep : LinearIndependent K (fun j : Fin 3 => c^j.val * d))
    {n : ℕ} (hn : n ≤ 2) :
    (Fintype.linearCombination K (fun j : Fin (n+1) => c^j.val * d)).range = F (3+n) := by
  have pow (k : ℕ) : c^k * d ∈ F (3+k) := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact advance (3+k) ih
  have inj : Function.Injective (Fintype.linearCombination K (fun j : Fin (n+1) => c^j.val * d)) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp
      (indep.comp (Fin.castLE (by omega : n+1 ≤ 3)) (Fin.castLE_injective (by omega)))
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    rw [Fintype.linearCombination_apply]
    apply (F (3+n)).sum_mem
    intro i _
    exact (F (3+n)).smul_mem _ (mono (by have := i.isLt; omega) (pow i.val))
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
    exact cap n hn

private theorem forward_word_pure_le_rooted (j : ℕ) :
    acWordZeroSpace A j ≤ zeroSpace A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,_,_,e,paid,rfl⟩
  exact normDiff_mem A t u e paid

private theorem forward_word_columns_le_rooted (j : ℕ) :
    acWordSpace A j ≤ treeSpace A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,_,paid,rfl⟩
  exact Φ_mem_treeSpace A t paid

private theorem widthTwenty_cyclicFifth_lowFlags_from_wordSevenRank
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (front5 : finrank K (acWordZeroSpace A 5) = 3)
    (rear5 : finrank K (reverseWordDefect A b 5) = 3)
    (high : 15 ≤ finrank K (acWordSpace A 7) → 19 ≤ finrank K (treeSpace A 10))
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    LowFlags A b 14 6 := by
  have ho' : HasACWordOrder 14 A b := fun t _ => ho t
  have lower (i j : Fin 20) (lt : i.val < j.val+0) : A i j = 0 := tri lt
  have step (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 3) :=
    ho'.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=n)
      (by decide) lower (by decide) (by decide) (by decide) (by omega) (Or.inl (by omega))
  obtain ⟨f2,r2⟩ := step 1 (by decide) (by decide)
  obtain ⟨f3,r3⟩ := step 2 (by decide) (by decide)
  obtain ⟨f4,r4⟩ := step 3 (by decide) (by decide)
  simp only [Nat.reduceAdd] at f2 r2 f3 r3 f4 r4
  change finrank K (primitiveBack A b 4) = 3 at rear5
  have ff2 : finrank K (acWordZeroSpace A 2) = 0 := by omega
  have rr2 : finrank K (primitiveBack A b 1) = 0 := by omega
  have ff3 : finrank K (acWordZeroSpace A 3) = 1 := by omega
  have rr3 : finrank K (primitiveBack A b 2) = 1 := by omega
  have ff4 : finrank K (acWordZeroSpace A 4) = 2 := by omega
  have rr4 : finrank K (primitiveBack A b 3) = 2 := by omega
  let T := normalizedReflection A b
  have align := (dirk_primitiveBack_one_zero rr2).1
  have fQuiet := Submodule.finrank_eq_zero.mp ff2
  have rQuiet : acWordZeroSpace T 2 = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_normalizedReflection_acWordZeroSpace_eq ho live align 2 (by decide)]
    exact rr2
  have first : ∀ j, A 0 j = 0 := by
    have z := monomialStageDefect_mem_acWordZeroSpace A 1
    rw [fQuiet, Submodule.mem_bot] at z
    exact dirk_first_row_of_zero_quadratic tri (congrFun z 0)
  obtain ⟨⟨g6,g7⟩,⟨h6,_⟩⟩ :=
    Chronological.dirk_word_grade_three_to_six_and_seven_gains tri ho' (by decide)
  change finrank K (acWordZeroSpace A 3)+4 ≤ finrank K (acWordZeroSpace A 6) at g6
  change finrank K (acWordZeroSpace A 3)+6 ≤ finrank K (acWordZeroSpace A 7) at g7
  change finrank K (primitiveBack A b 2)+4 ≤ finrank K (primitiveBack A b 5) at h6
  have clockAndF7 : finrank K ↥((coeffEval A 7).range ⊔ acWordZeroSpace A 7) =
      8+finrank K (acWordZeroSpace A 7) :=
    finrank_range_sup_eq_of_separation _ _
      (coeff_separated_acWord_zero_row ho' first (d:=7) (j:=7) (by decide) (by decide))
  have dimWord7 : 15 ≤ finrank K (acWordSpace A 7) := by
    have dim := Submodule.finrank_mono (acWordMidpoint_le_wordSpace A (q:=7) (j:=7) le_rfl)
    omega
  have dim7 := dimWord7.trans (Submodule.finrank_mono (forward_word_columns_le_rooted (A:=A) 7))
  have gradeTen := high dimWord7
  have cap6 := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at cap6
  have rev6 : finrank K (primitiveBack A b 5) ≤ finrank K (annih (treeSpace A 7)) :=
    Submodule.finrank_mono (primitiveBack_annih ho 7 5 (by decide))
  have r6exact : finrank K (reverseWordDefect A b 6) = 5 := by
    change finrank K (primitiveBack A b 5) = 5
    omega
  have g6rooted := Submodule.finrank_mono (forward_word_pure_le_rooted (A:=A) 6)
  have six : zeroSpace A 6 = acWordZeroSpace T 6 :=
    zeroSpace_eq_normalizedReflection_acWordZeroSpace_of_cut ho live align (k:=7)
      (by decide) (by omega) (by omega)
  have g3rooted := Submodule.finrank_mono (forward_word_pure_le_rooted (A:=A) 3)
  have r3exact : finrank K (reverseWordDefect A b 3) = 1 := rr3
  have three : zeroSpace A 3 = acWordZeroSpace T 3 :=
    zeroSpace_eq_normalizedReflection_acWordZeroSpace_of_cut ho live align (k:=10)
      (by decide) (by omega) (by omega)
  have ca : ∀ n ≤ 2, finrank K (acWordZeroSpace A (3+n)) ≤ n+1 := by
    intro n hn
    have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases e with rfl | rfl | rfl
    · exact ff3.le
    · exact ff4.le
    · exact front5.le
  have cr : ∀ n ≤ 2, finrank K (acWordZeroSpace T (3+n)) ≤ n+1 := by
    intro n hn
    rw [finrank_normalizedReflection_acWordZeroSpace_eq ho live align (3+n) (by omega)]
    have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases e with rfl | rfl | rfl
    · exact rr3.le
    · exact rr4.le
    · exact rear5.le
  have changeClock : nodes A = 1 - nodes T := by
    rw [show nodes T = 1 - nodes A from normalizedReflection_nodes A b live align, sub_sub_cancel]
  have advanceT (n : ℕ) : acWordZeroSpace T n ≤ (acWordZeroSpace T (n+1)).comap (diag (nodes A)) := by
    intro v hv
    have e : diag (nodes A) v = v - diag (nodes T) v := by
      funext i
      rw [changeClock]
      simp [sub_mul]
    change diag (nodes A) v ∈ acWordZeroSpace T (n+1)
    rw [e]
    exact (acWordZeroSpace T (n+1)).sub_mem (acWordZeroSpace_mono T (Nat.le_succ _) hv)
      (diag_acWordZeroSpace T n hv)
  let d := monomialStageDefect A 2
  have ind : LinearIndependent K (fun j : Fin 3 => nodes A ^ j.val * d) :=
    clockPowers_independent_of_reads (by decide) pick different cubicReads
  have fw (n : ℕ) (hn : n ≤ 2) :=
    cyclicHull_eq_of_small_rank (fun _ _ le => acWordZeroSpace_mono A le)
      (diag_acWordZeroSpace A) (monomialStageDefect_mem_acWordZeroSpace A 2) ca ind hn
  have bw (n : ℕ) (hn : n ≤ 2) :=
    cyclicHull_eq_of_small_rank (fun _ _ le => acWordZeroSpace_mono T le)
      advanceT (three ▸ monomialStageDefect_mem A 2) cr ind hn
  refine LowFlags.of_pure_agreement ho live align (by decide) ?_
  intro j hj
  by_cases j6 : j = 6
  · exact j6 ▸ six
  rw [zeroSpace_eq_acWordZeroSpace_before_double ho (r:=3) fQuiet (by omega) (by omega)]
  by_cases small : j ≤ 2
  · rw [le_antisymm ((acWordZeroSpace_mono A small).trans fQuiet.le) bot_le,
        le_antisymm ((acWordZeroSpace_mono T small).trans rQuiet.le) bot_le]
  · let n := j-3
    have hn : n ≤ 2 := by dsimp [n]; omega
    rw [show j = 3+n by dsimp [n]; omega, ← fw n hn, ← bw n hn]

/-- Width-twenty cyclic application using a separately provided grade-ten
rank. This interface is useful even when the complementary cut is not
part of the available rank library. -/
theorem widthTwenty_cyclicFifth_lowFlags_of_gradeTen
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (front5 : finrank K (acWordZeroSpace A 5) = 3)
    (rear5 : finrank K (reverseWordDefect A b 5) = 3)
    (gradeTen : 19 ≤ finrank K (treeSpace A 10))
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    LowFlags A b 14 6 :=
  widthTwenty_cyclicFifth_lowFlags_from_wordSevenRank ho tri live front5 rear5
    (fun _ => gradeTen) pick different cubicReads

/-- The conditional checked client reflects the ordinary order-fourteen
DIRK method in its reversed physical order. -/
theorem widthTwenty_cyclicFifth_reflectedDirk_of_gradeTen
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (front5 : finrank K (acWordZeroSpace A 5) = 3)
    (rear5 : finrank K (reverseWordDefect A b 5) = 3)
    (gradeTen : 19 ≤ finrank K (treeSpace A 10))
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder 14 ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) :=
  reversed_normalizedReflection_dirk
    (widthTwenty_cyclicFifth_lowFlags_of_gradeTen ho tri live front5 rear5 gradeTen pick different cubicReads) tri


/-- The original-tableau five-clock gain pays the high rank. The only
cycle assumptions are the two fifth ranks and the three literal nonzero
cubic reads at distinct actual clocks. -/
theorem widthTwenty_cyclicFifth_lowFlags
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (front5 : finrank K (acWordZeroSpace A 5) = 3)
    (rear5 : finrank K (reverseWordDefect A b 5) = 3)
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    LowFlags A b 14 6 := by
  refine widthTwenty_cyclicFifth_lowFlags_from_wordSevenRank ho tri live front5 rear5
    (fun dim7 => ?_) pick different cubicReads
  have ho' : HasACWordOrder 14 A b := fun t _ => ho t
  have gain := Chronological.word_complementary_grade_three_to_six_gain tri ho' (by decide)
  change finrank K (annih (acWordSpace A 10))+4 ≤ finrank K (annih (acWordSpace A 7)) at gain
  have a7 := finrank_annih (acWordSpace A 7)
  have a10 := finrank_annih (acWordSpace A 10)
  simp only [Fintype.card_fin] at a7 a10
  have inc := Submodule.finrank_mono (forward_word_columns_le_rooted (A:=A) 10)
  omega

/-- Ordinary order fourteen of the actual reversed reflected DIRK
tableau in the live width-twenty cyclic-fifth case. -/
theorem widthTwenty_cyclicFifth_reflectedDirk
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (front5 : finrank K (acWordZeroSpace A 5) = 3)
    (rear5 : finrank K (reverseWordDefect A b 5) = 3)
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder 14 ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) :=
  reversed_normalizedReflection_dirk
    (widthTwenty_cyclicFifth_lowFlags ho tri live front5 rear5 pick different cubicReads) tri

end RKResearch.Certified.Graded.MixedLow
