module
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeVisible
public import RKCert.ReviewedNative.ERK11BudgetFiveWords
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles

@[expose] public section
namespace RKResearch.Certified.Graded.ERK11BudgetFive

open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {n p g : ℕ}
variable {A : Matrix (Fin (n+6)) (Fin (n+6)) K} {b v : Fin (n+6)→K}

/-- Literal last six rows, whose clocks are still read from A. -/
abbrev literalTailSix (n : ℕ) (x : Fin (n+6)→K) : Fin 6→K :=
  fun i=>x (Fin.natAdd n i)

abbrev literalTailSixMatrix (n : ℕ) (A : Matrix (Fin (n+6)) (Fin (n+6)) K) :
    Matrix (Fin 6) (Fin 6) K :=
  A.submatrix (Fin.natAdd n) (Fin.natAdd n)

private theorem literal_tail_six_strict (strict : ∀ i j,i≤j→A i j=0) :
    ∀ i j,i≤j→literalTailSixMatrix n A i j=0 := by
  intro i j le
  apply strict
  change n+i.val≤n+j.val
  exact Nat.add_le_add_left le _

private theorem literal_tail_six_step (late : LateAt n v) :
    literalTailSix n (mat A v)=literalTailSixMatrix n A *ᵥ literalTailSix n v := by
  funext i
  change (∑ j : Fin (n+6),A (Fin.natAdd n i) j*v j)=
    ∑ j : Fin 6,A (Fin.natAdd n i) (Fin.natAdd n j)*v (Fin.natAdd n j)
  rw [Fin.sum_univ_add (a:=n) (b:=6)]
  have z : (∑ j : Fin n,A (Fin.natAdd n i) (Fin.castAdd 6 j)*v (Fin.castAdd 6 j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [late _ j.isLt,mul_zero]
  rw [z,zero_add]

private theorem literal_tail_six_pow (strict : ∀ i j,i≤j→A i j=0)
    (late : LateAt n v) (q : ℕ) :
    LateAt n ((mat A^q) v) ∧
      literalTailSix n ((mat A^q) v)=run (literalTailSixMatrix n A) q (literalTailSix n v) := by
  induction q with
  | zero => exact ⟨by simpa only [pow_zero,one_apply_eq_self] using late,
      by simp only [pow_zero,one_apply_eq_self,run]⟩
  | succ q ih =>
    rw [pow_succ']
    change LateAt n (mat A ((mat A^q) v)) ∧ _
    refine ⟨fun i il=>ih.1.mat strict i (Nat.lt_succ_of_lt il),?_⟩
    change literalTailSix n (mat A ((mat A^q) v))=
      lowerStep (literalTailSixMatrix n A) (run (literalTailSixMatrix n A) q (literalTailSix n v))
    rw [literal_tail_six_step ih.1,ih.2,lowerStep_mulVec _ (literal_tail_six_strict strict)]

/-- All actual positive taps of a suffix-supported input are
exact on the six-row literal word slice. No shortened rooted
order or shortened scalar clock is used. -/
theorem literal_tail_six_tap (strict : ∀ i j,i≤j→A i j=0)
    (late : LateAt n v) (q : ℕ) :
    tap A b q v=wordTap (literalTailSixMatrix n A) (literalTailSix n b) q (literalTailSix n v) := by
  change (∑ i : Fin (n+6),b i*((mat A^q) v) i)=_
  rw [Fin.sum_univ_add (a:=n) (b:=6)]
  have paid := literal_tail_six_pow strict late q
  have z : (∑ j : Fin n,b (Fin.castAdd 6 j)*((mat A^q) v) (Fin.castAdd 6 j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [paid.1 _ j.isLt,mul_zero]
  rw [z,zero_add]
  change (∑ j : Fin 6,literalTailSix n b j*literalTailSix n ((mat A^q) v) j)=_
  rw [paid.2]
  rfl

theorem literal_tail_six_clocked_tap (strict : ∀ i j,i≤j→A i j=0)
    (late : LateAt n v) (j k : ℕ) :
    tap A b k (diag (reflectedClock A) ((mat A^j) v)) =
      wordClock (literalTailSixMatrix n A) (literalTailSix n b) (literalTailSix n v)
        (literalTailSix n (reflectedClock A)) j k := by
  have paid := literal_tail_six_pow strict late j
  have after : LateAt n (diag (reflectedClock A) ((mat A^j) v)) := by
    intro i il
    rw [diag_apply,paid.1 _ il,mul_zero]
  rw [literal_tail_six_tap strict after k]
  have coord : literalTailSix n (diag (reflectedClock A) ((mat A^j) v)) =
      fun i=>literalTailSix n (reflectedClock A) i *
        run (literalTailSixMatrix n A) j (literalTailSix n v) i := by
    funext i
    change literalTailSix n (reflectedClock A) i * literalTailSix n ((mat A^j) v) i=_
    rw [paid.2]
  rw [coord]
  rfl

private theorem literal_power_tree (grade : v∈treeSpace A g) (j : ℕ) :
    (mat A^j) v∈treeSpace A (g+j) := by
  induction j with
  | zero => simpa only [pow_zero,one_apply_eq_self,Nat.add_zero] using grade
  | succ j ih =>
    rw [pow_succ']
    exact mat_treeSpace A (g+j) ih

private theorem literal_tap_power (q j : ℕ) :
    tap A b q ((mat A^j) v)=tap A b (q+j) v := by
  simp only [tap,LinearMap.comp_apply,pow_add]
  rfl

/-- The missing-top budget-five gate for an actual physical
suffix of length six, not just a specific Fin 16 offset. -/
theorem actual_penultimate_zero_on_literal_six_of_noTop
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (paid : g+6≤p) (last : b (Fin.last (n+5))≠0)
    (grade : v∈treeSpace A g) (late : LateAt n v) (topZero : tap A b 5 v=0) :
    tap A b 4 v=0 := by
  let α := literalTailSixMatrix n A
  let β := literalTailSix n b
  let Y := literalTailSix n (reflectedClock A)
  have b5 : β 5≠0 := by
    change b (Fin.natAdd n (5:Fin 6))≠0
    rw [show Fin.natAdd n (5:Fin 6)=Fin.last (n+5) from Fin.ext rfl]
    exact last
  rw [literal_tail_six_tap strict late 4]
  have top : wordTap α β 5 (literalTailSix n v)=0 := by
    rwa [←literal_tail_six_tap strict late 5]
  have word (j k : ℕ) (budget : j+k≤4) :
      wordClock α β (literalTailSix n v) Y j k =
        ((k+1:ℕ):K)*tap A b (k+1+j) v := by
    have pay := tap_one_reflected_clock ho (k:=k) (j:=g+j) ((mat A^j) v)
      (literal_power_tree grade j) (by omega)
    rw [literal_tap_power] at pay
    rwa [literal_tail_six_clocked_tap strict late] at pay
  refine wordTap_penultimate_zero_of_top_zero α β (literalTailSix n v) Y
    (fun a => ((3-a.val+1:ℕ):K)) b5 top ?_ ?_ ?_
  · intro a
    have aa := a.isLt
    rw [word _ _ (by omega),show 4-a.val+1+a.val=5 by omega,topZero,mul_zero]
  · intro a
    have aa := a.isLt
    rw [word _ _ (by omega),show 3-a.val+1+a.val=4 by omega,literal_tail_six_tap strict late 4]
  · intro a
    exact Nat.cast_ne_zero.mpr (by omega)

/-- Full budget-five fourth-tap cutoff on any literal final six
slots, with only actual grade, ordinary payment and final weight. -/
theorem actual_penultimate_zero_on_literal_six
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (paid : g+6≤p) (last : b (Fin.last (n+5))≠0)
    (grade : v∈treeSpace A g) (late : LateAt n v) :
    tap A b 4 v=0 := by
  by_cases top : tap A b 5 v=0
  · exact actual_penultimate_zero_on_literal_six_of_noTop strict ho paid last grade late top
  · exact native_budget_five_visible_penultimate strict ho rfl paid grade late top

#print axioms literal_tail_six_tap
#print axioms literal_tail_six_clocked_tap
#print axioms actual_penultimate_zero_on_literal_six

end
end RKResearch.Certified.Graded.ERK11BudgetFive
end
