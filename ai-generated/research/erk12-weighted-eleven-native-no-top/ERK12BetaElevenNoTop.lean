module
public import ERK12BetaElevenReverseFrame
public import ERK12BetaElevenLateTap
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeLate

@[expose] public section

/-! # Weighted budget-five penultimate computation, zero top tap -/
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/- The following chronology is the original physical six-row suffix
argument from ERK11BudgetFiveNativeLate. Its private transfer lemmas
use structural strictness alone, not ordinary exactness. -/
private theorem late_zero_at {v : Fin 16 → K} (a : LateSix v) (i : Fin 10) :
    v (Fin.castAdd 6 i)=0 := congrFun a i

private theorem suffix_strict {A : Matrix (Fin 16) (Fin 16) K}
    (ha : ∀ i j,i≤j→A i j=0) : ∀ i j,i≤j→suffixMatrix A i j=0 := by
  intro i j le
  apply ha
  change 10+i.val≤10+j.val
  omega

private theorem late_mat {A : Matrix (Fin 16) (Fin 16) K}
    (ha : ∀ i j,i≤j→A i j=0) {v : Fin 16 → K} (h : LateSix v) : LateSix (mat A v) := by
  change prefixRestrict cutTen (A *ᵥ v)=0
  rw [←prefix_mulVec ha cutTen, h, Matrix.mulVec_zero]

private theorem late_mat_tail {A : Matrix (Fin 16) (Fin 16) K} {v : Fin 16 → K}
    (h : LateSix v) : suffix (mat A v)=suffixMatrix A *ᵥ suffix v := by
  ext i
  change (∑ j : Fin 16,A (Fin.natAdd 10 i) j * v j) =
    ∑ j : Fin 6,A (Fin.natAdd 10 i) (Fin.natAdd 10 j) * v (Fin.natAdd 10 j)
  rw [Fin.sum_univ_add (a:=10) (b:=6)]
  have z : (∑ j : Fin 10,A (Fin.natAdd 10 i) (Fin.castAdd 6 j)*v (Fin.castAdd 6 j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [late_zero_at h j,mul_zero]
  rw [z,zero_add]

private theorem late_pow {A : Matrix (Fin 16) (Fin 16) K}
    (ha : ∀ i j,i≤j→A i j=0) {v : Fin 16 → K} (h : LateSix v) (q : ℕ) :
    LateSix ((mat A ^ q) v) ∧ suffix ((mat A ^ q) v)=run (suffixMatrix A) q (suffix v) := by
  induction q with
  | zero =>
    rw [pow_zero]
    exact ⟨h,rfl⟩
  | succ q ih =>
    rw [pow_succ']
    change LateSix (mat A ((mat A^q) v)) ∧ _
    refine ⟨late_mat ha ih.1,?_⟩
    change suffix (mat A ((mat A ^ q) v))=lowerStep (suffixMatrix A) (run (suffixMatrix A) q (suffix v))
    rw [late_mat_tail ih.1,ih.2,lowerStep_mulVec _ (suffix_strict ha)]

private theorem late_diag (c : Fin 16 → K) {v : Fin 16 → K} (h : LateSix v) :
    LateSix (diag c v) := by
  ext i
  change c (Fin.castAdd 6 i)*v (Fin.castAdd 6 i)=0
  exact by rw [late_zero_at h i,mul_zero]

private theorem tap_word {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (h : LateSix v) (q : ℕ) :
    tap A b q v = wordTap (suffixMatrix A) (suffix b) q (suffix v) := by
  change (∑ i : Fin 16, b i * ((mat A ^ q) v) i) = _
  rw [Fin.sum_univ_add (a:=10) (b:=6)]
  have l := late_pow ha h q
  have z : (∑ j : Fin 10,b (Fin.castAdd 6 j)*((mat A^q) v) (Fin.castAdd 6 j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [late_zero_at l.1 j,mul_zero]
  rw [z,zero_add]
  change (∑ j : Fin 6,suffix b j*suffix ((mat A ^ q) v) j)=_
  rw [l.2]
  rfl

private theorem tap_word_clock {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (h : LateSix v) (j k : ℕ) :
    tap A b k (diag (reflectedClock A) ((mat A ^ j) v)) =
      wordClock (suffixMatrix A) (suffix b) (suffix v) (suffix (reflectedClock A)) j k := by
  have l := late_pow ha h j
  rw [tap_word ha (late_diag _ l.1) k]
  have c : suffix (diag (reflectedClock A) ((mat A ^ j) v)) =
      fun i=>suffix (reflectedClock A) i * run (suffixMatrix A) j (suffix v) i := by
    ext i
    exact congrArg (fun x => suffix (reflectedClock A) i * x i) l.2
  rw [c]
  rfl

private theorem pow_tree {A : Matrix (Fin 16) (Fin 16) K} {v : Fin 16 → K}
    (g j : ℕ) (hv : v∈treeSpace A g) : (mat A ^ j) v∈treeSpace A (g+j) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ']
    change mat A ((mat A ^ j) v)∈treeSpace A (g+j+1)
    exact mat_treeSpace A (g+j) ih

private theorem tap_pow {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (q j : ℕ) : tap A b q ((mat A ^ j) v)=tap A b (q+j) v := by
  simp only [tap, LinearMap.comp_apply, pow_add]
  rfl

/-- Arbitrary input shift: the exact zero-top path argument on the
literal six-row suffix, with weighted read factors m+k+1. -/
theorem beta_fin16_penultimate_zero_of_top_zero
    {m r : ℕ} {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m r A b) (paid : 11≤r)
    (last : b (Fin.last 15)≠0)
    (hv : v∈treeSpace A 5) (late : LateSix v) (noTop : tap A b 5 v=0) : tap A b 4 v=0 := by
  let α := suffixMatrix A
  let β := suffix b
  let Y := suffix (reflectedClock A)
  have b5 : β 5≠0 := by
    have e : Fin.natAdd 10 (5:Fin 6)=Fin.last 15 := by decide
    change b (Fin.natAdd 10 (5:Fin 6)) ≠ 0
    rw [e]
    exact last
  rw [tap_word ha late 4]
  have top : wordTap α β 5 (suffix v)=0 := by rwa [←tap_word ha late 5]
  have hword (j k : ℕ) (fee : j+k+7≤11) :
      wordClock α β (suffix v) Y j k = ((m+k+1:ℕ):K)*tap A b (k+1+j) v := by
    have p := beta_tap_one_reflected_clock ho (k:=k) (j:=5+j) ((mat A ^ j) v)
      (pow_tree 5 j hv) (by omega)
    rw [tap_pow] at p
    rwa [tap_word_clock ha late] at p
  refine wordTap_penultimate_zero_of_top_zero α β (suffix v) Y
    (fun a => ((m+(3-a.val)+1:ℕ):K)) b5 top ?_ ?_ ?_
  · intro a
    have aa := a.isLt
    rw [hword _ _ (by omega), show 4-a.val+1+a.val=5 by omega, noTop, mul_zero]
  · intro a
    have aa := a.isLt
    rw [hword _ _ (by omega), show 3-a.val+1+a.val=4 by omega, tap_word ha late 4]
  · intro a
    exact Nat.cast_ne_zero.mpr (by omega)

/-- On the actual shift-one, sixteen-row equality frame either the
fifth tap is visible on some true late column, or a true late column
already has one of its first three positive taps visible. -/
theorem beta_one_fin16_top_or_first_three
    {r : ℕ} {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K}
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r) :
    (∃ v∈treeSpace A 5,LateSix v ∧ tap A b 5 v≠0) ∨
      (∃ v∈treeSpace A 5,LateSix v ∧ ∃ k : Fin 3,tap A b (k.val+1) v≠0) := by
  classical
  by_cases top : ∃ v∈treeSpace A 5,LateSix v ∧ tap A b 5 v≠0
  · exact Or.inl top
  · right
    obtain ⟨v,hv,late,k,read⟩ := beta_one_eleven_earns_positive_late_tap (s:=15) ha ho paid cutTen
    have htop : tap A b 5 v=0 := by
      by_contra live
      exact top ⟨v,hv,late,live⟩
    have pen := beta_fin16_penultimate_zero_of_top_zero ha ho paid
      (beta_one_eleven_width_sixteen_frame ha ho paid).last.live hv late htop
    have k3 : k.val<3 := by
      by_contra! h
      by_cases k4 : k.val=3
      · exact read (by simpa only [k4] using pen)
      · have k5 : k.val=4 := by have :=k.isLt;omega
        exact read (by simpa only [k5] using htop)
    exact ⟨v,hv,late,⟨k.val,k3⟩,read⟩

#print axioms beta_fin16_penultimate_zero_of_top_zero
#print axioms beta_one_fin16_top_or_first_three

end
end RKResearch.Certified.Graded.WeightedNative
end
