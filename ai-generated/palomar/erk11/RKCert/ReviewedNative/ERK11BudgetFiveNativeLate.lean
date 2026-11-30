module
public import RKCert.ReviewedNative.ERK11BudgetFiveWords
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles

@[expose] public section

/-! # Genuine order-eleven evaluations on the literal six-row suffix -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def cutTen : 10≤16 := by decide
abbrev LateSix (v : Fin 16 → K) := prefixRestrict cutTen v=0
abbrev suffix (v : Fin 16 → K) : Fin 6 → K := fun i=>v (Fin.natAdd 10 i)
abbrev suffixMatrix (A : Matrix (Fin 16) (Fin 16) K) : Matrix (Fin 6) (Fin 6) K :=
  A.submatrix (Fin.natAdd 10) (Fin.natAdd 10)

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

/-- The no-top branch of the new order-eleven penultimate-tap gate,
from the full reviewed `HasOrder` on exactly sixteen physical stages. -/
theorem native_fin16_penultimate_zero_of_top_zero
    {A : Matrix (Fin 16) (Fin 16) K} {b v : Fin 16 → K}
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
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
      wordClock α β (suffix v) Y j k = ((k+1:ℕ):K)*tap A b (k+1+j) v := by
    have p := tap_one_reflected_clock ho (k:=k) (j:=5+j) ((mat A ^ j) v)
      (pow_tree 5 j hv) (by omega)
    rw [tap_pow] at p
    rwa [tap_word_clock ha late] at p
  refine wordTap_penultimate_zero_of_top_zero α β (suffix v) Y
    (fun a => ((3-a.val+1:ℕ):K)) b5 top ?_ ?_ ?_
  · intro a
    have aa := a.isLt
    rw [hword _ _ (by omega), show 4-a.val+1+a.val=5 by omega, noTop, mul_zero]
  · intro a
    have aa := a.isLt
    rw [hword _ _ (by omega), show 3-a.val+1+a.val=4 by omega, tap_word ha late 4]
  · intro a
    exact Nat.cast_ne_zero.mpr (by omega)

end
end RKResearch.Certified.Graded.ERK11BudgetFive
