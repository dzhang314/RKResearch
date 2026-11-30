module
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Causal filtration and the actual read of each one-row quotient -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The literal chronological initial zero coordinates, with zero-based
cut label `n`. In particular `LateAt s` is the zero stage vector. -/
def LateAt (n : ℕ) (v : Fin s → K) : Prop := ∀ i : Fin s, i.val < n → v i=0

namespace LateAt
variable {n k j : ℕ} {v w : Fin s → K}

theorem mono (h : LateAt n v) (le : k≤n) : LateAt k v :=
  fun i hi => h i (lt_of_lt_of_le hi le)

theorem add (h : LateAt n v) (hw : LateAt n w) : LateAt n (v+w) := by
  intro i hi
  simp only [Pi.add_apply,h i hi,hw i hi,add_zero]

theorem sub (h : LateAt n v) (hw : LateAt n w) : LateAt n (v-w) := by
  intro i hi
  simp only [Pi.sub_apply,h i hi,hw i hi,sub_zero]

theorem smul (h : LateAt n v) (c : K) : LateAt n (c•v) := by
  intro i hi
  simp only [Pi.smul_apply,smul_eq_mul,h i hi,mul_zero]

theorem next (h : LateAt n v) (hn : n<s) (zero : v ⟨n,hn⟩=0) : LateAt (n+1) v := by
  intro i hi
  have hi' : i.val < n ∨ i.val=n := by omega
  obtain lt|eq := hi'
  · exact h i lt
  · have eq' : i=⟨n,hn⟩ := Fin.ext eq
    rwa [eq']

theorem all_zero (h : LateAt n v) (le : s≤n) : v=0 := by
  ext i
  exact h i (i.isLt.trans_le le)

theorem mat (h : LateAt n v) (ha : ∀ i j,i≤j→A i j=0) : LateAt (n+1) (Graded.mat A v) := by
  intro i hi
  simp only [mat_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases ij : i≤j
  · simp only [ha i j ij,zero_mul]
  · have ij' : (j.val : ℕ) < i.val := by exact lt_of_not_ge ij
    simp only [h j (by omega),mul_zero]

theorem pow (h : LateAt n v) (ha : ∀ i j,i≤j→A i j=0) (q : ℕ) :
    LateAt (n+q) ((Graded.mat A ^ q) v) := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [pow_succ']
    exact ih.mat ha

theorem diag (h : LateAt n v) (y : Fin s → K) : LateAt n (Graded.diag y v) := by
  intro i hi
  simp only [diag_apply,h i hi,mul_zero]

theorem diag_sub_head (h : LateAt n v) (y : Fin s→K) (hn : n<s) :
    LateAt (n+1) (Graded.diag y v-y ⟨n,hn⟩•v) := by
  apply ((h.diag y).sub (h.smul _)).next hn
  simp only [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,sub_self]

theorem diag_sub_head_two (h : LateAt n v) (y : Fin s→K) (hn : n+1<s) :
    let u := y ⟨n,by omega⟩
    let w := y ⟨n+1,hn⟩
    LateAt (n+2) (Graded.diag y (Graded.diag y v)-(u+w)•Graded.diag y v+(u*w)•v) := by
  dsimp only
  let u := y ⟨n,by omega⟩
  let w := y ⟨n+1,hn⟩
  have a := h.diag_sub_head y (by omega : n<s)
  have c := a.diag_sub_head y hn
  convert c using 1
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,diag_apply,smul_eq_mul]
  ring

theorem diag_sub_head_equal (h : LateAt n v) (y : Fin s→K) (hn : n+1<s)
    (eq : y ⟨n,by omega⟩=y ⟨n+1,hn⟩) :
    LateAt (n+2) (Graded.diag y v-y ⟨n,by omega⟩•v) := by
  apply (h.diag_sub_head y (by omega)).next hn
  simp only [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,eq,sub_self]

theorem tap_zero (h : LateAt n v) (ha : ∀ i j,i≤j→A i j=0) (q : ℕ)
    (full : s≤n+q) : tap A b q v=0 := by
  change row b ((Graded.mat A^q) v)=0
  rw [(h.pow ha q).all_zero full,map_zero]

end LateAt

/-- True chronology, no reversal or skipped rows in the support. -/
theorem tap_then_pow (q j : ℕ) (v : Fin s → K) :
    tap A b q ((mat A ^ j) v)=tap A b (q+j) v := by
  simp only [tap,LinearMap.comp_apply,pow_add]
  rfl

/-- Nonzero terminal read injects into each one-dimensional literal
chronological quotient. This is an exact quotient on the actual stage
vectors; no independence assumption is made about the full tableau. -/
theorem lateAt_promote_from_tap {n L j : ℕ} {v w : Fin s → K}
    (ha : ∀ i j,i≤j→A i j=0) (hn : n+L+1=s) (h : LateAt n v)
    (live : tap A b L v≠0) (small : j≤L)
    (hw : LateAt (n+j) w) (zero : tap A b (L-j) w=0) : LateAt (n+j+1) w := by
  let η := (mat A ^ j) v
  have ηLate : LateAt (n+j) η := h.pow ha j
  have a : n+j<s := by omega
  let i : Fin s := ⟨n+j,a⟩
  have r : tap A b (L-j) η=tap A b L v := by
    rw [show η=(mat A^j) v from rfl,tap_then_pow,show L-j+j=L by omega]
  have piv : η i≠0 := by
    intro bad
    have z := (ηLate.next a bad).tap_zero (b:=b) ha (L-j) (by omega)
    exact live (r.symm.trans z)
  let f := w i/η i
  have nw : LateAt (n+j+1) (w-f•η) := by
    apply (hw.sub (ηLate.smul f)).next a
    change w i-f*η i=0
    rw [show f*η i=w i from div_mul_cancel₀ _ piv,sub_self]
  have z := nw.tap_zero (b:=b) ha (L-j) (by omega)
  rw [map_sub,map_smul,smul_eq_mul,zero,r,zero_sub,neg_eq_zero] at z
  have zf : f=0 := (mul_eq_zero.mp z).resolve_right live
  rw [zf,zero_smul,sub_zero] at nw
  exact nw

/-- Actual rooted grades of the successive cyclic columns. -/
theorem pow_mem_tree {v : Fin s → K} (g j : ℕ) (hv : v∈treeSpace A g) :
    (mat A^j) v∈treeSpace A (g+j) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ']
    change mat A ((mat A^j) v)∈treeSpace A (g+j+1)
    exact mat_treeSpace A (g+j) ih

end
end RKResearch.Certified.Graded.ERK11BudgetFive
