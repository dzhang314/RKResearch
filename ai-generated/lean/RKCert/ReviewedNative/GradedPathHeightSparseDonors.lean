module

public import RKCert.ReviewedNative.GradedPathHeightForwardProfile
public import RKCert.ReviewedNative.GradedPathHeightWindows
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Coordinate readout at the level immediately beyond a singleton.
The receiver need not be alone. The original tap is nonzero when a path
really arrives at this height; no aggregate path sum is inverted. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : Matrix I I K} {b : I→K} {H : ℕ} (D : Profile N b H)

omit [Fintype I] [DecidableEq I] in
theorem arrival_level {k : ℕ} {i : I} (act : D.active i) (walk : Arrives N k i) : k≤D.level i := by
  induction k generalizing i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨j,tap,earlier⟩:=walk
    obtain ⟨aj,lt⟩:=D.raises i j act tap
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih aj earlier) lt)

omit [Fintype I] [DecidableEq I] in
theorem previous_tap {k : ℕ} {j i : I} (one : D.Alone k j) (act : D.active i)
    (lev : D.level i=k+1) (walk : Arrives N (k+1) i) : N i j≠0 := by
  obtain ⟨m,tap,arr⟩:=walk
  obtain ⟨am,lt⟩:=D.raises i m act tap
  have lo:=D.arrival_level am arr
  rw [one.2.2 m am (by omega)] at tap
  exact tap

omit [DecidableEq I] in
theorem next_site_read {k : ℕ} {j i : I} (one : D.Alone k j) (act : D.active i)
    (lev : D.level i=k+1) {v : I→K} (cut : D.Col k v) : (N *ᵥ v) i=N i j*v j := by
  classical
  change (∑ m,N i m*v m)=_
  apply Finset.sum_eq_single j
  · intro m _ notj
    by_contra live
    have tap : N i m≠0:=fun z=>live (by rw [z,zero_mul])
    have non : v m≠0:=fun z=>live (by rw [z,mul_zero])
    obtain ⟨am,lt⟩:=D.raises i m act tap
    have lo:=cut m am non
    exact notj (one.2.2 m am (by omega))
  · simp

omit [DecidableEq I] in
theorem singleton_first_shift {z j : I} (source : D.Alone 0 z) (aj : D.active j)
    (lev : D.level j=1) (arr : Arrives N 1 j) : (N *ᵥ (1:I→K)) j≠0 := by
  have read:=D.next_site_read source aj lev (D.all_col (1:I→K))
  simp only [Pi.one_apply,mul_one] at read
  exact read.trans_ne (D.previous_tap source aj lev arr)

theorem next_clock_is_twice {j i : I} (one : D.Alone 1 j) (act : D.active i)
    (lev : D.level i=2) (arr : Arrives N 2 i) {u : I→K} (cut : D.Col 1 u) (early : u j≠0)
    (law : 2*(N *ᵥ u^2) i=(N *ᵥ (N *ᵥ u)) i+u i*(N *ᵥ u) i) : u i=2*u j := by
  have feed:=D.previous_tap one act lev arr
  have more : D.Col 2 (N *ᵥ u):=by simpa only [pow_one] using D.col_power cut 1
  have dead : (N *ᵥ u) j=0:=by
    by_contra nz
    have lo:=more j one.1 nz
    have eq:=one.2.1
    omega
  have square : D.Col 1 (u^2):=by
    intro m am nz
    apply cut m am
    intro z
    exact nz (by simp [z,Pi.pow_apply])
  have again : D.Col 1 (N *ᵥ u):=fun m am nz=>le_trans (by decide : 1≤2) (more m am nz)
  rw [D.next_site_read one act lev square,D.next_site_read one act lev again,
    D.next_site_read one act lev cut,dead,mul_zero,zero_add,Pi.pow_apply] at law
  apply (mul_right_cancel₀ (mul_ne_zero feed early))
  linear_combination -law

end RKResearch.Certified.GradedPathHeight.Profile
