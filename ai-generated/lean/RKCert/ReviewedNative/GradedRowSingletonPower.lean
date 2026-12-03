module

public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open Words
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {N : Matrix I I K} {b : I→K} {H : ℕ}
variable (D : Profile N b H)

theorem singleton_row_value {a c n : ℕ} {w : I→K} {i j : I} (span : a+n=c)
    (src : D.Alone a i) (sink : D.Alone c j) (hw : D.Row c w) :
    bw N n w i=w j*(N^n) j i := by
  classical
  change (∑k,w k*(N^n) k i)=_
  apply Finset.sum_eq_single j
  · intro k _ ne
    by_contra live
    have v : w k≠0:=fun z=>live (by rw [z,zero_mul])
    have e : (N^n) k i≠0:=fun z=>live (by rw [z,mul_zero])
    obtain ⟨act,up⟩:=hw k v
    have down:=(D.power_support act e).2
    rw [src.2.1,span] at down
    exact ne (sink.2.2 k act (le_antisymm up down))
  · simp

theorem col_step {k : ℕ} {u v : I} (a : D.Alone k u) (z : D.Alone (k+1) v)
    {x : I→K} (hx : D.Col k x) (inlet : x u≠0) (tap : N v u≠0) : fw N 1 x v≠0 := by
  rw [fw,D.singleton_value (n:=1) rfl a z hx,pow_one]
  exact mul_ne_zero tap inlet

theorem row_step {k : ℕ} {u v : I} (a : D.Alone k u) (z : D.Alone (k+1) v)
    {w : I→K} (hw : D.Row (k+1) w) (outlet : w v≠0) (tap : N v u≠0) : bw N 1 w u≠0 := by
  rw [D.singleton_row_value rfl a z hw,pow_one]
  exact mul_ne_zero outlet tap

end RKResearch.Certified.GradedPathHeight.Profile
