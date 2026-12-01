module
public import ERKNativeClockBlockLinearReads
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
variable {K : Type*} [Field K] {s : ℕ}
variable {c w : Fin s → K} {U : Submodule K (Fin s → K)} {a : K} {n : ℕ}

/-- A paid scalar read is either genuinely zero or the same
literal feature was already clearable on the prefix. -/
theorem blockMatch_scaled_read_iff_zero_or_match {v : Fin s → K} {t : K} :
    blockMatch c (t • v) U a n ↔ t=0 ∨ blockMatch c v U a n := by
  by_cases z : t=0
  · subst t
    simp only [zero_smul,true_or]
    exact iff_true_intro blockMatch_zero_read
  · rw [blockMatch_nonzero_smul_read z]
    exact (or_iff_right z).symm

/-- Exact block numerator. No gauge of the actual head vector
is needed. The same identity applies to unequal raw peers. -/
theorem blockMatch_two_read_eliminate_head {f p u q : K} (q0 : q ≠ 0)
    (rel : blockMatch c (u • (1:Fin s → K)-q • w) U a n) :
    blockMatch c (f • (1:Fin s → K)+p • w) U a n ↔
      q*f+u*p=0 ∨ blockMatch c 1 U a n := by
  let F := f • (1:Fin s → K)+p • w
  let R := u • (1:Fin s → K)-q • w
  have vec : q • F+p • R=(q*f+u*p) • (1:Fin s → K) := by
    funext i
    simp only [F,R,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  refine ⟨fun old=>?_,fun new=>?_⟩
  · have paid := blockMatch_add_read (blockMatch_smul_read q old) (blockMatch_smul_read p rel)
    change blockMatch c (q • F+p • R) U a n at paid
    rw [vec] at paid
    exact blockMatch_scaled_read_iff_zero_or_match.mp paid
  · have sum : blockMatch c (q • F+p • R) U a n := by
      rw [vec]
      exact blockMatch_scaled_read_iff_zero_or_match.mpr new
    have paid := blockMatch_sub_read sum (blockMatch_smul_read p rel)
    change blockMatch c ((q • F+p • R)-p • R) U a n at paid
    rw [add_sub_cancel_right] at paid
    exact (blockMatch_nonzero_smul_read q0).mp paid

/-- At an actual foreign pole the constant read clears but
an observable head is still tested. Its coefficient vanishes
exactly when the mixed input can be cleared. -/
theorem blockMatch_two_read_at_clear_constant {f p : K}
    (h : blockMatch c 1 U a n) :
    blockMatch c (f • (1:Fin s → K)+p • w) U a n ↔
      p=0 ∨ blockMatch c w U a n := by
  have old := blockMatch_smul_read f h
  refine ⟨fun m=>?_,fun m=>blockMatch_add_read old (blockMatch_scaled_read_iff_zero_or_match.mpr m)⟩
  have paid := blockMatch_sub_read m old
  rw [add_comm (f • (1:Fin s → K)),add_sub_cancel_right] at paid
  exact blockMatch_scaled_read_iff_zero_or_match.mp paid

#print axioms blockMatch_two_read_eliminate_head
#print axioms blockMatch_two_read_at_clear_constant
end RKCert.Endpoint
end
