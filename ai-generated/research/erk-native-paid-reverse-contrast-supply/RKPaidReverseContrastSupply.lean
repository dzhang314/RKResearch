module

public import RKPaidReversePhysicalPort
public import RKPaidPrimitiveMomentDetection

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! A nonzero fitted polynomial forces an actual residual port outside
every small forbidden set of numerical clocks. No pooled weight is
assumed nonzero and no ordered-field hypothesis enters. -/

namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Polynomial Module RKCert.Endpoint NativeMoments
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The signed quadratic seed contributes no scalar mass at its paid
polynomial grade, by testing its actual annihilator against one. -/
theorem paid_quadratic_seed_scalar_mass (ho : HasOrder p A b) (P : K[X])
    (pay : P.natDegree+3 ≤ p) :
    (∑ i, weightedEval (reflectedClock A) (quadraticSeed A b) P i)=0 := by
  have h := mem_annih.mp (quadratic_seed_polynomial_annih_paid (m:=0) ho P (by omega))
    _ (one_mem_treeSpace A 0)
  simpa only [row_apply, dotProduct, Pi.one_apply, mul_one] using h

/-- The scalar mass of the signed physical contrast is its genuine
unit primitive against the multiplier. -/
theorem paid_reverse_contrast_moment (ho : HasOrder p A b) (Q P R : K[X])
    (qpay : Q.natDegree+R.natDegree+2 ≤ p) (ppay : P.natDegree+R.natDegree+3 ≤ p) :
    (∑ i,weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R i)=
      (primitive (R*(X*Q))).eval 1 := by
  have pd : (R*P).natDegree+3 ≤ p := by
    have h := natDegree_mul_le (p:=R) (q:=P)
    omega
  have qd : (R*(X*Q)).natDegree+1 ≤ p := by
    have h := natDegree_mul_le (p:=R) (q:=X*Q)
    have j := natDegree_mul_le (p:=X) (q:=Q)
    rw [natDegree_X] at j
    omega
  rw [paidReverseContrast_weighted]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, reflected_polynomial_mass ho _ qd,
    paid_quadratic_seed_scalar_mass ho _ pd, sub_zero]

/-- If every nonzero original contrast coordinate used one of the
forbidden clocks, the nodal hull of those clocks would give a nonzero
polynomial annihilated by its full (paid) Cauchy moment tests. -/
theorem paid_reverse_contrast_escapes (ho : HasOrder p A b) (Q P : K[X])
    (qn : Q≠0) (S : Finset K)
    (qpay : 2*(Q.natDegree+S.card)+2 ≤ p)
    (ppay : Q.natDegree+P.natDegree+2*S.card+3 ≤ p) :
    ∃ i, paidReverseContrast A b Q P i≠0 ∧ reflectedClock A i∉S := by
  classical
  by_contra! onlySite
  let N : K[X] := nodalHull S
  let H : K[X] := N*Q
  let n := Q.natDegree+S.card
  have nd : N.natDegree=S.card := natDegree_nodalHull S
  have hd : H.natDegree ≤ n := by
    have h := natDegree_mul_le (p:=N) (q:=Q)
    dsimp only [H,n]
    omega
  have tst (i : Fin (n+1)) : (primitive (X^i.val*(X*H))).eval 1=0 := by
    let R : K[X] := X^i.val*N
    have rd : R.natDegree ≤ i.val+S.card := by
      have h := natDegree_mul_le (p:=(X:K[X])^i.val) (q:=N)
      rw [natDegree_X_pow, nd] at h
      exact h
    have z : (∑ k,weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R k)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [weightedEval_apply]
      by_cases dead : paidReverseContrast A b Q P k=0
      · rw [dead,mul_zero]
      · have root : N.eval (reflectedClock A k)=0 := nodalHull_eval_of_mem (onlySite k dead)
        simp only [R, eval_mul, root, mul_zero, zero_mul]
    have hi := i.isLt
    dsimp only [n] at hi
    have e := paid_reverse_contrast_moment ho Q P R (by omega) (by omega)
    rw [z] at e
    rw [show X^i.val*(X*H)=R*(X*Q) by dsimp only [H,R]; ring]
    exact e.symm
  exact (mul_ne_zero (monic_nodalHull S).ne_zero qn) (x_moments_detect_paid ho hd qpay tst)

/-- The special case needed by the two-stop physical chronological port.
The two clocks are genuinely distinct although the tableau need not be. -/
theorem paid_reverse_contrast_many (ho : HasOrder p A b) (Q P : K[X]) (qn : Q≠0)
    (qpay : 2*Q.natDegree+4 ≤ p) (ppay : Q.natDegree+P.natDegree+5 ≤ p) :
    ∀ a : K, ∃ i, paidReverseContrast A b Q P i≠0 ∧ reflectedClock A i≠a := by
  classical
  intro a
  obtain ⟨i, hi, hx⟩ := paid_reverse_contrast_escapes ho Q P qn {a}
    (by simpa only [Finset.card_singleton] using (show 2*(Q.natDegree+1)+2 ≤ p by omega))
    (by simpa only [Finset.card_singleton] using (show Q.natDegree+P.natDegree+2*1+3 ≤ p by omega))
  exact ⟨i,hi,by simpa only [Finset.mem_singleton] using hx⟩

end
end RKResearch.Certified.Graded.Reverse.Thin
