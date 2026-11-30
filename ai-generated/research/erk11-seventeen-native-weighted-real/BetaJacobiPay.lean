
module

public import BetaIntegralBridge

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards Polynomial Finset FinalQuadratic
set_option maxRecDepth 12000
set_option maxHeartbeats 140000

noncomputable def jacobiQ : ℝ[X] := (X-C (v 3))*Gpoly

/-- Paid Jacobi orthogonality throughout the small shifted triangular window.
The multiplication by X in the induction remains of degree at most nine. -/
theorem jacobi_paid (m j : Nat) (hm:1≤m) (paid:m+j≤4) :
    betaPoly m 10 (X^j*jacobiQ)=0 := by
  induction m generalizing j with
  | zero=>omega
  | succ m ih=>
    by_cases hm0 : m=0
    · subst m
      rw [betaOne]
      exact Leak.leakageBeta j (by omega)
    have m1 : 1≤m := by omega
    have z0 := ih j m1 (by omega)
    have z1 := ih (j+1) m1 (by omega)
    have deg : (X^j*jacobiQ).natDegree < 9 := by
      have h := Leak.degree_Beta_le j
      change (X^j*jacobiQ).natDegree≤j+6 at h
      omega
    have hs := betaComplement m 9 (X^j*jacobiQ) deg
    change betaPoly m 10 (X^j*jacobiQ)-
      ((m+1:Nat):ℝ)*betaPoly (m+1) 10 (X^j*jacobiQ)=
      betaPoly m 10 (X*(X^j*jacobiQ)) at hs
    rw [show (X*(X^j*jacobiQ):ℝ[X])=X^(j+1)*jacobiQ by
      rw [pow_succ',mul_assoc],z0,z1,zero_sub] at hs
    have hn : ((m+1:Nat):ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp (neg_eq_zero.mp hs)).resolve_left hn

theorem splitLeakComplement (m : Nat) (hm:1≤m) (paid:m≤4) :
    (1-v 3)*v gmIds[m]! = ((m+1:Nat):ℝ)*v gmIds[m+1]! := by
  rw [leakageMass10 m (by omega),leakageMass10 (m+1) (by omega)]
  have dg : Gpoly.natDegree<9 := by have := Leak.degree_G; omega
  have J := jacobi_paid m 0 hm (by omega)
  rw [pow_zero,one_mul] at J
  have hs := betaComplement m 9 Gpoly dg
  change betaPoly m 10 Gpoly-((m+1:Nat):ℝ)*betaPoly (m+1) 10 Gpoly=
    betaPoly m 10 (X*Gpoly) at hs
  have e : X*Gpoly=jacobiQ+C (v 3)*Gpoly := by unfold jacobiQ; ring
  rw [e,map_add,J,zero_add,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul] at hs
  nlinarith only [hs]

/-- Coefficient model for a monomial over any paid finite cutoff. -/
theorem monomialBeta (m k n : Nat) (hk:k<n) :
    betaPoly m n (X^k)=Mpow m k := by
  rw [beta_apply,Finset.sum_eq_single k]
  · simp [coeff_X_pow]
  · intro j _ h
    simp [coeff_X_pow,h]
  · intro h
    exact False.elim (h (mem_range.mpr hk))

#print axioms jacobi_paid
#print axioms splitLeakComplement
end ERKPhysical.BetaTables

