module

public import RKCert.ReviewedNative.GradedSeparation
public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.Tactic.LinearCombination

import RKCert.ReviewedNative.ComplementaryMoments

public section

/-! # Clock coefficients anchored at two physical endpoints

An exact zero at the origin and at a physical node one permits one fewer
ordinary moment. The node-one value supplies the mass equation in
the same paid Cauchy kernel used for complementary moments.
There is no degree-specific rational matrix or arithmetic replay.
-/
namespace RKResearch.Certified.Graded.Reverse

open RKResearch

variable {K : Type*} [Field K]

/-- A paid Hilbert kernel with one extra equation supplied by the sum of
the actual coefficients instead of another moment. -/
theorem paid_sum_cauchy {ι : Type*} [Fintype ι] {A : Matrix ι ι K} {b : ι → K} {p n : ℕ}
    (ho : HasOrder p A b) (pay : 2*n+1≤p) (a : Fin (n+1) → K)
    (sum : (∑ j, a j)=0)
    (test : ∀ i : Fin n, (∑ j : Fin (n+1), a j / ((i.val+j.val+2:ℕ):K))=0) :
    a=0 := by
  refine Chronological.reflected_moments_zero_of_anchor (p:=p) (h:=n) (d:=1)
    (fun _ hn hp => (ho.natCast_isUnit hn hp).ne_zero) (by omega) a sum ?_
  intro i
  have shift (j : Fin (n+1)) : 1+i.val+j.val+1 = i.val+j.val+2 := by omega
  change (∑ j : Fin (n+1), a j / ((1+i.val+j.val+1:ℕ):K)) = 0
  simpa only [shift] using test i

/-- The zero first row and the nodal coordinate t at one separate
degree-(n+1) clocks from the genuine grade-j defects vanishing at t. -/
theorem coeff_separated_two_endpoints {s p n j : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : ∀ i k, i ≤ k → A i k=0) (ho : HasOrder p A b)
    (mom : 2*n+1≤p) (pay : n+j≤p) {t : Fin (s+1)} (one : nodes A t=1)
    (a : Fin (n+2) → K) (inF : coeffEval A (n+1) a∈zeroAt (zeroSpace A j) t) : a=0 := by
  obtain ⟨f,endZero⟩ := mem_zeroAt.mp inF
  have z0 := origin_zeroSpace ha j f
  change coeffEval A (n+1) a 0=0 at z0
  have a0 : a 0=0 := by rwa [coeffEval_origin ha] at z0
  have endpoint : (∑ i : Fin (n+2), a i)=0 := by
    rw [coeffEval_apply] at endZero
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,Pi.pow_apply,
      one,one_pow,mul_one] using endZero
  have sumTail : (∑ i : Fin (n+1), a i.succ)=0 := by
    rwa [Fin.sum_univ_succ,a0,zero_add] at endpoint
  have tests (i : Fin n) :
      (∑ k : Fin (n+1), a k.succ / ((i.val+k.val+2:ℕ):K))=0 := by
    have e := probe_zeroSpace (k:=i.val) ho (by have := i.isLt; omega) f
    change probe A b i.val (coeffEval A (n+1) a)=0 at e
    rw [probe_coeffEval ho (by have := i.isLt; omega),Fin.sum_univ_succ,a0,zero_div,zero_add] at e
    simpa only [Fin.val_succ,Nat.add_assoc] using e
  have tail := paid_sum_cauchy ho mom (fun i : Fin (n+1) => a i.succ) sumTail tests
  ext i
  exact Fin.cases a0 (fun k => congrFun tail k) i

end RKResearch.Certified.Graded.Reverse
