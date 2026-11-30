module
public import RKCert.ReviewedNative.ERKWeightedNativeMidpoint
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Module Reverse FiniteRootedTree ERK11PaidPrefix
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Paying a unary extension shifts the actual input weight too. -/
theorem betaValue_succ_shift (m n : ℕ) (nt : n≠0) :
    betaValue K m (n+1)=(n:K)*betaValue K (m+1) n := by
  change (n.factorial:K)/(((m+(n+1)).factorial:ℕ):K)=_
  unfold betaValue
  rw [show m+(n+1)=m+1+n by omega,←Nat.mul_factorial_pred nt,Nat.cast_mul,mul_div_assoc]

theorem betaRise_ne_zero (m k : ℕ) : betaRise K m k≠0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ j ih =>
    exact mul_ne_zero ih (Nat.cast_ne_zero.mpr (by omega))

/-- Consecutive exact weight-shift tests imply the ordinary clock
probes at the lowest test shift. No extra numerical matrix inversion
is needed for this change of bank. -/
theorem beta_shift_tests_imply_clock {ι : Type*} [Fintype ι]
    (a : ι→K) (d : ι→ℕ) (pos : ∀ i,0<d i) (m j : ℕ)
    (tests : ∀ k≤j,∑ i,a i*betaValue K (m+k) (d i)=0) :
    ∑ i,a i*betaValue K m (d i+j)=0 := by
  induction j generalizing m with
  | zero => simpa only [Nat.add_zero] using tests 0 (by decide)
  | succ j ih =>
    have u := ih m (fun k hk=>tests k (by omega))
    have v := ih (m+1) (fun k hk => by
      rw [show m+1+k=m+(k+1) by omega]
      exact tests (k+1) (by omega))
    have step (i : ι) :
        betaValue K m (d i+(j+1))=betaValue K m (d i+j)-
          ((m+1:ℕ):K)*betaValue K (m+1) (d i+j) := by
      have fee : d i+j≠0 := by have :=pos i;omega
      rw [show d i+(j+1)=d i+j+1 by omega,←betaValue_difference m _ fee]
      ring
    calc
      _ = (∑ i,a i*betaValue K m (d i+j))-
          ((m+1:ℕ):K)*(∑ i,a i*betaValue K (m+1) (d i+j)) := by
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [step]
        ring
      _ = 0 := by rw [u,v,mul_zero,sub_self]

section Arbitrary
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι K} {b : ι→K} {m r : ℕ}

/-- A literal unary-path tap of an arbitrary weighted exact physical
row, whether or not that row originated as an ordinary output tap. -/
theorem beta_tap_normTree (ho : HasBetaOrder m r A b) (k : ℕ) (t : FiniteRootedTree)
    (pay : k+(t.order:ℕ)≤r) :
    tap A b k (normTree A t)=betaValue K (m+k) t.order := by
  induction k generalizing t with
  | zero =>
    change row b ((mat A^0) (normTree A t))=_
    rw [pow_zero]
    exact ho t (by omega)
  | succ k ih =>
    let u := (.leaf ◂ t)
    have eO : (u.order:ℕ)=(t.order:ℕ)+1 := by
      simp only [u,order,PNat.add_coe,PNat.one_coe]
      omega
    have read := ih u (by omega)
    rw [eO,betaValue_succ_shift (m+k) _ t.order.ne_zero] at read
    rw [show u=(.leaf ◂ t) from rfl,normTree_unary,map_smul,smul_eq_mul,←tap_succ] at read
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr t.order.ne_zero)
      (by simpa only [Nat.add_assoc] using read)

theorem beta_tap_zeroSpace (ho : HasBetaOrder m r A b) {k j : ℕ} (pay : k+j+1≤r) :
    zeroSpace A j≤(tap A b k).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,e,ht,rfl⟩
  change tap A b k (normTree A t-normTree A u)=0
  rw [map_sub,beta_tap_normTree ho k t (by omega),beta_tap_normTree ho k u (by rw [←e];omega),
    e,sub_self]

/-- Actual weighted reflected powers and original A-powers agree
up to their paid rising factorial on the true numerical rooted space. -/
theorem beta_reflectedProbe_tap (ho : HasBetaOrder m r A b) (k j : ℕ) (v : ι→K)
    (hv : v∈treeSpace A j) (pay : k+j+1≤r) :
    reflectedProbe A b 0 k v=betaRise K m k*tap A b k v := by
  induction k generalizing j v with
  | zero => simp [tap,reflectedProbe,betaRise]
  | succ k ih =>
    have e := mem_annih.mp (betaSeed_annih ho j k (by omega)) v hv
    rw [betaSeed_pair,sub_eq_zero] at e
    have a := ih (j+1) (mat A v) (mat_treeSpace A j hv) (by omega)
    rw [←e,a,←tap_succ,betaRise]
    ring

/-- One literal reflected clock insertion in a weighted path word.
The factor is m+k+1, rather than the ordinary k+1. -/
theorem beta_tap_one_reflected_clock (ho : HasBetaOrder m r A b) {k j : ℕ} (v : ι→K)
    (hv : v∈treeSpace A j) (pay : k+j+2≤r) :
    tap A b k (diag (reflectedClock A) v)=((m+k+1:ℕ):K)*tap A b (k+1) v := by
  have d : diag (reflectedClock A) v=v-diag (nodes A) v := by
    ext i
    simp [reflectedClock,sub_mul]
  have e : diag (reflectedClock A) v∈treeSpace A (j+1) := by
    rw [d]
    exact (treeSpace A (j+1)).sub_mem (treeSpace_mono A (by omega) hv) (diag_treeSpace A j hv)
  have a := beta_reflectedProbe_tap ho k (j+1) (diag (reflectedClock A) v) e (by omega)
  have q := beta_reflectedProbe_tap ho (k+1) j v hv (by omega)
  have same : reflectedProbe A b 0 k (diag (reflectedClock A) v)=reflectedProbe A b 0 (k+1) v := by
    simp only [reflectedProbe,row_apply,dotProduct,diag_apply,pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  rw [same,q,betaRise] at a
  apply mul_left_cancel₀ (betaRise_ne_zero (K:=K) m k)
  rw [←a]
  ac_rfl

end Arbitrary

theorem beta_order_of_own_tap {s m r : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasBetaOrder m r A b) (k q : ℕ) (pay : k+q≤r) :
    HasBetaOrder (m+k) q A ((mat A.transpose^k) b) := by
  intro t ht
  rw [row_tap_eq,beta_tap_normTree ho k t (by omega)]

#print axioms beta_shift_tests_imply_clock
#print axioms beta_tap_normTree
#print axioms beta_reflectedProbe_tap
#print axioms beta_tap_one_reflected_clock
#print axioms beta_order_of_own_tap

end
end RKResearch.Certified.Graded.WeightedNative
end
