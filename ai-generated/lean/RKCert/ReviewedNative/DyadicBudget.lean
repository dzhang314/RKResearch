module
public import RKCert.ReviewedNative.RootDegreeSampling

@[expose] public section
namespace RKResearch.Certified.DyadicBudget
open scoped BigOperators

/-- Sampling budget m+1; the initial batch needs only degree one,
and each factor of two in a positive batch index doubles its budget. -/
def budget : ℕ→ℕ→ℕ
  | 0,_ => 2
  | k+1,n => if n=0 ∨ n%2=1 then 2 else 2*budget k (n/2)

theorem two_le_budget (k n : ℕ) : 2≤budget k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [budget]
    split_ifs
    · rfl
    · have := ih (n/2); omega

theorem budget_even (k n : ℕ) (hn : n≠0) :
    budget (k+1) (2*n)=2*budget k n := by
  rw [budget,if_neg (by omega)]
  have he : 2*n/2=n := by omega
  rw [he]

theorem budget_odd (k n : ℕ) : budget (k+1) (2*n+1)=2 := by
  rw [budget,if_pos (by omega)]

@[simp] theorem budget_zero (k : ℕ) : budget k 0=2 := by
  cases k <;> simp [budget]

/-- If a positive index is a multiple of a band's period, its budget
can hold the upper degree of that band. -/
theorem pow_le_budget (k j n : ℕ) (hj : j≤k) (hn : n≠0)
    (hd : 2^j∣n) : 2^(j+1)≤budget k n := by
  induction k generalizing j n with
  | zero =>
    have : j=0 := by omega
    subst j
    simp [budget]
  | succ k ih =>
    cases j with
    | zero => exact two_le_budget _ _
    | succ j =>
      obtain ⟨m,hm⟩:=hd
      have hm0 : m≠0 := by intro h; apply hn; simp [hm,h]
      have he : n=2*(2^j*m) := by rw [hm,pow_succ]; ac_rfl
      rw [he,budget_even _ _ (by exact Nat.mul_ne_zero (by positivity) hm0)]
      rw [pow_succ]
      have hh := ih j (2^j*m) (by omega) (Nat.mul_ne_zero (by positivity) hm0) ⟨m,rfl⟩
      omega

/-- Split a finite sum into even and odd indices. -/
theorem sum_range_even_odd (f : ℕ→ℕ) (m : ℕ) :
    (∑ n∈Finset.range (2*m), f n)=∑ n∈Finset.range m,(f (2*n)+f (2*n+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih]
    omega

/-- The total degree budget for a dyadic prefix is exactly k 2^k+2. -/
theorem budget_sum (k : ℕ) :
    (∑ n∈Finset.range (2^k),budget k n)=2^k*k+2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,mul_comm (2^k) 2,sum_range_even_odd]
    have h (n : ℕ) : budget (k+1) (2*n)+budget (k+1) (2*n+1)=
        (if n=0 then 2 else 2*budget k n)+2 := by
      rw [budget_odd]
      by_cases hn : n=0
      · subst n; simp
      · rw [budget_even _ _ hn,if_neg hn]
    simp_rw [h,Finset.sum_add_distrib]
    have hb : (∑ n∈Finset.range (2^k),if n=0 then 2 else 2*budget k n)+2=
        ∑ n∈Finset.range (2^k),2*budget k n := by
      have hzero : (∑ n∈Finset.range (2^k),if n=0 then (2:ℕ) else 0)=2 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb
          exact (hb (Finset.mem_range.mpr (by positivity))).elim
      calc
        _ = (∑ n∈Finset.range (2^k),if n=0 then 2 else 2*budget k n)+
            (∑ n∈Finset.range (2^k),if n=0 then (2:ℕ) else 0) := by rw [hzero]
        _ = _ := by
          rw [←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro n _
          by_cases hn : n=0 <;> simp [hn]
    rw [←Finset.mul_sum,ih] at hb
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hh : 2*2^k*(k+1)=2*(2^k*k)+2*2^k := by ring
    rw [hh]
    generalize hr : (2:ℕ)^k = z at *
    change (∑ n∈Finset.range z,if n=0 then 2 else 2*budget k n)+z*2=2*(z*k)+2*z+2
    omega
end RKResearch.Certified.DyadicBudget
