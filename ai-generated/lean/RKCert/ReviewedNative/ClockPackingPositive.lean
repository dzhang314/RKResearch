module

public import RKCert.ReviewedNative.ClockPackingGrid
public import RKCert.ReviewedNative.PaidDonorSuccessor
public import RKCert.ReviewedNative.FormalIntervalTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Nonnegative RK stage count from interval witnesses

Only the four charged witness families are supplied by the polynomial
side. The bare tableau, including repeated clocks, feeds the count. -/
namespace RKResearch.Certified.FiniteLanePacking

variable {ι K : Type*} [Fintype ι] [Field K]
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The fixed grid consumes only a hit interface. Its normalized right
endpoints are at most one, permitting a clock cap on the reach invariant. -/
theorem clock_count_of_grid_reach (c : ι → K) (R : ℕ → ι → Prop) (V : K → K → Prop)
    {N T J : ℕ} (big : 512 ≤ N) (groups : 8^J ≤ N)
    (start : ∃ i, R 0 i ∧ 0 < c i)
    (endL : V 0 (tapLoss N)) (endR : V (1-tapLoss N) 1)
    (groupW : ∀ j : Fin (J+1), 0 < j.val →
      V (scaleClock j.val : K) (2*scaleClock j.val))
    (seedW : ∀ s : Fin (N/64), V (seedLeft N s.val : K) (seedRight N s.val))
    (reach : ∀ {k : ℕ} {x : ι} {l r : K}, k ≤ T+N/2 → R k x → 0 < c x →
      l ≤ r → r ≤ 1 → V l r →
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo (l*c x) (r*c x)) :
    T*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι := by
  have nbig : (512:K) ≤ (N:K) := by exact_mod_cast big
  have n0 : 0 < (N:K) := by linarith
  have delta0 : 0 ≤ (tapLoss N : K) := div_nonneg (by norm_num) (sq_nonneg _)
  have delta : (tapLoss N : K) ≤ 1/(8*(N:K)) := by
    rw [tapLoss]
    apply (div_le_div_iff₀ (pow_pos n0 2) (mul_pos (by norm_num) n0)).mpr
    rw [mul_comm (1:K), mul_one, pow_two]
    calc
      _ = 512*(N:K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right nbig n0.le
  have delta1 : (tapLoss N : K) ≤ 1 :=
    delta.trans ((div_le_iff₀ (mul_pos (by norm_num) n0)).mpr (by linarith only [nbig]))
  have left (k : ℕ) (hk : k < T) (x : ι) (hx : R k x) (xp : 0 < c x) :
      ∃ y, R (k+1) y ∧ 0 < c y ∧ c y < tapLoss N*c x := by
    simpa only [zero_mul, Set.mem_Ioo] using reach (by omega) hx xp delta0 delta1 endL
  have scale (k : ℕ) (hk : k < T) (x : ι) (hx : R k x) (xp : 0 < c x) (j : Fin (J+1))
      (hj : 0 < j.val) :
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo (scaleClock j.val*c x) (2*scaleClock j.val*c x) := by
    have q : 0 ≤ (scaleClock j.val : K) :=
      (one_div_pos.mpr (pow_pos (by norm_num) _)).le
    exact reach (by omega) hx xp (by linarith only [q])
      ((scaleClock_bounds (K := K) groups j).2 hj) (groupW j hj)
  have hit (k : ℕ) (hk : k ≤ T+N/2) (x : ι) (hx : R k x) (xp : 0 < c x)
      {L H l r : K} (_ : Avoids (∅ : Finset K) (Set.Ioo L H)) (_ : Set.Ioo l r ⊆ Set.Ioo L H)
      (kind : (∃ s : Fin (N/64), l = seedLeft N s.val*c x ∧ r = seedRight N s.val*c x) ∨
        (l = (1-tapLoss N)*c x ∧ r = c x)) :
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo l r := by
    rcases kind with ⟨s,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact reach hk hx xp (le_add_of_nonneg_right (div_nonneg (by norm_num) n0.le))
        (seedRight_le_one (K := K) s) (seedW s)
    · simpa only [one_mul] using reach hk hx xp (sub_le_self _ delta0) le_rfl endR
  simpa only [Finset.card_empty, Nat.sub_zero] using
    clock_count_of_geometric_hits c R ∅ (T := T) (D := N) (N := N) (J := J)
      big le_rfl groups delta start left scale hit

end RKResearch.Certified.FiniteLanePacking

namespace RKResearch.Certified.Graded

open RKResearch
open RKResearch.Certified.FiniteLanePacking
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open scoped Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

theorem nonnegative_clock_count_of_witnesses
    (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j)
    {N T J : ℕ} (big : 512 ≤ N) (groups : 8^J ≤ N)
    (pay : 4*N+T+N/2 ≤ p+1)
    (endL : IntervalWitness (N-2) (0:K) (tapLoss N))
    (endR : IntervalWitness (N-2) (1-tapLoss N) (1:K))
    (groupW : ∀ j : Fin (J+1), 0 < j.val →
      IntervalWitness (N-2) (scaleClock j.val : K) (2*scaleClock j.val))
    (seedW : ∀ s : Fin (N/64),
      IntervalWitness (N-2) (seedLeft N s.val : K) (seedRight N s.val)) :
    T*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι := by
  let c := nodes A
  let R (k : ℕ) (i : ι) : Prop := 0 < (b ᵥ* A^k) i
  have start : ∃ i, R 0 i ∧ 0 < c i :=
    exists_pos_clock_at_depth (k := 0) ho (by omega) (powered_row_nonneg hb hA 0)
  have reach {k : ℕ} {x : ι} {l r : K} (hk : k ≤ T+N/2)
      (hx : R k x) (xp : 0 < c x) (lr : l ≤ r) (_ : r ≤ 1)
      (w : IntervalWitness (N-2) l r) :
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo (l*c x) (r*c x) := by
    obtain ⟨y,_,hr,hl,hh⟩ := paid_donor_interval_successor (n := N) ho
      (by omega) (by omega) hb hA hx xp lr w
    exact ⟨y, hr, hl, hh⟩
  exact clock_count_of_grid_reach (N := N) (T := T) (J := J)
    c R (IntervalWitness (N-2)) big groups start endL endR groupW seedW reach

end RKResearch.Certified.Graded
