module

public import RKCert.ReviewedNative.UnitBetaSquareMass
public import RKCert.ReviewedNative.UnitPolynomialSpacing
public import RKCert.ReviewedNative.TwoRootIntervalWitness

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

open Polynomial UnitBetaSquareMass UnitPolynomialSpacing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One closed comparison bin. -/
def RootBin (n : ℕ) (a b : K) : Prop :=
  0 < a ∧ a < b ∧ b < 1 ∧
    ∀ x, a < x → x < b → 21*(x*(1-x)) ≤ ((n : K)*(n+1))*(b-a)^2

/-- A root pair with its common unit orthogonality, independent of the
number and choice of downstream interval tests. -/
theorem exists_unit_two_roots_of_bins (ivt : DownIVT K)
    {n : ℕ} {l a b c d r : K} (la : l < a) (bc : b < c) (dr : d < r)
    (ab : RootBin n a b) (cd : RootBin n c d) :
    ∃ F : K[X], F ≠ 0 ∧ F.natDegree ≤ n ∧
      (∀ Q : K[X], Q.natDegree < n → mass (F*Q) = 0) ∧
      ∃ u v, l < u ∧ u < v ∧ v < r ∧ F.IsRoot u ∧ F.IsRoot v := by
  obtain ⟨F, fnz, deg, orth, ode⟩ := exists_unit_eigen (K := K) n
  obtain ⟨u, au, ub, hu⟩ :=
    exists_root_of_gap ivt ode ab.1 ab.2.1 ab.2.2.1 ab.2.2.2
  obtain ⟨v, cv, vd, hv⟩ :=
    exists_root_of_gap ivt ode cd.1 cd.2.1 cd.2.2.1 cd.2.2.2
  exact ⟨F, fnz, deg.le, orth, u, v,
    la.trans_le au, (ub.trans_lt bc).trans_le cv, vd.trans_lt dr, hu, hv⟩

/-- Two disjoint comparison bins strictly inside the target supply a
positive interval test of degree at most 2n−2 for n≥2. -/
theorem exists_interval_square_of_two_bins (ivt : DownIVT K)
    {n : ℕ} {l a b c d r : K} (la : l < a) (bc : b < c) (dr : d < r)
    (ab : RootBin n a b) (cd : RootBin n c d) :
    ∃ Q : K[X], Q.natDegree ≤ n-2 ∧ 0 < mass (intervalFactor l r * Q^2) := by
  obtain ⟨F, fnz, deg, orth, u, v, lu, uv, vr, hu, hv⟩ :=
    exists_unit_two_roots_of_bins ivt la bc dr ab cd
  exact exists_interval_square_of_two_roots mass (fun _ h => square_pos h)
    fnz deg orth lu uv vr hu hv

/-- Two closed bins, strictly separated from each other and the target's edges. -/
def RootBins (n : ℕ) (l r : K) : Prop :=
  ∃ a b c d, l < a ∧ b < c ∧ d < r ∧ RootBin n a b ∧ RootBin n c d

theorem RootBins.witness (ivt : DownIVT K) {n : ℕ} {l r : K} (h : RootBins n l r) :
    ∃ Q : K[X], Q.natDegree ≤ n-2 ∧ 0 < mass (intervalFactor l r * Q^2) := by
  obtain ⟨a,b,c,d,la,bc,dr,ab,cd⟩ := h
  exact exists_interval_square_of_two_bins ivt la bc dr ab cd

theorem RootBin.reflect {n : ℕ} {a b : K} (h : RootBin n a b) :
    RootBin n (1-b) (1-a) := by
  obtain ⟨ha,ab,hb,gap⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro x ax xb
  have g := gap (1-x) (by linarith) (by linarith)
  rw [show 1-(1-x) = x by ring, mul_comm (1-x) x] at g
  rw [show 1-a-(1-b) = b-a by ring]
  exact g

theorem RootBins.reflect {n : ℕ} {a b : K} (h : RootBins n a b) :
    RootBins n (1-b) (1-a) := by
  obtain ⟨c,d,e,f,ac,de,fb,cd,ef⟩ := h
  exact ⟨1-f,1-e,1-d,1-c,by linarith,by linarith,by linarith,ef.reflect,cd.reflect⟩

private theorem coeff_lower (n : ℕ) (x : K) :
    (n : K)^2 * x^2 ≤ ((n : K)*(n+1))*x^2 := by
  rw [pow_two (n : K)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg n))
    (sq_nonneg x)

/-- Near the left endpoint use only x(1−x) ≤ b·u, with dimensionless
endpoints a and b measured in units of u. -/
private theorem rootBin_left {n : ℕ} {a b u : K} (hu : 0 < u)
    (ha : 0 < a) (ab : a < b) (hb : b*u < 1)
    (pay : 21*b ≤ (n : K)^2*u*(b-a)^2) : RootBin n (a*u) (b*u) := by
  have au := mul_pos ha hu
  refine ⟨au, mul_lt_mul_of_pos_right ab hu, hb, ?_⟩
  intro x ax xb
  have upper : x*(1-x) ≤ b*u :=
    (mul_le_of_le_one_right (au.trans ax).le (sub_le_self _ (au.trans ax).le)).trans xb.le
  calc
    _ ≤ 21*b*u := by linarith only [upper]
    _ ≤ (n : K)^2*u*(b-a)^2*u := mul_le_mul_of_nonneg_right pay hu.le
    _ = (n : K)^2*(b*u-a*u)^2 := by ring
    _ ≤ _ := coeff_lower _ _

/-- Endpoints: [1,24] and [25,63] in units 1/n², and their reflections. -/
theorem rootBins_ends {n : ℕ} (hn : 512 ≤ n) :
    RootBins n (0 : K) (64/(n : K)^2) ∧ RootBins n (1-64/(n : K)^2) 1 := by
  have big : (512 : K) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : K) := by linarith
  let u := 1/(n : K)^2
  have up : 0 < u := by positivity
  have nu : (n : K)^2*u = 1 := by
    dsimp only [u]
    rw [one_div, mul_inv_cancel₀ (pow_ne_zero _ np.ne')]
  have top : 64*u ≤ 1 := by
    have g : (64 : K) ≤ (n : K)^2 := by linarith only [big, sq_nonneg ((n : K)-1)]
    exact (mul_le_mul_of_nonneg_right g up.le).trans_eq nu
  have e : 64/(n : K)^2 = 64*u := by dsimp only [u]; ring
  rw [e]
  have left : RootBins n (0 : K) (64*u) := by
    refine ⟨1*u,24*u,25*u,63*u,by linarith,by linarith,by linarith,?_,?_⟩
    · exact rootBin_left up (by norm_num) (by norm_num) (by linarith) (by rw [nu]; norm_num)
    · exact rootBin_left up (by norm_num) (by norm_num) (by linarith) (by rw [nu]; norm_num)
  exact ⟨left, by simpa using left.reflect⟩

/-- Scale: [13,17] and [19,23] in units s/12. -/
theorem rootBins_scale {n : ℕ} (hn : 512 ≤ n) {s : K}
    (lo : 1/(n : K) ≤ s) (hi : 2*s ≤ 1) : RootBins n s (2*s) := by
  have big : (512 : K) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : K) := by linarith
  have sp := (one_div_pos.mpr np).trans_le lo
  let u := s/12
  have up : 0 < u := by positivity
  have su : s = 12*u := by dsimp only [u]; ring
  have span : (512 : K) ≤ (n : K)^2*s := by
    calc
      _ ≤ (n : K) := big
      _ ≤ (n : K)*(s*n) := by
        simpa using mul_le_mul_of_nonneg_left ((div_le_iff₀ np).mp lo) np.le
      _ = _ := by ring
  rw [su] at span
  refine ⟨13*u,17*u,19*u,23*u,by linarith,by linarith,by linarith,?_,?_⟩
  · exact rootBin_left up (by norm_num) (by norm_num) (by linarith) (by linarith only [span])
  · exact rootBin_left up (by norm_num) (by norm_num) (by linarith) (by linarith only [span])

/-- Seed: [1,7] and [9,15] above h in units 1/(2n). -/
theorem rootBins_seed {n : ℕ} (hn : 0 < n) {h : K}
    (lo : 0 ≤ h) (hi : h+8/(n : K) ≤ 1) : RootBins n h (h+8/(n : K)) := by
  have np : 0 < (n : K) := by exact_mod_cast hn
  let t := 1/(2*(n : K))
  have tp : 0 < t := by positivity
  have nt : 2*(n : K)*t = 1 := by
    dsimp only [t]
    rw [one_div, mul_inv_cancel₀ (by positivity)]
  have e : 8/(n : K) = 16*t := by dsimp only [t]; rw [div_mul_eq_div_div]; ring
  rw [e] at hi ⊢
  have bin (a : K) (ha : 0 < a) (top : a + 6*t < 1) : RootBin n a (a + 6*t) := by
    refine ⟨ha, by linarith, top, ?_⟩
    intro x _ _
    apply le_trans _ (coeff_lower _ _)
    rw [← mul_pow, show (n : K)*(a+6*t-a) = 3 by linarith only [nt]]
    linarith only [sq_nonneg (2*x-1)]
  refine ⟨h+t,h+t+6*t,h+9*t,h+9*t+6*t,?_,?_,?_,bin _ ?_ ?_,bin _ ?_ ?_⟩ <;>
    linarith only [tp, lo, hi]

end RKCert.ReviewedNative.FiniteGaussianNodalLift
