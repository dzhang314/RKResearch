module

public import RKCert.ReviewedNative.ClockPackingTheorem
public import RKCert.ReviewedNative.FilteredWeightedDonor
import RKCert.ReviewedNative.ConcaveIntervalTransfer
import RKCert.ReviewedNative.OrderedPackingWitnesses
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! One shared geometric count applied to a sign-fixed filtered sector. -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open RKResearch.Certified.FiniteLanePacking
open RKCert.ReviewedNative.FiniteGaussianNodalLift RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Matrix

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The signs are for actual links from retained stages. The three
nonnegative Bernstein coefficients encode the concave physical filter. -/
structure ConcaveClockMask (A : Matrix ι ι K) (b : ι → K) (S : Finset ι) (m q : ℕ) where
  W : K[X]
  D : K[X]
  a : K
  f : K
  g : K
  Wd : W.natDegree ≤ m
  Dd : D.natDegree ≤ q
  shape : D = C a*X + C f*(1-X) + C g*(X*(1-X))
  ha : 0 ≤ a
  hf : 0 ≤ f
  hg : 0 ≤ g
  live : 0 < a ∨ 0 < f ∨ 0 < g
  initial : ∀ i, 0 ≤ b i * W.eval (nodes A i)
  initial_off : ∀ i ∉ S, b i * W.eval (nodes A i) = 0
  initial_mass : 0 < weighted mass W (intervalFactor (0 : K) 1)
  links : ∀ i ∈ S, ∀ j, 0 ≤ A i j * D.eval (nodes A j)
  cut : ∀ i ∈ S, ∀ j ∉ S, A i j * D.eval (nodes A j) = 0

variable {A : Matrix ι ι K} {b : ι → K} {p m q N J : ℕ} {S : Finset ι}

/-- All counted stages belong to the actual retained set, not to a
recomputed principal tableau. The ordinary grid loses no lanes. -/
theorem concave_clock_count_of_witnesses
    (ho : HasOrder p A b) (M : ConcaveClockMask A b S m q)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : m+(6+2*q)*N+3*q ≤ p)
    (endL : ThreeBetaIntervalWitness (N-2) (0 : K) (tapLoss N))
    (endR : ThreeBetaIntervalWitness (N-2) (1-tapLoss N) (1 : K))
    (groupW : ∀ j : Fin (J+1), 0 < j.val →
      ThreeBetaIntervalWitness (N-2) (scaleClock j.val : K) (2*scaleClock j.val))
    (seedW : ∀ s : Fin (N/64),
      ThreeBetaIntervalWitness (N-2) (seedLeft N s.val : K) (seedRight N s.val)) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  classical
  let w : ℕ → ι → K :=
    Nat.rec (motive := fun _ => ι → K)
      (b * evalNodes A M.W) (fun _ r => (r ᵥ* A) * evalNodes A M.D)
  have first : w 0 = b * evalNodes A M.W := rfl
  have step (k : ℕ) : w (k+1) = (w k ᵥ* A) * evalNodes A M.D := rfl
  have initial (i : ι) : 0 ≤ w 0 i := by
    simpa only [first, Pi.mul_apply, evalNodes_apply] using M.initial i
  have initial_off (i : ι) (hi : i ∉ S) : w 0 i = 0 := by
    simpa only [first, Pi.mul_apply, evalNodes_apply] using M.initial_off i hi
  have inv (k : ℕ) := filtered_row_supported_nonneg w step S initial initial_off M.links M.cut k
  have links (k : ℕ) (i j : ι) : 0 ≤ w k i * (A i j * M.D.eval (nodes A j)) := by
    by_cases hi : i ∈ S
    · exact mul_nonneg ((inv k).1 i) (M.links i hi j)
    · simp only [(inv k).2 i hi, zero_mul, le_refl]
  let c (x : S) := nodes A (x : ι)
  let R (k : ℕ) (x : S) := 0 < w k x ∧ c x < 1
  have start : ∃ x, R 0 x ∧ 0 < c x := by
    have lo := Nat.mul_le_mul_right N (show 6 ≤ 6+2*q by omega)
    obtain ⟨i, wi, cip, cit⟩ := exists_initial_masked_clock (m := m) ho M.Wd (by omega) M.initial M.initial_mass
    have wp : 0 < w 0 i := by simpa only [first, Pi.mul_apply, evalNodes_apply] using wi
    have inS : i ∈ S := by
      by_contra off
      exact wp.ne' ((inv 0).2 i off)
    exact ⟨⟨i, inS⟩, ⟨wp, cit⟩, cip⟩
  let T := 2*N+1-N/2
  have depth : T+N/2 = 2*N+1 := by dsimp only [T]; omega
  have reach {k : ℕ} {x : S} {l r : K} (hk : k ≤ T+N/2) (hx : R k x)
      (xp : 0 < c x) (lr : l ≤ r) (rt : r ≤ 1)
      (W : ThreeBetaIntervalWitness (N-2) l r) :
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo (l*c x) (r*c x) := by
    have trial := concave_comp_witness W xp hx.2 M.ha M.hf M.hg M.live
    rw [← M.shape] at trial
    have kd : k ≤ 2*N+1 := by rwa [depth] at hk
    have pd := concave_packing_donor_budget (N := N) (k := k) (by omega) kd pay
    obtain ⟨y, _, wp, lo, hi⟩ := filtered_donor_interval_successor_of_weighted_square
      (i := (x : ι)) ho M.Wd M.Dd pd w first step (inv k).1 (links k) hx.1 xp lr trial
    have inS : y ∈ S := by
      by_contra off
      exact wp.ne' ((inv (k+1)).2 y off)
    have top : nodes A y < 1 := hi.trans ((mul_le_of_le_one_left xp.le rt).trans_lt hx.2)
    exact ⟨⟨y, inS⟩, ⟨wp, top⟩, lo, hi⟩
  simpa only [Fintype.card_coe, T] using
    clock_count_of_grid_reach (N := N) (T := T) (J := J)
      c R (ThreeBetaIntervalWitness (N-2)) big groups start endL endR groupW seedW reach

/-- The rational bin transfer supplies all four witness families;
the same cardinality theorem is applied on every ordered field. -/
theorem concave_clock_count
    (ho : HasOrder p A b) (M : ConcaveClockMask A b S m q)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : m+(6+2*q)*N+3*q ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  obtain ⟨left,right,scale,seed⟩ := packingWitnesses_for K (ThreeBetaIntervalWitness (N-2))
    big (fun l r bins => RootBins.threeBetaWitness (K := K) (l := l) (r := r) bins)
  obtain ⟨groupW, seedW⟩ :=
    packingGridWitnesses_for K (ThreeBetaIntervalWitness (N-2)) groups scale seed
  exact concave_clock_count_of_witnesses ho M big groups pay left right groupW seedW

end RKResearch.Certified.Graded
