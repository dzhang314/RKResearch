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

/-- Abstract paid kernel: the polynomial used at a donor can depend on
its parent. Step degree u and degree v in the target variable are distinct. -/
structure SupportedPaidAdvance (A : Matrix ι ι K) (b : ι → K)
    (S : Finset ι) (p m u v : ℕ) where
  W : K[X]
  Wd : W.natDegree ≤ m
  E : Matrix ι ι K
  D : ι → K[X]
  Dd : ∀ i, (D i).natDegree ≤ v
  entry : ∀ i j, E i j = A i j * (D i).eval (nodes A j)
  raise : ∀ l, l+u+1 ≤ p → zeroSpace A l ≤ (zeroSpace A (l+u+1)).comap (mat E)
  initial : ∀ i, 0 ≤ b i * W.eval (nodes A i)
  initial_off : ∀ i ∉ S, b i * W.eval (nodes A i) = 0
  initial_mass : 0 < weighted mass W (intervalFactor (0 : K) 1)
  links : ∀ i ∈ S, ∀ j, 0 ≤ E i j
  cut : ∀ i ∈ S, ∀ j ∉ S, E i j = 0

/-- All normalization and half-interval positivity is supplied at the
currently donating stage, independently of the actual grid and count. -/
def SupportedPaidAdvance.LocalWitness
    {u v d : ℕ} (M : SupportedPaidAdvance A b S p m u v) (V : K → K → Prop) : Prop :=
  ∀ i ∈ S, 0 < nodes A i → nodes A i < 1 →
    ∀ l r, V l r → ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass ((M.D i).comp (C (nodes A i)*X)) (intervalFactor l r * Q^2)

/-- One retained-stage count, irrespective of target-only or two-clock
entry formulas. Witness degree and grid resolution can differ. -/
theorem supported_clock_count_of_witnesses {T d u v : ℕ}
    (ho : HasOrder p A b) (M : SupportedPaidAdvance A b S p m u v)
    (big : 512 ≤ N) (groups : 8^J ≤ N)
    (pay : m+(T+N/2)*(u+1)+2*(v+(2+2*d))+3 ≤ p)
    (V : K → K → Prop) (localWitness : M.LocalWitness (d := d) V)
    (endL : V 0 (tapLoss N)) (endR : V (1-tapLoss N) 1)
    (groupW : ∀ j : Fin (J+1), 0 < j.val → V (scaleClock j.val : K) (2*scaleClock j.val))
    (seedW : ∀ s : Fin (N/64), V (seedLeft N s.val : K) (seedRight N s.val)) :
    T*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  classical
  let w : ℕ → ι → K :=
    Nat.rec (motive := fun _ => ι → K)
      (b * evalNodes A M.W) (fun _ r => r ᵥ* M.E)
  have first : w 0 = b * evalNodes A M.W := rfl
  have step (k : ℕ) : w (k+1) = w k ᵥ* M.E := rfl
  have initial (i : ι) : 0 ≤ w 0 i := by
    simpa only [first, Pi.mul_apply, evalNodes_apply] using M.initial i
  have initial_off (i : ι) (hi : i ∉ S) : w 0 i = 0 := by
    simpa only [first, Pi.mul_apply, evalNodes_apply] using M.initial_off i hi
  have inv (k : ℕ) := matrix_row_supported_nonneg w step S initial initial_off M.links M.cut k
  have links (k : ℕ) (i j : ι) : 0 ≤ w k i * M.E i j := by
    by_cases hi : i ∈ S
    · exact mul_nonneg ((inv k).1 i) (M.links i hi j)
    · simp only [(inv k).2 i hi, zero_mul, le_refl]
  let c (x : S) := nodes A (x : ι)
  let R (k : ℕ) (x : S) := 0 < w k x ∧ c x < 1
  have start : ∃ x, R 0 x ∧ 0 < c x := by
    obtain ⟨i, wi, cip, cit⟩ := exists_initial_masked_clock (m := m) ho M.Wd (by omega) M.initial M.initial_mass
    have wp : 0 < w 0 i := by simpa only [first, Pi.mul_apply, evalNodes_apply] using wi
    have inS : i ∈ S := by
      by_contra off
      exact wp.ne' ((inv 0).2 i off)
    exact ⟨⟨i, inS⟩, ⟨wp, cit⟩, cip⟩
  have reach {k : ℕ} {x : S} {l r : K} (hk : k ≤ T+N/2) (hx : R k x)
      (xp : 0 < c x) (lr : l ≤ r) (rt : r ≤ 1)
      (W : V l r) :
      ∃ y, R (k+1) y ∧ c y ∈ Set.Ioo (l*c x) (r*c x) := by
    have trial := localWitness x x.property xp hx.2 l r W
    have depth := Nat.mul_le_mul_right (u+1) hk
    have silent : zeroSpace A ((v+(2+2*d)+1)+(v+(2+2*d)+1)) ≤ (row (w k)).ker :=
      matrix_filtered_row_zeroSpace (q := u) (k := k) ho M.Wd M.raise w first step (by omega)
    obtain ⟨y, _, wp, lo, hi⟩ := donor_interval_successor_of_paid_matrix
      (i := (x : ι)) (M.Dd x) silent (M.entry x) (step k) (inv k).1 (links k) hx.1 xp lr trial
    have inS : y ∈ S := by
      by_contra off
      exact wp.ne' ((inv (k+1)).2 y off)
    have top : nodes A y < 1 := hi.trans ((mul_le_of_le_one_left xp.le rt).trans_lt hx.2)
    exact ⟨⟨y, inS⟩, ⟨wp, top⟩, lo, hi⟩
  simpa only [Fintype.card_coe] using
    clock_count_of_grid_reach (N := N) (T := T) (J := J)
      c R V big groups start endL endR groupW seedW reach

/-- The same real-to-ordered-field three-Beta witnesses feed every
supported paid advance for which the local strict moment is known. -/
theorem supported_clock_count_threeBeta {T u v : ℕ}
    (ho : HasOrder p A b) (M : SupportedPaidAdvance A b S p m u v)
    (big : 512 ≤ N) (groups : 8^J ≤ N)
    (pay : m+(T+N/2)*(u+1)+2*(v+(2+2*(N-2)))+3 ≤ p)
    (localWitness : M.LocalWitness (d := N-2) (ThreeBetaIntervalWitness (N-2))) :
    T*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  obtain ⟨left,right,scale,seed⟩ := packingWitnesses_for K (ThreeBetaIntervalWitness (N-2))
    big (fun l r bins => RootBins.threeBetaWitness (K := K) (l := l) (r := r) bins)
  obtain ⟨groupW, seedW⟩ :=
    packingGridWitnesses_for K (ThreeBetaIntervalWitness (N-2)) groups scale seed
  exact supported_clock_count_of_witnesses ho M big groups pay _ localWitness left right groupW seedW

private noncomputable def ConcaveClockMask.toPaid (M : ConcaveClockMask A b S m q)
    (ho : HasOrder p A b) : SupportedPaidAdvance A b S p m q q where
  W := M.W
  Wd := M.Wd
  E := targetClockAdvance A M.D
  D := fun _ => M.D
  Dd := fun _ => M.Dd
  entry := targetClockAdvance_apply A M.D
  raise := fun _ h => targetClockAdvance_zeroSpace ho M.Dd h
  initial := M.initial
  initial_off := M.initial_off
  initial_mass := M.initial_mass
  links := M.links
  cut := M.cut

private theorem ConcaveClockMask.localWitness {d : ℕ} (M : ConcaveClockMask A b S m q)
    (ho : HasOrder p A b) :
    (M.toPaid ho).LocalWitness (d := d) (ThreeBetaIntervalWitness d) := by
  intro i _ x0 x1 l r W
  have trial := concave_comp_witness W x0 x1 M.ha M.hf M.hg M.live
  rw [← M.shape] at trial
  exact trial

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
  have paid := concave_packing_donor_budget (N := N) (k := (2*N+1-N/2)+N/2)
    (by omega) (by omega) pay
  exact supported_clock_count_of_witnesses (T := 2*N+1-N/2) (d := N-2) (N := N) (J := J)
    ho (M.toPaid ho) big groups paid _ (M.localWitness ho) endL endR groupW seedW

/-- The rational bin transfer supplies all four witness families;
the same cardinality theorem is applied on every ordered field. -/
theorem concave_clock_count
    (ho : HasOrder p A b) (M : ConcaveClockMask A b S m q)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : m+(6+2*q)*N+3*q ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ S.card := by
  have paid := concave_packing_donor_budget (N := N) (k := (2*N+1-N/2)+N/2)
    (by omega) (by omega) pay
  exact supported_clock_count_threeBeta (T := 2*N+1-N/2) (N := N) (J := J)
    ho (M.toPaid ho) big groups paid (M.localWitness ho)

end RKResearch.Certified.Graded
