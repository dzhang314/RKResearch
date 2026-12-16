module

public import RKCert.ReviewedNative.ResidueMatrixSplit
public import RKCert.ReviewedNative.SDIRKInterpolationLayer
public import RKCert.ReviewedNative.MixedMomentSampleDecoder
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Recover actual rooted columns from a paid ring observation bank

Only the scalar evaluation matrix is checked in residue fields.
The output is one decoder matrix over the actual coefficient ring.
-/

namespace RKResearch.Certified.PaidRingMomentDecoder

open FiniteRootedTree TwoDonorDense SDIRKInterpolationLayer
open scoped Matrix

variable {R ι σ : Type*} [CommRing R]

/-- The reciprocal is selected from a proved unit on the paid range. -/
noncomputable def factorialReciprocal {p : ℕ} (paid : IsUnit (p.factorial : R)) (m : ℕ) : R :=
  if h : 0<m ∧ m≤p then paidInverse (isUnit_nat_of_factorial paid h.1 h.2) else 0

theorem mul_factorialReciprocal {p : ℕ} (paid : IsUnit (p.factorial : R))
    {m : ℕ} (pos : 0<m) (cap : m≤p) : (m : R)*factorialReciprocal paid m=1 := by
  rw [factorialReciprocal,dite_eq_left ⟨pos,cap⟩]
  exact (isUnit_nat_of_factorial paid pos cap).exists_right_inv.choose_spec

/-- Moment rows and evaluation rows, indexed by the monomial coordinates
through degree q. Only its paid moment entries use inverses. -/
noncomputable def scalarBank {p : ℕ} (paid : IsUnit (p.factorial : R)) (q r : ℕ)
    (x : σ → R) : Matrix (Fin r ⊕ σ) (Fin (q+1)) R :=
  fun j k => Sum.elim (fun i : Fin r => factorialReciprocal paid (i.val+k.val+1))
    (fun i => x i ^ k.val) j

variable [Fintype ι] [DecidableEq ι]

/-- Actual old output moments, followed by individual physical
sample coordinates. No inverse of a sample difference is used. -/
def actualBank (r : ℕ) (A : Matrix ι ι R) (b : ι → R) (sample : σ → ι) :
    Matrix (Fin r ⊕ σ) ι R :=
  fun j k => Sum.elim (fun i : Fin r => b k * clocks A k ^ i.val)
    (fun i => (Pi.single (sample i) 1 : ι → R) k) j

/-- The evaluated-bank identity is on actual rooted columns, not
on independent abstract scalar inputs. -/
theorem actualBank_column {p q r : ℕ} (paid : IsUnit (p.factorial : R))
    {A : Matrix ι ι R} {b : ι → R} (hold : HasOrder p A b) (range : q+r≤p)
    (sample : σ → ι) (pure : ∀ i, PureAt A (sample i) (q+1))
    (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1) :
    actualBank r A b sample *ᵥ normalized A t =
      (scalarBank paid q r (fun i => clocks A (sample i))).col
        ⟨(t.order : ℕ)-1,by have := t.order.pos; omega⟩ := by
  funext i
  cases i with
  | inl j =>
    have pos := t.order.pos
    have bound := j.isLt
    have pay : (t.order : ℕ)+j.val≤p := by omega
    have inv := mul_factorialReciprocal paid (show 0<(t.order : ℕ)+j.val by omega) pay
    have clear := cleared_moment hold t j.val pay
    change (∑ k, (b k * clocks A k ^ j.val) * normalized A t k) =
      factorialReciprocal paid (j.val+((t.order : ℕ)-1)+1)
    rw [show j.val+((t.order : ℕ)-1)+1=(t.order : ℕ)+j.val by omega]
    calc
      _ = b ⬝ᵥ (normalized A t * (clocks A)^j.val) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [Pi.mul_apply,Pi.pow_apply]
        rw [mul_assoc,mul_comm (clocks A k ^ j.val)]
      _ = factorialReciprocal paid ((t.order : ℕ)+j.val) := by
        rw [← one_mul (b ⬝ᵥ (normalized A t * (clocks A)^j.val)),← inv,
          mul_comm (((t.order : ℕ)+j.val : ℕ) : R),mul_assoc,clear,mul_one]
  | inr j =>
    change (Pi.single (sample j) 1 : ι → R) ⬝ᵥ normalized A t =
      clocks A (sample j)^((t.order : ℕ)-1)
    rw [single_dotProduct,one_mul,pure j t ht]

/-- Recover one actual decoder over the original ring. The scalar
bank is allowed to have more rows than columns, and no individual
minor is assumed to be a unit. -/
theorem exists_decoder_of_residue_bank [Fintype σ] {p q r : ℕ}
    (paid : IsUnit (p.factorial : R))
    {A : Matrix ι ι R} {b : ι → R} (hold : HasOrder p A b) (range : q+r≤p)
    (sample : σ → ι) (pure : ∀ i, PureAt A (sample i) (q+1))
    (rank : ∀ I : Ideal R, I.IsMaximal →
      Function.Injective
        (((scalarBank paid q r (fun i => clocks A (sample i))).map (Ideal.Quotient.mk I)).mulVec)) :
    ∃ D : Matrix (Fin (q+1)) ι R, ∀ (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1),
      D *ᵥ normalized A t =
        Pi.single ⟨(t.order : ℕ)-1,by have := t.order.pos; omega⟩ 1 := by
  obtain ⟨L,inv⟩ := ResidueMatrixSplit.exists_leftInverse_of_residue_injective _ rank
  refine ⟨L * actualBank r A b sample,fun t ht => ?_⟩
  rw [← Matrix.mulVec_mulVec,actualBank_column paid hold range sample pure t ht,
    ← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]


/-- In a field image the paid scalar bank is literally the existing
native moment/sample bank. In particular this applies to each maximal
residue field, without redefining its evaluation or moment gate. -/
theorem scalarBank_map_field {K : Type*} [Field K] (f : R →+* K) {p q r : ℕ}
    (paid : IsUnit (p.factorial : R)) (range : q+r≤p) (x : σ → R) :
    (scalarBank paid q r x).map f =
      MixedMomentSampleDecoder.scalarBank q r (f ∘ x) := by
  ext j k
  cases j with
  | inl j =>
    let n := j.val+k.val+1
    have pos : 0<n := by dsimp [n]; omega
    have cap : n≤p := by
      have hj := j.isLt
      have hk := k.isLt
      dsimp [n]
      omega
    have nonzero : (n : K)≠0 := by
      rw [← map_natCast f]
      exact ((isUnit_nat_of_factorial paid pos cap).map f).ne_zero
    have inv := congrArg f (mul_factorialReciprocal paid pos cap)
    rw [map_mul,map_one,map_natCast] at inv
    change f (factorialReciprocal paid n)=1/(n : K)
    exact (eq_div_iff nonzero).mpr (by simpa only [mul_comm] using inv)
  | inr j =>
    change f (x j ^ k.val)=(f (x j))^k.val
    exact map_pow f _ _

end RKResearch.Certified.PaidRingMomentDecoder
