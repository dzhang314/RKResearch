module

public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.Chronological.SquareCircuitState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Formal Volterra and derivative identities for the square circuit.
They apply to polynomials over any characteristic-zero field, without
real analysis. The primitive is the existing native graded primitive. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K]

noncomputable section

theorem derivative_primitive (P : K[X]) : (primitive P).derivative = P := by
  ext n
  rw [coeff_derivative, primitive_coeff_succ]
  have hn : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using div_mul_cancel₀ (P.coeff n) hn

theorem primitive_clock (P : K[X]) :
    primitive (X*P) = X*primitive P - primitive (primitive P) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [coeff_X_mul]
    | succ n =>
      rw [coeff_sub, coeff_X_mul, primitive_coeff_succ, primitive_coeff_succ,
        primitive_coeff_succ, primitive_coeff_succ, coeff_X_mul]
      have hn : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn' : ((n+1+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      push_cast
      ring

/-- Commutator of a power of the primitive with the clock. -/
theorem primitive_iterate_clock (n : ℕ) (P : K[X]) :
    (primitive^[n]) (X*P) =
      X*((primitive^[n]) P) - (n : K) • ((primitive^[n+1]) P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, primitive_clock, map_smul]
    simp only [Function.iterate_succ_apply', Nat.cast_succ, add_smul, one_smul]
    abel

/-- Repeated differentiation cancels the same number of primitives. -/
theorem derivative_iterate_primitive_iterate (n : ℕ) (P : K[X]) :
    (derivative^[n]) ((primitive^[n]) P) = P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      derivative_primitive, ih]

/-- The shifted clock is conjugate to the true clock under d derivatives. -/
theorem derivative_shifted_clock (d : ℕ) (P : K[X]) :
    (derivative^[d]) (X*P - (d : K) • primitive P) =
      X*((derivative^[d]) P) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [iterate_derivative_sub, mul_comm X P, iterate_derivative_mul_X,
      iterate_derivative_smul]
    have h : (derivative^[d+1]) (primitive P) = (derivative^[d]) P := by
      rw [Function.iterate_succ_apply, derivative_primitive]
    rw [h, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul K]
    rw [add_sub_cancel_right, mul_comm]

/-- Functionals obtained by differentiating and evaluating are
eigenfunctionals of the shifted clock. -/
def jet (d : ℕ) (x : K) (P : K[X]) : K :=
  ((derivative^[d]) P).eval x

theorem jet_shifted_clock (d : ℕ) (x : K) (P : K[X]) :
    jet d x (X*P - (d : K) • primitive P) = x * jet d x P := by
  rw [jet, derivative_shifted_clock, eval_mul, eval_X]
  rfl

def shiftedClock (d : ℕ) (P : K[X]) : K[X] :=
  X*P - (d : K) • primitive P

theorem jet_shifted_clock_iterate (d : ℕ) (x : K) (n : ℕ) (P : K[X]) :
    jet d x ((shiftedClock d)^[n] P) = x^n * jet d x P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftedClock, jet_shifted_clock, ih, pow_succ']
    ring

/-- Cancel r primitive actions against the d-fold differential jet. -/
theorem jet_primitive_iterate (d r : ℕ) (hr : r ≤ d) (x : K) (P : K[X]) :
    jet d x ((primitive^[r]) P) = jet (d-r) x P := by
  have hd : d=d-r+r := by omega
  unfold jet
  conv_lhs => rw [hd, Function.iterate_add_apply, derivative_iterate_primitive_iterate]

omit [CharZero K] in
theorem primitive_iterate_degree_le (n : ℕ) (P : K[X]) :
    ((primitive^[n]) P).natDegree ≤ P.natDegree+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact primitive_natDegree_le ih

/-- The batch moments are the original Volterra model moments. -/
def moment (W : ℕ) (phi : K[X] →ₗ[K] K) (P : K[X]) (t s : ℕ) : K :=
  phi (X^s * ((primitive^[W-1-t]) P))

omit [CharZero K] in
theorem moment_shift {W t : ℕ} (s : ℕ) (phi : K[X] →ₗ[K] K)
    (P : K[X]) (ht : 0 < t) (hW : t < W) :
    moment W phi (primitive P) t s = moment W phi P (t-1) s := by
  unfold moment
  rw [show W-1-(t-1)=W-1-t+1 by omega, Function.iterate_succ_apply]

theorem moment_clock {W t : ℕ} (s : ℕ) (phi : K[X] →ₗ[K] K)
    (P : K[X]) (ht : 0 < t) (hW : t < W) :
    moment W phi (X*P) t s =
      moment W phi P t (s+1) - (W-1-t : ℕ) * moment W phi P (t-1) s := by
  unfold moment
  rw [primitive_iterate_clock, mul_sub, pow_succ, mul_assoc,
    mul_smul_comm, map_sub, map_smul, smul_eq_mul,
    show W-1-(t-1)=W-1-t+1 by omega]

/-- The normal-order relation needed by the circuit at each batch.
a contains the negative lower coefficients of the monic polynomial;
q encodes the delayed polynomial coefficients. -/
def Recovery (d L : ℕ) (phi : K[X] →ₗ[K] K)
    (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K) : Prop :=
  ∀ t G, G.natDegree < L →
    phi (X^d * G) =
      localFeedback d a (fun _ s => phi (X^s * G)) t +
      ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range (d-r),
        q t r s * phi (X^s * ((primitive^[r+1]) G))

omit [CharZero K] in
theorem moment_recovery {d W N L k t : ℕ} (phi : K[X] →ₗ[K] K)
    (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K) (P : K[X])
    (rec : Recovery d L phi a q) (budget : N+W ≤ L+d+1)
    (hp : P.natDegree < N+k) (ht : t < W) (hk : k+d ≤ t) :
    moment W phi P t d = feedback d a q (moment W phi P) t := by
  let G := (primitive^[W-1-t]) P
  have hg := primitive_iterate_degree_le (W-1-t) P
  have hg' : G.natDegree < L := by dsimp [G]; omega
  calc
    _ = localFeedback d a (fun _ s => phi (X^s * G)) t +
        ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range (d-r),
          q t r s * phi (X^s * ((primitive^[r+1]) G)) := rec t G hg'
    _ = _ := by
      unfold feedback localFeedback moment
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      apply Finset.sum_congr rfl
      intro s _
      rw [show W-1-(t-r-1) = (r+1)+(W-1-t) by omega]
      conv_rhs => rw [Function.iterate_add_apply]

/-- The concrete polynomial instance of the finite-state model. The
only remaining polynomial input is the degree-d normal-order relation. -/
def polynomialModel (d W N L : ℕ) (phi : K[X] →ₗ[K] K)
    (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (rec : Recovery d L phi a q) (budget : N+W ≤ L+d+1) :
    Model (R:=K) (F:=K[X]) d W where
  mom := moment W phi
  B := primitive
  X := fun P => X*P
  a := a
  q := q
  eligible := fun k P => P.natDegree < N+k
  shift := fun _ f t s _ ht hW _ => moment_shift s phi f ht hW
  commute := fun _ f t s _ ht hW _ => moment_clock s phi f ht hW
  recover := fun _ f _ hf ht hk => moment_recovery phi a q f rec budget hf ht hk
  growB := by
    intro k f hf
    have h := primitive_natDegree_le (le_refl f.natDegree)
    omega
  growX := by
    intro k f hf
    have h := natDegree_mul_le (p:=X) (q:=f)
    rw [natDegree_X] at h
    omega
  monotone := fun k l f h hf => by omega

omit [CharZero K] in
theorem primitive_iterate_sub (r : ℕ) (P Q : K[X]) :
    (primitive^[r]) (P-Q) = (primitive^[r]) P - (primitive^[r]) Q := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

omit [CharZero K] in
theorem primitive_iterate_smul (r : ℕ) (c : K) (P : K[X]) :
    (primitive^[r]) (c • P) = c • (primitive^[r]) P := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_smul,
      Function.iterate_succ_apply']

theorem primitive_iterate_shiftedClock (d r : ℕ) (P : K[X]) :
    (primitive^[r]) (shiftedClock d P) =
      X*((primitive^[r]) P) - ((d+r : ℕ) : K) • ((primitive^[r+1]) P) := by
  rw [shiftedClock, primitive_iterate_sub, primitive_iterate_clock, primitive_iterate_smul,
    ← Function.iterate_succ_apply, Nat.cast_add, add_smul]
  abel

/-- The normal-order coefficients can be computed with a single
Pascal-type recurrence; c(d,m,0)=1 and c(d,m,r)=0 for r>m. -/
def normalCoeff (d : ℕ) : ℕ → ℕ → K
  | 0, r => if r=0 then 1 else 0
  | m+1, 0 => normalCoeff d m 0
  | m+1, r+1 => normalCoeff d m (r+1) - ((d+r : ℕ) : K) * normalCoeff d m r

omit [CharZero K] in
@[simp] theorem normalCoeff_zero (d m : ℕ) : (normalCoeff d m 0 : K) = 1 := by
  induction m with
  | zero => simp [normalCoeff]
  | succ m ih => exact ih

omit [CharZero K] in
theorem normalCoeff_outside (d m r : ℕ) (h : m < r) :
    (normalCoeff d m r : K) = 0 := by
  induction m generalizing r with
  | zero => simp [normalCoeff, show r≠0 by omega]
  | succ m ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [normalCoeff, ih _ (by omega), ih _ (by omega), mul_zero, sub_zero]

def normalTerm (m r : ℕ) (P : K[X]) : K[X] :=
  X^(m-r) * ((primitive^[r]) P)

theorem normalTerm_shiftedClock (d m r : ℕ) (P : K[X]) (hr : r ≤ m) :
    normalTerm m r (shiftedClock d P) =
      normalTerm (m+1) r P - ((d+r : ℕ) : K) • normalTerm (m+1) (r+1) P := by
  unfold normalTerm
  rw [primitive_iterate_shiftedClock, mul_sub, mul_smul_comm, ← mul_assoc,
    ← pow_succ, show m-r+1=m+1-r by omega, show m+1-(r+1)=m-r by omega]

/-- Exact normal ordering, with the clock-only term left unchanged.
All other terms contain at least one primitive, and degree is preserved. -/
theorem shiftedClock_normal (d m : ℕ) (P : K[X]) :
    (shiftedClock d)^[m] P =
      ∑ r ∈ Finset.range (m+1), normalCoeff (K:=K) d m r • normalTerm m r P := by
  induction m generalizing P with
  | zero => simp [normalCoeff, normalTerm]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    calc
      _ = (∑ r ∈ Finset.range (m+1), normalCoeff (K:=K) d m r • normalTerm (m+1) r P) -
          ∑ r ∈ Finset.range (m+1),
            (((d+r : ℕ) : K) * normalCoeff (K:=K) d m r) • normalTerm (m+1) (r+1) P := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        rw [normalTerm_shiftedClock d m r P (by have := Finset.mem_range.mp hr; omega),
          smul_sub, smul_smul, mul_comm (normalCoeff (K:=K) d m r)]
      _ = ∑ r ∈ Finset.range (m+1+1), normalCoeff (K:=K) d (m+1) r • normalTerm (m+1) r P := by
        have h : (∑ r ∈ Finset.range (m+1), normalCoeff (K:=K) d m r • normalTerm (m+1) r P) =
            ∑ r ∈ Finset.range (m+1+1), normalCoeff (K:=K) d m r • normalTerm (m+1) r P := by
          conv_rhs => rw [Finset.sum_range_succ, normalCoeff_outside (K:=K) d m (m+1) (by omega),
            zero_smul, add_zero]
        rw [h]
        conv_lhs =>
          arg 1
          rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ']
        -- First split the two full sums at r=0; their remaining terms
        -- are aligned with the delayed sum.
        rw [add_sub_right_comm]
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        rw [normalCoeff, sub_smul]

end

end RKResearch.Certified.Graded.SquareCircuit
