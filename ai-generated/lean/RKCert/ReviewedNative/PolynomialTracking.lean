module

public import RKCert.ReviewedNative.GradedPrimitives
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! # Truncated polynomial Picard iteration

The degree cutoff and the increase in vanishing order are independent
of any interpolation nodes or norms of the damping coefficients. -/
namespace RKResearch.Certified.PolynomialTracking
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Integrate the coefficients of degrees below p, dropping higher degrees. -/
def integrate (p : ℕ) (F : K[X]) : K[X] :=
  ∑ n ∈ Finset.range p, monomial (n+1) (F.coeff n / ((n+1:ℕ):K))

@[simp] theorem coeff_integrate_zero (p : ℕ) (F : K[X]) :
    (integrate p F).coeff 0 = 0 := by
  rw [integrate, finsetSum_coeff]; simp [coeff_monomial]

theorem coeff_integrate_succ (p n : ℕ) (F : K[X]) :
    (integrate p F).coeff (n+1) =
      if n<p then F.coeff n / ((n+1:ℕ):K) else 0 := by
  rw [integrate, finsetSum_coeff]
  by_cases hn : n<p
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro i hi hne
      exact coeff_monomial_of_ne _ (by omega)
    · intro h; exact (h (Finset.mem_range.mpr hn)).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro i hi
    exact coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hi; omega)

theorem integrate_degree (p : ℕ) (F : K[X]) :
    (integrate p F).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  cases n with
  | zero => simp
  | succ n => rw [coeff_integrate_succ, ite_eq_right (by omega)]

theorem integrate_add (p : ℕ) (F G : K[X]) :
    integrate p (F+G) = integrate p F + integrate p G := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp only [coeff_integrate_succ, coeff_add]; split <;> simp [add_div]

theorem integrate_smul (p : ℕ) (a : K) (F : K[X]) :
    integrate p (a • F) = a • integrate p F := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [smul_eq_C_mul, coeff_integrate_succ, coeff_C_mul]
    split <;> simp [mul_div_assoc]

/-- The same primitive regarded as a linear map, suitable for assembling
the tableau coefficients from Lagrange cardinal polynomials. -/
def integrateLinear (p : ℕ) : K[X] →ₗ[K] K[X] where
  toFun := integrate p
  map_add' := integrate_add p
  map_smul' := integrate_smul p

/-- A polynomial divisible by X^k gains one power of X under the
truncated primitive, even after multiplication by arbitrary damping. -/
theorem integrate_mul_vanish (p k : ℕ) (D E : K[X])
    (hE : ∀ n<k, E.coeff n=0) :
    ∀ n<k+1, (integrate p (D*E)).coeff n=0 := by
  intro n hn
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_integrate_succ]
    split
    · rw [coeff_mul, Finset.sum_eq_zero, zero_div]
      intro a ha
      have hh := Finset.mem_antidiagonal.mp ha
      rw [hE a.2 (by omega), mul_zero]
    · rfl

theorem integrate_mul_eq_zero (p : ℕ) (D E : K[X])
    (hE : ∀ n<p, E.coeff n=0) : integrate p (D*E)=0 := by
  ext n
  by_cases hn : n≤p
  · rw [integrate_mul_vanish p p D E hE n (by omega), coeff_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (integrate_degree p _) (by omega)), coeff_zero]

variable [CharZero K]

theorem integrate_derivative (p : ℕ) (F : K[X]) (hF : F.natDegree≤p) :
    C (F.coeff 0) + integrate p F.derivative = F := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_add, coeff_C, ite_eq_right (by omega), zero_add, coeff_integrate_succ]
    split
    · rw [coeff_derivative]
      have hn : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa only [Nat.cast_add,Nat.cast_one] using mul_div_cancel_right₀ (F.coeff (n+1)) hn
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Euler prediction followed by n truncated Picard corrections. -/
def iterate (p : ℕ) (F D : K[X]) : ℕ → K[X]
  | 0 => C (F.coeff 0) + monomial 1 (F.coeff 1)
  | n+1 => C (F.coeff 0) + integrate p (F.derivative + D * (iterate p F D n - F))

theorem iterate_error_step (p : ℕ) (F D : K[X]) (hF : F.natDegree≤p) (n : ℕ) :
    iterate p F D (n+1)-F = integrate p (D*(iterate p F D n-F)) := by
  rw [iterate, integrate_add, ← add_assoc, integrate_derivative p F hF]
  abel

theorem iterate_error_vanish (p : ℕ) (F D : K[X]) (hF : F.natDegree≤p) (n : ℕ) :
    ∀ k<n+2, (iterate p F D n-F).coeff k=0 := by
  induction n with
  | zero =>
    intro k hk
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl | rfl <;> simp [iterate, coeff_monomial]
  | succ n ih =>
    rw [iterate_error_step p F D hF]
    exact integrate_mul_vanish p (n+2) D _ ih

/-- After the Euler predictor and p−2 corrections, the final integrated
damping error vanishes identically. This is exact for arbitrary damping
amplitude, not a small-step expansion. -/
theorem exact_tracking (p : ℕ) (hp : 2≤p) (F D : K[X]) (hF : F.natDegree≤p) :
    iterate p F D (p-1)=F := by
  have hn : p-1=(p-2)+1 := by omega
  rw [hn, ← sub_eq_zero, iterate_error_step p F D hF]
  apply integrate_mul_eq_zero
  intro k hk
  exact iterate_error_vanish p F D hF (p-2) k (by omega)

omit [CharZero K] in
theorem iterate_degree (p : ℕ) (hp : 1≤p) (F D : K[X]) (n : ℕ) :
    (iterate p F D n).natDegree≤p := by
  cases n with
  | zero =>
    apply le_trans (natDegree_add_le _ _)
    exact max_le (by simp) (le_trans (natDegree_monomial_le _) hp)
  | succ n =>
    rw [iterate]
    exact (natDegree_add_le _ _).trans (max_le (by simp) (integrate_degree _ _))

omit [CharZero K] in
/-- All evaluations of the next iteration's derivative come from
a polynomial of degree at most p+r. -/
theorem sampled_rhs_degree (p r : ℕ) (hp : 1≤p) (F D : K[X])
    (hF : F.natDegree≤p) (hD : D.natDegree≤r) (n : ℕ) :
    (F.derivative+D*(iterate p F D n-F)).natDegree≤p+r := by
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ?_
  · exact (natDegree_derivative_le _).trans (by omega)
  · apply natDegree_mul_le.trans
    have hh := (natDegree_sub_le _ _).trans (max_le (iterate_degree p hp F D n) hF)
    omega

section Sampling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block primitive on actual nodal data, including the output at x=1. -/
def sampledPrimitive (p : ℕ) (c : ι → K) (v : ι → K) : K[X] :=
  integrate p (Lagrange.interpolate Finset.univ c v)

/-- A block row at clock x (at x=1 this is the output-weight row). -/
def primitiveRow (p : ℕ) (c : ι → K) (x : K) (i : ι) : K :=
  (integrate p (Lagrange.basis Finset.univ c i)).eval x

omit [CharZero K] in
theorem sampledPrimitive_eval (p : ℕ) (c : ι → K) (v : ι → K) (x : K) :
    (sampledPrimitive p c v).eval x = ∑ i, primitiveRow p c x i * v i := by
  rw [sampledPrimitive, Lagrange.interpolate_apply]
  change ((integrateLinear p) (∑ i, C (v i)*Lagrange.basis Finset.univ c i)).eval x=_
  rw [map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← smul_eq_C_mul, map_smul]
  change (v i • integrate p (Lagrange.basis Finset.univ c i)).eval x=_
  simp [primitiveRow, mul_comm]


omit [CharZero K] in
theorem sampledPrimitive_exact (p : ℕ) (c : ι → K)
    (hc : Function.Injective c) (F : K[X]) (hF : F.natDegree<Fintype.card ι) :
    sampledPrimitive p c (fun i => F.eval (c i)) = integrate p F := by
  unfold sampledPrimitive
  congr 1
  symm
  apply Lagrange.eq_interpolate (fun _ _ _ _ h => hc h)
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hF)

omit [CharZero K] in
/-- All rows corresponding to the clock zero vanish, so every copy of
the origin can share the first stage. -/
theorem primitiveRow_zero (p : ℕ) (c : ι → K) (i : ι) :
    primitiveRow p c 0 i=0 := by
  rw [primitiveRow, ← coeff_zero_eq_eval_zero, coeff_integrate_zero]

omit [CharZero K] in
/-- The block row sums give exactly the stated stage abscissae. -/
theorem primitiveRow_sum (p : ℕ) (hp : 1≤p) (c : ι → K)
    (hc : Function.Injective c) (hcard : 0<Fintype.card ι) (x : K) :
    ∑ i, primitiveRow p c x i = x := by
  have h := sampledPrimitive_eval p c (fun _ => 1) x
  simp only [mul_one] at h
  rw [←h]
  have hh := sampledPrimitive_exact p c hc (1 : K[X]) (by simpa using hcard)
  simp only [eval_one] at hh
  rw [hh]
  have hi : integrate p (1 : K[X])=X := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_integrate_succ]
      cases n with
      | zero => simp [show 0<p by omega]
      | succ n => simp [coeff_X, coeff_one]
  rw [hi, eval_X]


/-- Values produced by the explicit layers: only sampled values of
the polynomial right-hand side, and the previous layer's values, enter. -/
def sampledIterate (p : ℕ) (c : ι → K) (F D : K[X]) : ℕ → ι → K
  | 0 => fun i => F.coeff 0 + F.coeff 1 * c i
  | n+1 => fun i => F.coeff 0 + (sampledPrimitive p c
      (fun j => F.derivative.eval (c j) + D.eval (c j) *
        (sampledIterate p c F D n j - F.eval (c j)))).eval (c i)

omit [CharZero K] in
theorem sampledIterate_exact (p r : ℕ) (hp : 1≤p) (c : ι → K)
    (hc : Function.Injective c) (hcard : p+r<Fintype.card ι)
    (F D : K[X]) (hF : F.natDegree≤p) (hD : D.natDegree≤r) (n : ℕ) :
    sampledIterate p c F D n = fun i => (iterate p F D n).eval (c i) := by
  induction n with
  | zero =>
    funext i
    simp [sampledIterate, iterate, eval_monomial, mul_comm]
  | succ n ih =>
    funext i
    rw [sampledIterate, ih, iterate, eval_add, eval_C]
    have he : (fun j => F.derivative.eval (c j)+D.eval (c j)*
        ((iterate p F D n).eval (c j)-F.eval (c j))) =
        (fun j => (F.derivative+D*(iterate p F D n-F)).eval (c j)) := by
      funext j; simp
    rw [he, sampledPrimitive_exact p c hc _ ((sampled_rhs_degree p r hp F D hF hD n).trans_lt hcard)]

/-- Exact endpoint of the nodal ERK layers, with p−1 layers of
nonconstant stage values (Euler predictor and p−2 corrections).
The output block is the same primitive sampled at 1. -/
theorem sampled_endpoint_exact (p r : ℕ) (hp : 2≤p) (c : ι → K)
    (hc : Function.Injective c) (hcard : p+r<Fintype.card ι)
    (F D : K[X]) (hF : F.natDegree≤p) (hD : D.natDegree≤r) :
    F.coeff 0 + (sampledPrimitive p c
      (fun j => F.derivative.eval (c j) + D.eval (c j) *
        (sampledIterate p c F D (p-2) j - F.eval (c j)))).eval 1 = F.eval 1 := by
  rw [sampledIterate_exact p r (by omega) c hc hcard F D hF hD]
  have he : (fun j => F.derivative.eval (c j)+D.eval (c j)*
      ((iterate p F D (p-2)).eval (c j)-F.eval (c j))) =
      (fun j => (F.derivative+D*(iterate p F D (p-2)-F)).eval (c j)) := by
    funext j; simp
  rw [he, sampledPrimitive_exact p c hc _ ((sampled_rhs_degree p r (by omega) F D hF hD _).trans_lt hcard)]
  have h := exact_tracking p hp F D hF
  have hn : p-1=(p-2)+1 := by omega
  rw [hn, iterate] at h
  simpa only [eval_add, eval_C] using congrArg (fun P : K[X] => P.eval 1) h

end Sampling

end
end RKResearch.Certified.PolynomialTracking
