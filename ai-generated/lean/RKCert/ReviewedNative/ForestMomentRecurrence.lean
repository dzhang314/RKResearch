module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ForestMomentRecurrence
open Polynomial
open scoped Polynomial BigOperators
variable {R : Type*} [CommRing R]

/-- Euler derivative, which multiplies each coefficient by its grade. -/
noncomputable def euler (f : R[X]) : R[X] := X * derivative f

theorem coeff_euler (f : R[X]) (n : ℕ) :
    (euler f).coeff n = (n : R)*f.coeff n := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_X_mul, coeff_derivative, mul_comm]; simp

theorem euler_mul (f g : R[X]) :
    euler (f*g)=euler f*g+f*euler g := by
  rw [euler, derivative_mul]
  unfold euler
  ring

/-- A certificate modulo X^N for the logarithmic derivative needs no
division. Such certificates compose multiplicatively. -/
theorem log_mul (N : ℕ) (f g l m : R[X])
    (hf : (X : R[X])^N ∣ euler f-f*l)
    (hg : (X : R[X])^N ∣ euler g-g*m) :
    (X : R[X])^N ∣ euler (f*g)-(f*g)*(l+m) := by
  rw [euler_mul]
  have h : euler f*g+f*euler g-f*g*(l+m) =
      (euler f-f*l)*g+f*(euler g-g*m) := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hf g) (dvd_mul_of_dvd_right hg f)

/-- The logarithmic derivative of a forest product is the sum of its
branch logarithmic derivatives, to the same truncation depth. -/
theorem log_prod {ι : Type*} (s : Finset ι) (N : ℕ)
    (f l : ι → R[X])
    (h : ∀ i ∈ s, (X : R[X])^N ∣ euler (f i)-f i*l i) :
    (X : R[X])^N ∣ euler (∏ i ∈ s, f i)-
      (∏ i ∈ s, f i)*(∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euler]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact log_mul N _ _ _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Coefficients of the finite forest product satisfy the convolution
recurrence at every grade below the certified cutoff. -/
theorem log_coeff (N n : ℕ) (f l : R[X])
    (h : (X : R[X])^N ∣ euler f-f*l) (hn : n < N) :
    (n : R)*f.coeff n =
      ∑ ij ∈ Finset.antidiagonal n, f.coeff ij.1*l.coeff ij.2 := by
  have hz := (X_pow_dvd_iff.mp h) n hn
  rw [coeff_sub, coeff_euler, coeff_mul, sub_eq_zero] at hz
  exact hz

theorem euler_monomial_subst (q : R) (d : ℕ) :
    euler (C q*X^d)=C (d : R)*(C q*X^d) := by
  cases d with
  | zero => simp [euler]
  | succ d =>
    rw [euler, derivative_C_mul_X_pow, Nat.succ_sub_one, map_mul, pow_succ]
    ring

/-- The Euler chain rule at q X^d gives the degree multiplier d. -/
theorem euler_comp_monomial (f : R[X]) (q : R) (d : ℕ) :
    euler (f.comp (C q*X^d)) =
      C (d : R)*(euler f).comp (C q*X^d) := by
  let g : R[X] := C q*X^d
  change euler (f.comp g) = C (d : R)*(euler f).comp g
  calc
    _ = euler g * (derivative f).comp g := by
      simp only [euler, derivative_comp, mul_assoc]
    _ = _ := by
      rw [show euler g = C (d : R)*g from euler_monomial_subst q d,
        euler, mul_comp, X_comp, mul_assoc]

/-- Substitute the weighted branch q X^d in a certified local
logarithmic derivative. Its cutoff is multiplied by d. -/
theorem log_comp_monomial (N d : ℕ) (q : R) (f l : R[X])
    (h : (X : R[X])^N ∣ euler f-f*l) :
    (X : R[X])^(d*N) ∣
      euler (f.comp (C q*X^d))-
        f.comp (C q*X^d)*(C (d : R)*l.comp (C q*X^d)) := by
  obtain ⟨k,hk⟩ := h
  let g : R[X] := C q*X^d
  change (X : R[X])^(d*N) ∣ euler (f.comp g)-f.comp g*(C (d : R)*l.comp g)
  have he : euler (f.comp g)=C (d : R)*(euler f).comp g :=
    euler_comp_monomial f q d
  have hc := congrArg (fun z : R[X] => z.comp g) hk
  simp only [sub_comp,mul_comp,pow_comp,X_comp] at hc
  rw [he, show C (d : R)*(euler f).comp g-f.comp g*(C (d : R)*l.comp g) =
      C (d : R)*((euler f).comp g-f.comp g*l.comp g) by ring, hc]
  refine ⟨C (d : R)*(C q)^N*k.comp g, ?_⟩
  simp only [g, mul_pow, ← pow_mul]
  ring

/-- The local logarithmic derivative certificate is exactly a finite
set of coefficient identities, valid over an arbitrary commutative ring. -/
theorem log_iff (N : ℕ) (f l : R[X]) :
    (X : R[X])^N ∣ euler f-f*l ↔
      ∀ n < N, (n : R)*f.coeff n =
        ∑ ij ∈ Finset.antidiagonal n, f.coeff ij.1*l.coeff ij.2 := by
  rw [X_pow_dvd_iff]
  simp only [coeff_sub, coeff_euler, coeff_mul, sub_eq_zero]

private theorem coeff_monomial_uniform (n m : ℕ) (a : R) :
    (monomial m a).coeff n = if n=m then a else 0 := by
  by_cases h : n=m
  · subst n
    simp [coeff_monomial_same]
  · rw [coeff_monomial_of_ne a h, if_neg h]

/-- A finite coefficient sequence can be represented by its polynomial
truncation, with no conditions imposed on omitted coefficients. -/
noncomputable def trunc (N : ℕ) (a : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range N, monomial i (a i)

theorem coeff_trunc (N n : ℕ) (a : ℕ → R) :
    (trunc N a).coeff n = if n < N then a n else 0 := by
  classical
  rw [trunc, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial_uniform]
  simp [Finset.mem_range]

/-- Weighted substitution and forest multiplication reduce global
logarithmic certificates to a single local coefficient identity.
The positive branch grades ensure that the same truncation suffices. -/
theorem forest_log {ι : Type*} (s : Finset ι) (N : ℕ)
    (f l : R[X]) (d : ι → ℕ) (q : ι → R)
    (hd : ∀ i ∈ s, 0 < d i)
    (h : (X : R[X])^N ∣ euler f-f*l) :
    (X : R[X])^N ∣
      euler (∏ i ∈ s, f.comp (C (q i)*X^(d i))) -
      (∏ i ∈ s, f.comp (C (q i)*X^(d i))) *
        (∑ i ∈ s, C (d i : R)*l.comp (C (q i)*X^(d i))) := by
  apply log_prod
  intro i hi
  exact dvd_trans (pow_dvd_pow _ (by
    simpa using Nat.mul_le_mul_right N (show 1 ≤ d i from hd i hi)))
    (log_comp_monomial N (d i) (q i) f l h)

/-- Every forest coefficient is obtained from the same convolution
with the sum of weighted local logarithmic derivatives. -/
theorem forest_coeff {ι : Type*} (s : Finset ι) (N n : ℕ)
    (f l : R[X]) (d : ι → ℕ) (q : ι → R)
    (hd : ∀ i ∈ s, 0 < d i)
    (h : (X : R[X])^N ∣ euler f-f*l) (hn : n < N) :
    let F := ∏ i ∈ s, f.comp (C (q i)*X^(d i))
    let L := ∑ i ∈ s, C (d i : R)*l.comp (C (q i)*X^(d i))
    (n : R)*F.coeff n =
      ∑ ij ∈ Finset.antidiagonal n, F.coeff ij.1*L.coeff ij.2 := by
  exact log_coeff N n _ _ (forest_log s N f l d q hd h) hn

/-- The q X^d substitution makes the local log coefficient sparse:
only powers k for which d*k = n can contribute. -/
theorem coeff_weighted_log (N n d : ℕ) (q : R) (a : ℕ → R) :
    (C (d : R)*(trunc N a).comp (C q*X^d)).coeff n =
      ∑ k ∈ Finset.range N, if n=d*k then (d : R)*a k*q^k else 0 := by
  rw [trunc, sum_comp, Finset.mul_sum, ← lcoeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [lcoeff_apply, monomial_comp, mul_pow, ← pow_mul, ← C_pow]
  simp only [coeff_C_mul, coeff_X_pow]
  split <;> simp_all; ring

/-- For the entire forest logarithmic derivative, the same sparsity
holds branch by branch. In particular, at grades below 2d a branch of
grade d contributes only its first local coefficient. -/
theorem forest_log_coeff {ι : Type*} (s : Finset ι) (N n : ℕ)
    (d : ι → ℕ) (q : ι → R) (a : ℕ → R) :
    (∑ i ∈ s, C (d i : R)*(trunc N a).comp (C (q i)*X^(d i))).coeff n =
      ∑ i ∈ s, ∑ k ∈ Finset.range N,
        if n=d i*k then (d i : R)*a k*(q i)^k else 0 := by
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_weighted_log]

/-- Finite convolution in the usual indexed form with the constant
log coefficient omitted. -/
theorem log_coeff_range (N n : ℕ) (f l : R[X])
    (h : (X : R[X])^N ∣ euler f-f*l) (hn : n < N)
    (hl : l.coeff 0 = 0) :
    (n : R)*f.coeff n =
      ∑ k ∈ Finset.range n, f.coeff (n-(k+1))*l.coeff (k+1) := by
  rw [log_coeff N n f l h hn,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun ij => f.coeff ij.1*l.coeff ij.2)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp [hl]

/-- Check the local (truncated) logarithmic series from coefficient
identities alone. This applies equally to geometric and inverse
squared-factorial branch multiplicities. -/
theorem trunc_log (N : ℕ) (a b : ℕ → R)
    (h : ∀ n < N, (n : R)*a n =
      ∑ ij ∈ Finset.antidiagonal n, a ij.1*b ij.2) :
    (X : R[X])^N ∣ euler (trunc N a)-(trunc N a)*(trunc N b) := by
  rw [log_iff]
  intro n hn
  rw [coeff_trunc, if_pos hn, h n hn]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]

/-- The coefficient recursion for the local logarithmic derivative
requires only ring operations when the original constant is one.
This is the recurrence used for both normalizations. -/
theorem trunc_log_recursive (N : ℕ) (a b : ℕ → R)
    (ha : a 0 = 1) (hb : b 0 = 0)
    (h : ∀ n, n+1 < N →
      b (n+1) = ((n+1 : ℕ) : R)*a (n+1) -
        ∑ k ∈ Finset.range n, a (n-k)*b (k+1)) :
    (X : R[X])^N ∣ euler (trunc N a)-(trunc N a)*(trunc N b) := by
  apply trunc_log
  intro n hn
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij => a ij.1*b ij.2)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [hb, mul_zero, add_zero]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ]
    have h' := h n hn
    simp only [Nat.sub_self, ha, one_mul] at *
    have he : ∀ k ∈ Finset.range n, n+1-(k+1)=n-k := by
      intro k _
      omega
    rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => a z*b (k+1)) (he k hk))]
    rw [h']
    ring

/-- At a positive grade below twice the branch grade there are no
higher multiplicity contributions. This is the reason the algorithm
only explicitly enumerates trees through half the target grade. -/
theorem coeff_weighted_log_first (N n d : ℕ) (q : R) (a : ℕ → R)
    (hN : 1 < N) (hn : 0 < n) (hd : n < 2*d) :
    (C (d : R)*(trunc N a).comp (C q*X^d)).coeff n =
      if n=d then (d : R)*a 1*q else 0 := by
  rw [coeff_weighted_log]
  rw [Finset.sum_eq_single (1 : ℕ)]
  · simp
  · intro k _ hk
    have hne : n ≠ d*k := by
      intro h
      cases k with
      | zero => simp at h; omega
      | succ k =>
        have hk' : 2 ≤ k+1 := by omega
        have hh := Nat.mul_le_mul_left d hk'
        omega
    simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr hN)).elim

/-- Product of monomials adds grades and multiplies weights. -/
theorem prod_monomial {ι : Type*} (s : Finset ι) (d : ι → ℕ) (q : ι → R) :
    (∏ i ∈ s, monomial (d i) (q i)) =
      monomial (∑ i ∈ s, d i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi,
      Finset.prod_insert hi, monomial_mul_monomial]

theorem trunc_weighted (N d : ℕ) (q : R) (a : ℕ → R) :
    (trunc N a).comp (C q*X^d) =
      ∑ k : Fin N, monomial (d*k.val) (a k.val*q^k.val) := by
  rw [trunc, sum_comp, Fin.sum_univ_eq_sum_range (f := fun k : ℕ => (monomial (d*k) (a k*q^k) : R[X]))]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_comp, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc,
    ← map_mul, C_mul_X_pow_eq_monomial]

/-- The product coefficient is exactly the sum over all choices of
branch multiplicities with the required total grade. Thus the
logarithmic recurrence evaluates the multiset sum, not ordered forests. -/
theorem forest_multiplicities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N n : ℕ) (d : ι → ℕ) (q : ι → R) (a : ℕ → R) :
    (∏ i, (trunc N a).comp (C (q i)*X^(d i))).coeff n =
      ∑ k : ι → Fin N, if n=∑ i, d i*(k i).val then
        ∏ i, a (k i).val*(q i)^(k i).val else 0 := by
  classical
  simp only [trunc_weighted]
  rw [Fintype.prod_sum, ← lcoeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [lcoeff_apply, prod_monomial, coeff_monomial_uniform]

end RKResearch.Certified.ForestMomentRecurrence
