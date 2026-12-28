module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.Basic

@[expose] public section

namespace RKResearch.Certified

/-- A backwards zero-propagation rule for an eventually zero sequence. -/
theorem eventual_zero_of_backward_step {A : Type*} [Zero A] (f : ℕ → A) (r N : ℕ)
    (h : ∀ n ≥ r, f (n+1)=0 → f n=0) (hz : ∀ n ≥ N, f n=0) :
    ∀ n ≥ r, f n=0 := by
  have back (k : ℕ) : ∀ n ≥ r, f (n+k)=0 → f n=0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn he
      apply h n hn
      exact ih (n+1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using he)
  intro n hn
  exact back N n hn (hz (n+N) (by omega))

/-- An eventually zero scalar sequence with a first-order commutator
recurrence vanishes at every index where the recurrence starts, unless
the scalar difference itself is zero. -/
theorem scalar_commutator_tail {K : Type*} [CommRing K] [IsDomain K]
    (a : ℕ → K) (d : K) (r N : ℕ)
    (h : ∀ m ≥ r, d * a m = (m : K) * a (m+1))
    (hzero : ∀ m ≥ N, a m = 0) :
    d * a r = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  have hz := eventual_zero_of_backward_step a r N
    (fun m hm hn => by
      have he := h m hm
      rw [hn, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hd) hzero
  rw [hz r le_rfl, mul_zero]

/-- A diagonal commutator acts by scalar multiplication on each matrix
entry. Eventual nilpotence of the power sequence therefore allows the
tail recurrence to imply the vanishing of its next power. This version
needs no spectral theorem, and the only characteristic hypothesis is
that the starting integer is nonzero in the coefficient field. -/
theorem nilpotent_commutator_tail {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] (x : ι → K) (B : Matrix ι ι K)
    (r N : ℕ) (hr : (r : K) ≠ 0)
    (hnil : B ^ N = 0)
    (h : ∀ m ≥ r,
      Matrix.diagonal x * B^m - B^m * Matrix.diagonal x =
        (m : K) • B^(m+1)) :
    B^(r+1) = 0 := by
  ext i j
  have hentry (m : ℕ) (hm : m ≥ r) :
      (x i - x j) * (B^m) i j = (m : K) * (B^(m+1)) i j := by
    have he := congrFun (congrFun (h m hm) i) j
    simpa [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, sub_mul, mul_comm ((B^m) i j) (x j)] using he
  have hz (m : ℕ) (hm : N ≤ m) : (B^m) i j = 0 := by
    rw [show m = N + (m-N) by omega, pow_add, hnil, zero_mul]
    rfl
  have hkill := scalar_commutator_tail (fun m => (B^m) i j) (x i - x j) r N hentry hz
  have he := hentry r le_rfl
  rw [hkill] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hr


/-- Leibniz's rule for the matrix commutator in the special case
where its value on \(B\) equals \(B^2\). -/
theorem commutator_power_of_square {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (X B : Matrix ι ι K)
    (h : X * B - B * X = B^2) (m : ℕ) :
    X * B^m - B^m * X = (m : K) • B^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      X * B^(m+1) - B^(m+1) * X =
          (X * B^m - B^m * X) * B + B^m * (X * B - B * X) := by
            rw [pow_succ, sub_mul, mul_sub]
            simp only [mul_assoc]
            exact (sub_add_sub_cancel _ _ _).symm
      _ = ((m : K) • B^(m+1)) * B + B^m * B^2 := by rw [ih, h]
      _ = ((m+1 : ℕ) : K) • B^(m+1+1) := by
        rw [smul_mul_assoc, ← pow_succ, ← pow_add, Nat.cast_succ, add_smul, one_smul]

/-- A nilpotent matrix whose commutator with a diagonal matrix is
its square is square-zero over any integral domain, in every
characteristic. -/
theorem nilpotent_square_of_diagonal_commutator {K ι : Type*}
    [CommRing K] [IsDomain K] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (B : Matrix ι ι K) (N : ℕ) (hnil : B^N=0)
    (h : Matrix.diagonal x * B - B * Matrix.diagonal x = B^2) :
    B^2 = 0 := by
  exact nilpotent_commutator_tail x B 1 N (by simp) hnil
    (fun m _ => commutator_power_of_square _ B h m)


/-- Strict lower triangularity kills every matrix power at the
stated distance from the diagonal, over an arbitrary commutative ring. -/
theorem strictLower_pow_zero {K : Type*} [CommRing K] {s : ℕ}
    (B : Matrix (Fin s) (Fin s) K)
    (h : ∀ i j, i ≤ j → B i j=0) (n : ℕ) (i j : Fin s)
    (hij : i.val < j.val+n) : (B^n) i j=0 := by
  induction n generalizing i j with
  | zero =>
    have hne : i ≠ j := by intro he; subst j; omega
    simp [hne]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkj : k ≤ j
    · rw [h k j hkj, mul_zero]
    · rw [ih i k (by omega), zero_mul]

/-- Weak lower triangularity is enough for square zero when the
commutator residual is zero. The diagonal equation first forces a
zero diagonal, so the preceding strict-lower lemma applies. -/
theorem lower_square_of_diagonal_commutator {K : Type*}
    [CommRing K] [IsDomain K] {s : ℕ} (x : Fin s → K)
    (B : Matrix (Fin s) (Fin s) K)
    (htri : ∀ i j, i < j → B i j=0)
    (h : Matrix.diagonal x * B - B * Matrix.diagonal x = B^2) :
    B^2=0 := by
  have hdiag (i : Fin s) : B i i = 0 := by
    have he := congrFun (congrFun h i) i
    have hz : (B^2) i i = 0 := by
      simpa [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        mul_comm (x i) (B i i)] using he.symm
    rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).elim id id
    · intro k _ hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · rw [htri k i hl, mul_zero]
      · rw [htri i k hl, zero_mul]
    · simp
  have hstrict (i j : Fin s) (hij : i ≤ j) : B i j=0 :=
    by
      rcases lt_or_eq_of_le hij with hl|he
      · exact htri i j hl
      · subst j; exact hdiag i
  have hnil : B^s = 0 := by
    ext i j
    exact strictLower_pow_zero B hstrict s i j (by omega)
  exact nilpotent_square_of_diagonal_commutator x B s hnil h

end RKResearch.Certified
