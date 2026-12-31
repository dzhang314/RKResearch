module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKCert.ReviewedNative.PositiveMomentQuadratic
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positivity of the moment functional on squares of degree below d
excludes every nonnegative monic quadratic factor of an orthogonal
polynomial of degree d. Only paid moments of degree at most 2d−2
enter the positivity premise. -/
theorem no_nonnegative_quadratic (J : K[X] →ₗ[K] K) (P : K[X]) (d : ℕ)
    (hp : P ≠ 0) (hd : P.natDegree = d)
    (pos : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < d → 0 < J (Q^2))
    (orth : ∀ Q : K[X], Q.natDegree < d → J (P*Q) = 0)
    (a b : K) (hb : 0 ≤ b) :
    ¬ ((X-C a)^2+C b ∣ P) := by
  rintro ⟨Q, hQ⟩
  let F : K[X] := (X-C a)^2+C b
  have hfdeg : F.natDegree = 2 := by
    dsimp [F]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_pow,natDegree_X_sub_C,natDegree_C]; decide),
      Polynomial.natDegree_pow,natDegree_X_sub_C]
  have hf : F ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hfdeg
    omega
  have hq : Q ≠ 0 := by
    intro hz
    exact hp (by rw [hQ,hz,mul_zero])
  change P = F*Q at hQ
  have hdeg := hd
  rw [hQ,natDegree_mul hf hq,hfdeg] at hdeg
  have hqdeg : Q.natDegree < d := by omega
  have hL : (X-C a)*Q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hq
  have hLdeg : ((X-C a)*Q).natDegree < d := by
    rw [natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C]
    omega
  have hpos := pos ((X-C a)*Q) hL hLdeg
  have hposQ := pos Q hq hqdeg
  have hzero := orth Q hqdeg
  have he : P*Q = ((X-C a)*Q)^2+C b*Q^2 := by rw [hQ]; dsimp [F]; ring
  rw [he,map_add,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul] at hzero
  linarith [mul_nonneg hb hposQ.le]

/-- In particular no square of a real linear factor can divide P. -/
theorem no_repeated_linear_factor (J : K[X] →ₗ[K] K) (P : K[X]) (d : ℕ)
    (hp : P ≠ 0) (hd : P.natDegree = d)
    (pos : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < d → 0 < J (Q^2))
    (orth : ∀ Q : K[X], Q.natDegree < d → J (P*Q) = 0)
    (a : K) : ¬ ((X-C a)^2 ∣ P) := by
  simpa using no_nonnegative_quadratic J P d hp hd pos orth a 0 le_rfl

/-- All roots in the coefficient field are simple, without any
completeness or splitting hypothesis. -/
theorem roots_nodup (J : K[X] →ₗ[K] K) (P : K[X]) (d : ℕ)
    (hp : P ≠ 0) (hd : P.natDegree = d)
    (pos : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < d → 0 < J (Q^2))
    (orth : ∀ Q : K[X], Q.natDegree < d → J (P*Q) = 0) :
    P.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro a
  rw [count_roots]
  by_contra! h
  exact no_repeated_linear_factor J P d hp hd pos orth a
    ((le_rootMultiplicity_iff hp).mp (by omega : 2 ≤ P.rootMultiplicity a))

end RKCert.ReviewedNative.PositiveMomentQuadratic
