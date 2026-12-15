module

public import RKCert.ReviewedNative.OriginMomentDifferential
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The origin-moment differential criterion with bounded natural casts

The bounded-cast entry points use the same proof as the
characteristic-zero entry points. Only the casts used by the Cauchy tests,
formal FTC, and local multiplicity argument are assumed.
-/

namespace RKResearch.Certified.Graded.OriginMomentDifferential

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The positive natural scalars through a specified bound are nonzero.
Over a field this is exactly the corresponding finite unit condition. -/
def NatCastsThrough (K : Type*) [Field K] (D : ℕ) : Prop :=
  WindowNatCasts K D

/-- The degree n+1 kernel is zero using the bounded Cauchy cast window. -/
theorem Window.eq_zero_of_lower_degree_of_casts {n : ℕ} {P : K[X]} (H : Window n P)
    (d : P.natDegree ≤ n+1) (hz : NatCastsThrough K (2*n+1)) : P = 0 :=
  H.eq_zero_of_lower_degree_paid d hz

/-- The preserved moment line supplies the second-order differential identity.
No explicit eigenvalue or Jacobi polynomial is needed. -/
theorem Window.exists_differential_scalar_of_casts {n : ℕ} {P : K[X]}
    (H : Window n P) (hp : P ≠ 0) (hz : NatCastsThrough K (2*n+2)) :
    ∃ s : K, (X*(1-X))*P.derivative.derivative = P.derivative + C s*P :=
  H.exists_differential_scalar_paid hp hz

/-- In the regular ODE criterion, only the two casts at an alleged
multiple root are needed; no global injectivity of natural casts is used. -/
theorem derivative_eval_ne_zero_of_regular_eq_of_casts {A B C₀ P : K[X]} {u : K}
    (hp : P ≠ 0) (eq : A*P.derivative.derivative=B*P.derivative+C₀*P)
    (reg : A.eval u ≠ 0) (hu : P.eval u = 0)
    (paid : 1 < P.rootMultiplicity u →
      ((P.rootMultiplicity u : ℕ) : K) ≠ 0 ∧
        ((P.rootMultiplicity u - 1 : ℕ) : K) ≠ 0) :
    P.derivative.eval u ≠ 0 :=
  derivative_eval_ne_zero_of_regular_eq_paid hp eq reg hu paid

/-- A regular root of the moment-window polynomial is simple under the
finite natural cast condition through 2n+2. -/
theorem Window.derivative_eval_ne_zero_of_casts {n : ℕ} {P : K[X]} {u : K}
    (H : Window n P) (hp : P ≠ 0) (hz : NatCastsThrough K (2*n+2))
    (u0 : u ≠ 0) (u1 : u ≠ 1) (hu : P.eval u = 0) :
    P.derivative.eval u ≠ 0 :=
  H.derivative_eval_ne_zero_paid hp hz u0 u1 hu

theorem Window.eval_ne_zero_of_derivative_zero_of_casts {n : ℕ} {P : K[X]} {u : K}
    (H : Window n P) (hp : P ≠ 0) (hz : NatCastsThrough K (2*n+2))
    (u0 : u ≠ 0) (u1 : u ≠ 1) (du : P.derivative.eval u = 0) :
    P.eval u ≠ 0 :=
  fun hu => (H.derivative_eval_ne_zero_of_casts hp hz u0 u1 hu) du

end RKResearch.Certified.Graded.OriginMomentDifferential
