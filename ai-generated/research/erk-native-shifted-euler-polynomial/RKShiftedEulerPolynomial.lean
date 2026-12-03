module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharZero.Defs

@[expose] public section

/-! # A nonzero shifted Euler eigenpolynomial has only its centre as a root -/
namespace RKCert.Forward.ShiftedEuler

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

private theorem euler_coeff (G : K[X]) (eigval : K)
    (eq : X*G.derivative=C eigval*G) (k : ℕ) :
    G.coeff k*(k:K)=eigval*G.coeff k := by
  have paid := congrArg (fun P : K[X]=>P.coeff k) eq
  cases k with
  | zero =>
    simpa only [coeff_X_mul_zero,coeff_C_mul,Nat.cast_zero,mul_zero] using paid
  | succ k =>
    simpa only [Nat.succ_eq_add_one,coeff_X_mul,coeff_derivative,coeff_C_mul,
      Nat.cast_add,Nat.cast_one] using paid

/-- Characteristic zero permits at most one occupied degree in a
nonzero polynomial with an ordinary Euler eigenvalue. -/
theorem euler_monomial [CharZero K] {G : K[X]} {eigval : K}
    (nz : G≠0) (eq : X*G.derivative=C eigval*G) :
    ∃ n : ℕ, ∃ g : K, g≠0 ∧ G=monomial n g := by
  have top : G.coeff G.natDegree≠0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  have scale (k : ℕ) (kn : G.coeff k≠0) : (k:K)=eigval := by
    apply mul_right_cancel₀ kn
    exact (mul_comm _ _).trans (euler_coeff G eigval eq k)
  refine ⟨G.natDegree,G.coeff G.natDegree,top,?_⟩
  ext k
  by_cases e : k=G.natDegree
  · subst k
    simp
  · have hzero : G.coeff k=0 := by
      by_contra kn
      exact e (Nat.cast_inj.mp ((scale k kn).trans (scale G.natDegree top).symm))
    rw [hzero,coeff_monomial_of_ne _ e]

/-- No algebraic closure, positivity, or split polynomial is required:
every root of this shifted Euler polynomial equals the centre. -/
theorem root_eq_centre [CharZero K] {F : K[X]} {a eigval x : K}
    (nz : F≠0) (eq : (X-C a)*F.derivative=C eigval*F) (root : F.eval x=0) :
    x=a := by
  let G : K[X] := F.comp (X+C a)
  have gn : G≠0 := comp_X_add_C_ne_zero_iff.mpr nz
  have eig : X*G.derivative=C eigval*G := by
    have h := congrArg (fun P : K[X]=>P.comp (X+C a)) eq
    simpa [G,derivative_comp,mul_comp,sub_comp] using h
  have rootG : G.eval (x-a)=0 := by
    simpa [G,eval_comp] using root
  obtain ⟨n,g,gnz,shape⟩ := euler_monomial gn eig
  rw [shape,eval_monomial] at rootG
  by_contra off
  exact (mul_ne_zero gnz (pow_ne_zero _ (sub_ne_zero.mpr off))) rootG

/-- Two distinct roots are enough to refute the paid one-free
first-order polynomial relation. -/
theorem two_distinct_roots_false [CharZero K] {F : K[X]} {a eigval x y : K}
    (nz : F≠0) (eq : (X-C a)*F.derivative=C eigval*F)
    (rootX : F.eval x=0) (rootY : F.eval y=0) (distinct : x≠y) : False :=
  distinct ((root_eq_centre nz eq rootX).trans (root_eq_centre nz eq rootY).symm)

#print axioms euler_monomial
#print axioms root_eq_centre
#print axioms two_distinct_roots_false

end RKCert.Forward.ShiftedEuler
end
