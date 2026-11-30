module
public import ERK12NativeFiveGridLiftStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
variable {K : Type*} [Field K]

/-- Pure scalar interface earned by a one-extra-row payment.
No method or reverse-order assumption appears here. -/
structure AnchoredDerivativeFamily (M : Finset K) (a : K) (z : K→K) (s : ℕ) where
  liftPoly : K[X]→K[X]
  derivPoly : K[X]→K[X]
  liftDegree : ∀ P : K[X],P.natDegree≤s → (liftPoly P).natDegree≤4
  derivDegree : ∀ P : K[X],P.natDegree≤s → (derivPoly P).natDegree≤s
  liftRead : ∀ P : K[X],P.natDegree≤s → ∀ x∈M,
    x^2*(liftPoly P).eval x=(x-a)*z x*P.eval x
  derivativeRead : ∀ P : K[X],P.natDegree≤s → ∀ x∈M,
    (((X:K[X])^2*liftPoly P).derivative).eval x=z x*(derivPoly P).eval x

theorem anchored_lift_derivative_eval (U : K[X]) (x : K) :
    (((X:K[X])^2*U).derivative).eval x=x*(2*U.eval x+x*U.derivative.eval x) := by
  simp only [derivative_mul,derivative_X_pow,eval_add,eval_mul,eval_pow,eval_X,
    eval_natCast]
  norm_num
  <;> ring

theorem anchored_family_clock_commutator
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x∈M,D.eval x=0)
    {a : K} {z : K→K} {s : ℕ} (F : AnchoredDerivativeFamily M a z s)
    (x0 : ∀ x∈M,x≠0)
    (P : K[X]) (p : P.natDegree≤s) (xp : (X*P).natDegree≤s)
    {x : K} (hx : x∈M) :
    z x*(F.derivPoly (X*P)).eval x=
      x*(z x*(F.derivPoly P).eval x)+(x-a)*z x*P.eval x-
      (F.liftPoly P).coeff 4*(x^2*D.derivative.eval x) := by
  have vp (v : K) (hv : v∈M) :
      (F.liftPoly (X*P)).eval v=v*(F.liftPoly P).eval v := by
    have ea := F.liftRead P p v hv
    have eb := F.liftRead (X*P) xp v hv
    rw [eval_mul,eval_X] at eb
    apply mul_left_cancel₀ (pow_ne_zero 2 (x0 v hv))
    linear_combination eb - v*ea
  have eq := five_grid_anchored_clock_commutator M five D mon Ddeg root
    (F.liftPoly P) (F.liftPoly (X*P)) (F.liftDegree P p) (F.liftDegree (X*P) xp) vp hx
  rw [F.derivativeRead (X*P) xp x hx,F.derivativeRead P p x hx,F.liftRead P p x hx] at eq
  exact eq

#print axioms anchored_family_clock_commutator
end RKResearch.Certified.Graded.ERK12
end
