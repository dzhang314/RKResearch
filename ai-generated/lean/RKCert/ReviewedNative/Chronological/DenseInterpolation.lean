module

public import RKCert.ReviewedNative.Chronological.DenseGrade
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Interpolating evaluated time polynomials at fixed distinct sites
is a single fixed scalar linear map. -/
def interpolationOp (s : Finset ι) (x : ι→K) : K[X] →ₗ[K] K[X] :=
  (Lagrange.interpolate s x).comp (LinearMap.pi (fun i => Polynomial.leval (x i)))

theorem interpolationOp_degree (s : Finset ι) (x : ι→K)
    (hx : Set.InjOn x s) (P : K[X]) :
    (interpolationOp s x P).natDegree≤s.card-1 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Lagrange.degree_interpolate_le _ hx

theorem interpolationOp_exact (s : Finset ι) (x : ι→K)
    (hx : Set.InjOn x s) (P : K[X]) (hP : P.natDegree<s.card) :
    interpolationOp s x P=P := by
  unfold interpolationOp
  change Lagrange.interpolate s x (fun i => P.eval (x i)) = P
  symm
  apply Lagrange.eq_interpolate hx
  exact (degree_le_natDegree (p:=P)).trans_lt (by exact_mod_cast hP)

/-- The interpolated RHS has uniformly bounded time degree. -/
theorem interpolation_degree (s : Finset ι) (x : ι→K)
    (hx : Set.InjOn x s) (P : Bivar K) (m : ℕ) :
    ((timeLift (interpolationOp s x) P).coeff m).natDegree≤s.card-1 := by
  rw [timeLift_coeff]
  exact interpolationOp_degree s x hx _

/-- Interpolation of a graded RHS at n distinct clocks preserves the
step coefficients through grade n, even if the full polynomial has
larger time degree. -/
theorem interpolation_rhs_agree (s : Finset ι) (x : ι→K)
    (hx : Set.InjOn x s) (P : Bivar K) (hP : TimeGraded P)
    (hs : 0<s.card) :
    Agree (s.card+1) (timeLift (interpolationOp s x) (Polynomial.X*P))
      (Polynomial.X*P) := by
  intro m hm
  rw [timeLift_coeff]
  apply interpolationOp_exact s x hx
  cases m with
  | zero => simpa using hs
  | succ m =>
    rw [mul_comm,coeff_mul_X]
    exact (hP m).trans_lt (by omega)

/-- The canonical dense residual uses n evaluations of the old
predictor; integration cancels that predictor's derivative, leaving
a correction divisible by h^(k+1). -/
theorem interpolated_residual_valuation [CharZero K]
    (s : Finset ι) (x : ι→K) (hx : Set.InjOn x s) (hs : 0<s.card)
    (k : ℕ) (hk : k≤s.card) (y : FiniteRootedTree→Bivar K)
    (hgrade : ∀ t, TimeGraded (y t))
    (horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (t : FiniteRootedTree) :
    Agree (k+1)
      (timeLift primitive
        (timeLift (interpolationOp s x) (Polynomial.X*TreeCoordinate.field y t)-
          timeLift derivative (y t))) 0 := by
  have H := (interpolation_rhs_agree s x hx _ (graded_field y hgrade t) hs).mono
    (show k+1≤s.card+1 by omega)
  have H' := H.sub (agree_refl (k+1) (timeLift derivative (y t)))
  have hR := H'.trans (predictor_residual k y horder t)
  have hI := hR.timeLift primitive
  intro m hm
  simpa using hI m hm

/-- Exact antiderivative identity for a time-origin-zero predictor. -/
theorem timePrimitive_derivative [CharZero K] (P : Bivar K)
    (h0 : timeEval 0 P=0) :
    timeLift primitive (timeLift derivative P)=P := by
  apply Polynomial.ext
  intro m
  simp only [timeLift_coeff]
  apply primitive_derivative
  have h := congrArg (fun Q : K[X] => Q.coeff m) h0
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

/-- Dense error as the integral of an interpolated residual plus the
Jacobian correction, through the target grade. The Taylor remainder is
discarded only under the proved valuation condition. -/
theorem dense_correction_equation [CharZero K]
    (s : Finset ι) (x : ι→K) (hx : Set.InjOn x s) (hs : 0<s.card)
    (k : ℕ) (_hk : k≤s.card) (hcut : s.card≤2*k+2)
    (y : FiniteRootedTree→Bivar K)
    (hgrade : ∀ t, TimeGraded (y t))
    (horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (hzero : ∀ t, timeEval 0 (y t)=0)
    (t : FiniteRootedTree) :
    let U := fun u => exactTrajectory u-y u
    let S := timeLift (interpolationOp s x) (Polynomial.X*TreeCoordinate.field y t)
    let f := timeLift primitive (S-timeLift derivative (y t))
    Agree (s.card+1) (U t)
      (f+timeLift primitive (Polynomial.X*TreeCoordinate.differential y U t)) := by
  dsimp only
  let U : FiniteRootedTree→Bivar K := fun u => exactTrajectory u-y u
  have hU (u : FiniteRootedTree) : Agree (k+1) (U u) 0 := by
    have hh := (horder u).symm.sub (agree_refl (k+1) (y u))
    rw [sub_self] at hh
    exact hh
  have hY : y+U=exactTrajectory (K:=K) := by funext u; simp [U]
  have hT := (rhs_taylor y U (k+1) hU t).mono (show s.card+1≤2*(k+1)+1 by omega)
  rw [hY,mul_add] at hT
  have hS := interpolation_rhs_agree s x hx _ (graded_field y hgrade t) hs
  have he := hT.trans (hS.symm.add (agree_refl (s.card+1)
    (Polynomial.X*TreeCoordinate.differential y U t)))
  have he' := he.timeLift primitive
  rw [trajectory_integral,timeLift_add] at he'
  have hf := he'.sub (agree_refl (s.card+1) (y t))
  rw [timeLift_sub,timePrimitive_derivative (y t) (hzero t)]
  change Agree (s.card+1) (U t) _
  convert hf using 1
  ring


end
end RKResearch.Certified.Graded.DenseLift
