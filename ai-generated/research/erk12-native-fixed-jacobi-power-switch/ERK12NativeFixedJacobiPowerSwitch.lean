module
public import ERKNativeAnchoredFixedProfilePole
public import ERK12NativeFixedJacobiEndpointDivision
public import ERK12NativeAnchoredDerivativeFamily
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Exact logarithmic derivative identity for the anchored
Jacobi profile. All expressions are cleared at the actual
simple fixed roots. -/
theorem fixed_jacobi_anchored_ratio
    {d : ℕ} {T U : K[X]} {x : K}
    (x1 : x ≠ 1) (root : (fixedCompletionD (K:=K)).eval x=0)
    (rep : (X-C (1:K))^d*U=(fixedCompletionD (K:=K)).derivative-T*fixedCompletionD) :
    (1-x)*((((X:K[X])^2*U).derivative).eval x+T.eval x*(x^2*U.eval x))=
      ((d:K)+2)*(x^2*U.eval x) := by
  let D := fixedCompletionD (K:=K)
  have r : D.eval x=0 := root
  have interp := congrArg (fun V : K[X]=>V.eval x) rep
  change ((X-C (1:K))^d*U).eval x=(D.derivative-T*D).eval x at interp
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,r,mul_zero,sub_zero] at interp
  have deriv := congrArg (fun V : K[X]=>V.derivative.eval x) rep
  change ((X-C (1:K))^d*U).derivative.eval x=(D.derivative-T*D).derivative.eval x at deriv
  simp only [derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_C,sub_zero,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,r,mul_zero,zero_add,mul_one] at deriv
  have raise : (x-1)*((d:K)*(x-1)^(d-1)*U.eval x)=(d:K)*D.derivative.eval x := by
    by_cases zero : d=0
    · simp only [zero,Nat.cast_zero,zero_mul,mul_zero]
    · have ex : (x-1)^(d-1)*(x-1)=(x-1)^d := by
        rw [←pow_succ,show d-1+1=d by omega]
      calc
        _ = (d:K)*(((x-1)^(d-1)*(x-1))*U.eval x) := by ring
        _ = _ := by rw [ex,interp]
  have cleard : (1-x)*(x-1)^d*U.derivative.eval x=
      (1-x)*(D.derivative.derivative.eval x-T.eval x*D.derivative.eval x)+
        (d:K)*D.derivative.eval x := by
    linear_combination (1-x)*deriv + raise
  have jac := fixed_completion_Jacobi_read x root
  change x*(1-x)*D.derivative.derivative.eval x+(2-4*x)*D.derivative.eval x=0 at jac
  rw [anchored_lift_derivative_eval]
  apply mul_left_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr x1))
  linear_combination x^2*cleard + x*jac +
    (2*x*(1-x)+(1-x)*T.eval x*x^2-((d:K)+2)*x^2)*interp

/-- The inverse primitive of any scaled fixed Jacobi profile
has a genuine reciprocal pole after subtraction of an affine
term. Its old reads cannot be an affine multiple of the
profile on even three distinct model nodes. -/
theorem fixed_jacobi_profile_affine_false
    (M S : Finset K) (five : M.card=5) (incl : S ⊆ M) (room : 2<S.card)
    (roots : ∀ x ∈ M,(fixedCompletionD (K:=K)).eval x=0)
    (off : ∀ x ∈ M,x ≠ 0 ∧ x ≠ 1)
    {d : ℕ} (small : d ≤ 2) {k : K} (k0 : k ≠ 0) {z : K→K}
    (readZ : ∀ x ∈ M,(k*(x-1)^d)*z x=x^2*(fixedCompletionD (K:=K)).derivative.eval x)
    {f Q : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (Qd : Q.natDegree ≤ 1)
    (value : ∀ x ∈ M,(primitive f).eval x=z x)
    (reads : ∀ x ∈ S,f.eval x=z x*Q.eval x) : False := by
  let D := fixedCompletionD (K:=K)
  obtain ⟨T,U,Td,Ud,rep⟩ := fixed_jacobi_reciprocal_power_quotient (K:=K) d small
  let V : K[X] := C k⁻¹*U
  have Vd : V.natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans Ud
  have ur (x : K) (xm : x ∈ M) : (x-1)^d*U.eval x=D.derivative.eval x := by
    have e := congrArg (fun P : K[X]=>P.eval x) rep
    change ((X-C (1:K))^d*U).eval x=(D.derivative-T*D).eval x at e
    have same : D.eval x=0 := roots x xm
    simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,same,mul_zero,sub_zero] using e
  have lift (x : K) (xm : x ∈ M) : z x=x^2*V.eval x := by
    have h := readZ x xm
    change (k*(x-1)^d)*z x=x^2*D.derivative.eval x at h
    apply mul_left_cancel₀ (mul_ne_zero k0 (pow_ne_zero _ (sub_ne_zero.mpr (off x xm).2)))
    simp only [V,eval_mul,eval_C]
    calc
      _ = x^2*D.derivative.eval x := h
      _ = x^2*((x-1)^d*U.eval x) := by rw [ur x xm]
      _ = _ := by
        rw [show k*(x-1)^d*(x^2*(k⁻¹*U.eval x))=
          (k*k⁻¹)*(x^2*((x-1)^d*U.eval x)) by ring,mul_inv_cancel₀ k0,one_mul]
  have inv := paid_anchored_primitive_inverse_is_derivative M five
    (fun x hx=>(off x hx).1) fd f0 Vd (fun x xm=>(value x xm).trans (lift x xm))
  have Z0 (x : K) (xm : x ∈ M) : z x ≠ 0 := by
    intro zero
    have h := readZ x xm
    rw [zero,mul_zero] at h
    exact mul_ne_zero (pow_ne_zero _ (off x xm).1)
      (fixed_completion_D_simple x (roots x xm)) h.symm
  have h (x : K) (hx : x ∈ S) : (x-1)*(Q+T).eval x=-((d:K)+2) := by
    have xm := incl hx
    have rat := fixed_jacobi_anchored_ratio (off x xm).2 (roots x xm) rep
    have scaled : f.eval x=k⁻¹*(((X:K[X])^2*U).derivative).eval x := by
      rw [inv,show (X:K[X])^2*V=C k⁻¹*((X:K[X])^2*U) by dsimp only [V]; ring,
        derivative_C_mul,eval_mul,eval_C]
    have val : z x=k⁻¹*(x^2*U.eval x) := by
      rw [lift x xm]
      simp only [V,eval_mul,eval_C]
      ring
    apply mul_left_cancel₀ (Z0 x xm)
    rw [eval_add]
    linear_combination -k⁻¹*rat-(x-1)*(reads x hx)+(x-1)*scaled+
      ((x-1)*T.eval x+((d:K)+2))*val
  have denom : (d:K)+2 ≠ 0 := by exact_mod_cast (show d+2 ≠ 0 by omega)
  exact affine_reciprocal_grid_false S room 1 (-((d:K)+2)) (neg_ne_zero.mpr denom)
    (Q+T) (natDegree_add_le_of_degree_le Qd Td) h

#print axioms fixed_jacobi_anchored_ratio
#print axioms fixed_jacobi_profile_affine_false
end
end RKResearch.Certified.Graded.ERK12
end
