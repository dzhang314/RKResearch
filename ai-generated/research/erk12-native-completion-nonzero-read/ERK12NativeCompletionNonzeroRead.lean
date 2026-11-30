module
public import ERK12NativeCompletionReadMultiplier
public import ERK12NativeJacobiResidualCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem leading_coefficient_jacobi_read_false {R : K[X]} (Rn : R ≠ 0)
    (bad : C 2*R-(1-X)*R.derivative=0) : False := by
  let n := R.natDegree
  have d : R.derivative.coeff n=0 := by
    rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by change n<n+1; omega),zero_mul]
  have x : ((X:K[X])*R.derivative).coeff n=(n:K)*R.coeff n := by
    cases n with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
  have h := congrArg (fun f : K[X]=>f.coeff n) bad
  change (C 2*R-(1-X)*R.derivative).coeff n=(0:K[X]).coeff n at h
  rw [sub_mul,one_mul,coeff_sub,coeff_sub,coeff_C_mul,d,x,coeff_zero] at h
  have eq : (2+(n:K))*R.coeff n=0 := by linear_combination h
  have nz : (2+(n:K)) ≠ 0 := by exact_mod_cast (show 2+n ≠ 0 by omega)
  have lead : R.coeff n ≠ 0 := by
    change R.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr Rn
  exact mul_ne_zero nz lead eq

/-- Full-support small pure completion with a genuinely nonzero
commutator read. Since the new clock is a model node, the
constant-preserving multiplier must be zero there and hence
identically zero. The highest true coefficient rules that out. -/
theorem full_support_small_completion_nonzero_read_false
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (deg : D.natDegree=5) (root : ∀ x ∈ M,D.eval x=0)
    (nonend : ∀ x ∈ M,x ≠ 0 ∧ x ≠ 1) (simple : ∀ x ∈ M,D.derivative.eval x ≠ 0)
    (jacobi : ∀ x ∈ M,x*(1-x)*D.derivative.derivative.eval x+
      (2-4*x)*D.derivative.eval x=0)
    {a : K} (aM : a ∈ M) {z : K→K} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (zn : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z s)
    (j : ℕ) (js : j<s) (active : (F.liftPoly ((X:K[X])^j)).coeff 4 ≠ 0) : False := by
  obtain ⟨R,Rd,rReads⟩ := nonzero_anchored_read_gives_multiplier five D mon deg root F
    (fun x hx=>(nonend x hx).1) j js active
  have rn (x : K) (hx : x ∈ M) : R.eval x ≠ 0 := by
    intro rz
    have e := rReads x hx
    rw [rz,zero_mul] at e
    exact mul_ne_zero (pow_ne_zero 2 (nonend x hx).1) (simple x hx) e.symm
  let g := fun x : K=>(x-a)*(2/(1-x)-R.derivative.eval x/R.eval x)
  have preserved := jacobi_anchored_family_multiplier_preserves five D mon deg root nonend simple
    jacobi hs.1 zn F R Rd rReads
  obtain ⟨H,Hd,hr⟩ := preserved 1 (by simp)
  have hRead (x : K) (hx : x ∈ M) : H.eval x=g x := by simpa only [g,eval_one,mul_one] using hr x hx
  obtain ⟨t, ht⟩ := finite_bounded_polynomial_multiplier_constant M s (by omega) H Hd
    (fun P pd=>by
      obtain ⟨Q,qd,qr⟩ := preserved P pd
      exact ⟨Q,qd,fun x hx=>by rw [hRead x hx]; exact qr x hx⟩)
  have zt : t=0 := by
    have eq := hRead a aM
    rw [ht,eval_C] at eq
    simpa only [g,sub_self,zero_mul] using eq
  have allZero (x : K) (hx : x ∈ M) : g x=0 := by
    have eq := hRead x hx
    rw [ht,eval_C,zt] at eq
    exact eq.symm
  let E := C (2:K)*R-(1-X)*R.derivative
  have dE : E.natDegree ≤ s+1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le ((natDegree_C_mul_le _ _).trans Rd)
    have dy := natDegree_derivative_le R
    have cap := natDegree_mul_le (p:=(1-X:K[X])) (q:=R.derivative)
    have h1 : (1-X:K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    omega
  have dP : ((X-C a)*E).natDegree ≤ 4 := by
    have h := natDegree_mul_le (p:=X-C a) (q:=E)
    rw [natDegree_X_sub_C] at h
    omega
  have vanish : (X-C a)*E=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid M (dP.trans_lt (by omega))
      (by rw [natDegree_zero,five]; decide)
    intro x hx
    have x1 : 1-x ≠ 0 := sub_ne_zero.mpr (nonend x hx).2.symm
    have read := allZero x hx
    have factor : (1-x)*R.eval x*g x=(x-a)*(2*R.eval x-(1-x)*R.derivative.eval x) := by
      dsimp only [g]
      field_simp [x1,rn x hx]
      <;> ring
    simp only [E,eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_zero]
    rw [←factor,read,mul_zero]
  have ez : E=0 := (mul_eq_zero.mp vanish).resolve_left (X_sub_C_ne_zero _)
  exact leading_coefficient_jacobi_read_false (fun e=>rn a aM (by rw [e,eval_zero])) ez

#print axioms full_support_small_completion_nonzero_read_false
end
end RKResearch.Certified.Graded.ERK12
end
