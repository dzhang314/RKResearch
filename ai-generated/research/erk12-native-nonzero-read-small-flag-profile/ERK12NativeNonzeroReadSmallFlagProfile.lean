module
public import ERK12NativeCompletionReadMultiplier
public import ERK12NativeJacobiResidualCorrection
public import ERKNativeShiftedEulerMonomial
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

/-- Full-support small scalar flag with a nonzero top read.
The actual shift has to be 1; the Jacobi derivative determines
the head up to a fixed-sign polynomial on the open unit interval.
This theorem does not assume that the shift is a model label. -/
theorem nonzero_read_small_scalar_flag_profile
    {M : Finset K} (five : M.card=5) (D : K[X]) (mon : D.Monic)
    (deg : D.natDegree=5) (root : ∀ x ∈ M,D.eval x=0)
    (nonend : ∀ x ∈ M,x ≠ 0 ∧ x ≠ 1) (simple : ∀ x ∈ M,D.derivative.eval x ≠ 0)
    (jacobi : ∀ x ∈ M,x*(1-x)*D.derivative.derivative.eval x+
      (2-4*x)*D.derivative.eval x=0)
    {a : K} {z : K→K} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (zn : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z s)
    (j : ℕ) (js : j<s) (active : (F.liftPoly ((X:K[X])^j)).coeff 4 ≠ 0) :
    a=1 ∧ ∃ R : K[X], R.natDegree ≤ s+1 ∧
      (∀ x ∈ M,R.eval x*z x=x^2*D.derivative.eval x) ∧
      ∃ k : K,k ≠ 0 ∧ ∃ n : ℕ,n ≤ s+3 ∧
        ∀ x ∈ M,(1-x)^2*R.eval x=k*(x-1)^n := by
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
  have const (x : K) (hx : x ∈ M) : g x=t := by
    have eq := hRead x hx
    rw [ht,eval_C] at eq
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
  have dR : (C t*((1-X)*R)).natDegree ≤ 4 := by
    have h1 : (1-X:K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
  have poly : (X-C a)*E=C t*((1-X)*R) := by
    apply equal_poly_of_natDegree_lt_finite_grid M (dP.trans_lt (by omega)) (dR.trans_lt (by omega))
    intro x hx
    have x1 : 1-x ≠ 0 := sub_ne_zero.mpr (nonend x hx).2.symm
    have factor : (1-x)*R.eval x*g x=(x-a)*(2*R.eval x-(1-x)*R.derivative.eval x) := by
      dsimp only [g]
      field_simp [x1,rn x hx] <;> ring
    simp only [E,eval_sub,eval_mul,eval_X,eval_C,eval_one]
    rw [←factor,const x hx]
    ring
  let G := (1-X:K[X])^2*R
  have R0 : R ≠ 0 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<M.card by omega)
    intro rz
    exact rn x hx (by rw [rz,eval_zero])
  have G0 : G ≠ 0 := by
    have x1 : (1-X:K[X]) ≠ 0 := by
      intro h
      have ev := congrArg (fun P : K[X]=>P.eval 0) h
      simpa using ev
    exact mul_ne_zero (pow_ne_zero 2 x1) R0
  have dG : G.natDegree ≤ s+3 := by
    have h1 : (1-X:K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have two := natDegree_pow_le (p:=(1-X:K[X])) (n:=2)
    exact natDegree_mul_le.trans (by omega)
  have diff : G.derivative=-(1-X)*E := by
    dsimp only [G,E]
    rw [derivative_mul,derivative_pow,derivative_sub,derivative_one,derivative_X]
    ring
  have law : (X-C a)*G.derivative=C (-t)*G := by
    calc
      _ = -(1-X)*((X-C a)*E) := by rw [diff]; ring
      _ = C (-t)*G := by rw [poly,map_neg]; dsimp only [G]; ring
  have G1 : G.eval 1=0 := by
    simp only [G,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have a1 : a=1 := (root_of_shifted_euler_eq_shift G0 law G1).symm
  obtain ⟨rep,_⟩ := shifted_euler_forces_single_power a (-t) G G0 law
  refine ⟨a1,R,Rd,rReads,G.leadingCoeff,leadingCoeff_ne_zero.mpr G0,G.natDegree,dG,?_⟩
  intro x _
  have e := congrArg (fun P : K[X]=>P.eval x) rep
  change ((1-X)^2*R).eval x=(C G.leadingCoeff*(X-C a)^G.natDegree).eval x at e
  simpa only [a1,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C] using e

#print axioms nonzero_read_small_scalar_flag_profile
end
end RKResearch.Certified.Graded.ERK12
end
