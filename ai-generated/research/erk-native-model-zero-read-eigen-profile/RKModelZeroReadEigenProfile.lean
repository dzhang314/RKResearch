module

public import RKModelPrimitiveCommutator
public import RKZeroReadPolynomialEigenline
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Actual zero-read eigenvectors on the anchored grid are monomials -/
namespace RKCert.Forward.ModelPrimitive

open Polynomial RKCert.Forward.ZeroReadEigenline
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The top-slot-zero eigenrelation of the actual sampled inverse
primitive pins the shift to zero and the original sample profile
to a nonzero monomial. All clocks are virtual model sample points. -/
theorem actual_zero_read_eigen_profile (n1 : 1≤n)
    (c z : Fin (n+1) → K) (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0)
    (D : K[X]) (Dmonic : D.Monic) (Ddeg : D.natDegree=n+1)
    (roots : ∀ i,D.eval (c i)=0) (a eigval : K) (eigNZ : eigval≠0) (zn : z≠0)
    (top : (modelInterpolant c (fun i=>(c i-a)*z i)).coeff n=0)
    (eigen : ∀ i,differentiateModel c (fun j=>(c j-a)*z j) i=eigval*z i) :
    a=0 ∧ ∃ e : ℕ, ∃ g : K,g≠0 ∧ ∀ i,z i=g*(c i)^(e+1) := by
  let w : Fin (n+1)→K := fun i=>(c i-a)*z i
  let U := modelInterpolant c z
  let G := modelInterpolant c w
  have zeval (i : Fin (n+1)) : z i=(c i)^2*U.eval (c i) := by
    rw [show U.eval (c i)=z i/(c i)^2 from modelInterpolant_eval c z distinct i,
      ←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (nonzero i))]
  have Un : U≠0 := by
    intro hu
    apply zn
    funext i
    simp only [zeval i,hu,eval_zero,mul_zero,Pi.zero_apply]
  have Gn : G≠0 := by
    intro hg
    apply zn
    funext i
    have e := eigen i
    change (((X : K[X])^2)*G).derivative.eval (c i)=eigval*z i at e
    rw [hg,mul_zero,derivative_zero,eval_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left eigNZ
  have shift : w=(fun j=>c j*z j)-a•z := by
    funext i
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul]
  have reduction : G=(X-C a)*U-C (U.coeff n)*D := by
    change modelInterpolant c w=_
    rw [shift,map_sub,map_smul,modelInterpolant_mark c z distinct D Dmonic Ddeg roots]
    change X*U-C (U.coeff n)*D-a•U=_
    rw [smul_eq_C_mul]
    ring
  have ge (i : Fin (n+1)) : G.eval (c i)=(c i-a)*U.eval (c i) := by
    simp only [reduction,eval_sub,eval_mul,eval_X,eval_C,roots,mul_zero,sub_zero]
  have Ud : U.natDegree≤n := modelInterpolant_deg c z distinct
  have Gd : G.natDegree≤n := modelInterpolant_deg c w distinct
  let T : K[X] := C (2-eigval)*G+X*G.derivative-C (eigval*a)*U
  have XGd : (X*G.derivative).natDegree≤n := by
    have h := natDegree_derivative_le G
    have g' : G.derivative.natDegree≤n-1 := by omega
    have d := natDegree_mul_le_of_le (natDegree_X (R:=K)).le g'
    omega
  have Td : T.natDegree≤n := by
    have addDeg : (C (2-eigval)*G+X*G.derivative).natDegree≤n :=
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans Gd) XGd
    have subDeg : (C (eigval*a)*U).natDegree≤n := (natDegree_C_mul_le _ _).trans Ud
    simpa only [T,max_self] using natDegree_sub_le_of_le addDeg subDeg
  have diffEval (x : K) :
      (((X : K[X])^2)*G).derivative.eval x=
        x*(2*G.eval x+x*G.derivative.eval x) := by
    simp only [derivative_mul,derivative_X_pow,eval_add,eval_mul,eval_pow,eval_C,
      eval_X,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    ring
  have Te (i : Fin (n+1)) : T.eval (c i)=0 := by
    have h := eigen i
    change (((X : K[X])^2)*G).derivative.eval (c i)=eigval*z i at h
    rw [diffEval,zeval i] at h
    have lower : 2*G.eval (c i)+c i*G.derivative.eval (c i)=eigval*c i*U.eval (c i) := by
      apply mul_left_cancel₀ (nonzero i)
      linear_combination h
    simp only [T,eval_sub,eval_add,eval_mul,eval_C,eval_X]
    linear_combination lower-eigval*ge i
  have TZ : T=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero T distinct Te
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le Td)
  obtain ⟨a0,e,g,gn,shape⟩ :=
    zero_read_eigen_monomial Un Gn eigNZ top reduction (sub_eq_zero.mp TZ)
  refine ⟨a0,e,g,gn,?_⟩
  intro i
  have shapeOn := ge i
  rw [shape,eval_monomial,a0,sub_zero] at shapeOn
  calc
    z i = (c i)^2*U.eval (c i) := zeval i
    _ = c i*(c i*U.eval (c i)) := by ring
    _ = g*(c i)^(e+1) := by rw [←shapeOn,pow_succ]; ring

#print axioms actual_zero_read_eigen_profile

end RKCert.Forward.ModelPrimitive
end
