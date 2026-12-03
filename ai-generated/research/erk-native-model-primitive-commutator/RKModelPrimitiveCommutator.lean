module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The exact commutator on a finite anchored model space -/
namespace RKCert.Forward.ModelPrimitive

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}

noncomputable def scaleModelRead (c : Fin (n+1) → K) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+1) → K) where
  toFun v i := v i/(c i)^2
  map_add' v w := by
    funext i
    exact add_div _ _ _
  map_smul' s v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc]

/-- The interpolation polynomial of the model samples divided by the
square of their clock. Multiplication by X² restores the double anchor. -/
noncomputable def modelInterpolant (c : Fin (n+1) → K) :
    (Fin (n+1) → K) →ₗ[K] K[X] :=
  (Lagrange.interpolate Finset.univ c).comp (scaleModelRead c)

/-- The inverse-primitive candidate: differentiate the doubly
anchored model interpolant and sample it back on the model nodes. -/
noncomputable def differentiateModel (c : Fin (n+1) → K) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+1) → K) :=
  (LinearMap.pi (fun i=>Polynomial.leval (c i))).comp
    (Polynomial.derivative.comp
      ((LinearMap.mulLeft K ((X : K[X])^2)).comp (modelInterpolant c)))

@[simp] theorem differentiateModel_apply (c v : Fin (n+1) → K) (i : Fin (n+1)) :
    differentiateModel c v i=(((X : K[X])^2)*modelInterpolant c v).derivative.eval (c i) :=
  rfl

theorem modelInterpolant_eval (c v : Fin (n+1) → K) (distinct : Function.Injective c)
    (i : Fin (n+1)) :
    (modelInterpolant c v).eval (c i)=v i/(c i)^2 := by
  change (Lagrange.interpolate Finset.univ c (scaleModelRead c v)).eval (c i) =
    scaleModelRead c v i
  exact Lagrange.eval_interpolate_at_node (scaleModelRead c v) distinct.injOn (Finset.mem_univ i)

theorem modelInterpolant_deg (c v : Fin (n+1) → K) (distinct : Function.Injective c) :
    (modelInterpolant c v).natDegree≤n := by
  have h := Lagrange.degree_interpolate_le (scaleModelRead c v)
    (s:=Finset.univ) distinct.injOn
  exact natDegree_le_of_degree_le (by simpa [modelInterpolant] using h)

/-- Interpolating the clock-marked vector removes exactly the top
slot times the monic nodal polynomial. Every hypothesis concerns
the fixed model, not any physical tableau. -/
theorem modelInterpolant_mark (c v : Fin (n+1) → K) (distinct : Function.Injective c)
    (D : K[X]) (Dmonic : D.Monic) (Ddeg : D.natDegree=n+1)
    (roots : ∀ i,D.eval (c i)=0) :
    modelInterpolant c (fun i=>c i*v i)=
      X*modelInterpolant c v-C ((modelInterpolant c v).coeff n)*D := by
  let U := modelInterpolant c v
  let R := X*U-C (U.coeff n)*D
  have Ud : U.natDegree≤n := modelInterpolant_deg c v distinct
  have XD : (X*U).natDegree≤n+1 := by
    have h := natDegree_mul_le_of_le (natDegree_X (R:=K)).le Ud
    simpa only [Nat.add_comm] using h
  have RD : R.natDegree≤n+1 := by
    have h := natDegree_sub_le_of_le (p:=X*U) (q:=C (U.coeff n)*D)
      XD ((natDegree_C_mul_le _ _).trans Ddeg.le)
    simpa only [R,max_self] using h
  have dtop : D.coeff (n+1)=1 := by
    rw [←Ddeg,coeff_natDegree]
    exact Dmonic
  have top : R.coeff (n+1)=0 := by
    simp only [R,coeff_sub,coeff_X_mul,coeff_C_mul,dtop,mul_one,sub_self]
  have rd : R.natDegree≤n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k large
    by_cases e : k=n+1
    · simpa only [e] using top
    · exact coeff_eq_zero_of_natDegree_lt (RD.trans_lt (by omega))
  symm
  change R=Lagrange.interpolate Finset.univ c (fun i=>(c i*v i)/(c i)^2)
  apply Lagrange.eq_interpolate_of_eval_eq _ distinct.injOn
  · rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le rd)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  · intro i _
    simp only [R,U,eval_sub,eval_mul,eval_X,eval_C,roots,mul_zero,sub_zero,
      modelInterpolant_eval c v distinct]
    exact (mul_div_assoc _ _ _).symm

/-- The literal commutator [H,C] on fixed samples equals the identity
minus a single top-slot functional times the anchored nodal derivative. -/
theorem differentiateModel_commutator (c v : Fin (n+1) → K)
    (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0)
    (D : K[X]) (Dmonic : D.Monic) (Ddeg : D.natDegree=n+1)
    (roots : ∀ i,D.eval (c i)=0) (i : Fin (n+1)) :
    differentiateModel c (fun j=>c j*v j) i-c i*differentiateModel c v i=
      v i-(modelInterpolant c v).coeff n*((c i)^2*D.derivative.eval (c i)) := by
  let U := modelInterpolant c v
  let m := U.coeff n
  have rwmark := modelInterpolant_mark c v distinct D Dmonic Ddeg roots
  have e : (X : K[X])^2*(X*U-C m*D)=X*(X^2*U)-C m*(X^2*D) := by ring
  have paid : ((X : K[X])^2*(X*U-C m*D)).derivative=
      X^2*U+X*(X^2*U).derivative-C m*(X^2*D).derivative := by
    rw [e]
    simp only [derivative_sub,derivative_mul,derivative_X,one_mul,derivative_C,
      zero_mul,zero_add]
  have scaled : (c i)^2*U.eval (c i)=v i := by
    rw [show U.eval (c i)=v i/(c i)^2 from modelInterpolant_eval c v distinct i,
      ←mul_div_assoc]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (nonzero i))
  have rootD : (((X : K[X])^2)*D).derivative.eval (c i)=
      (c i)^2*D.derivative.eval (c i) := by
    simp only [derivative_mul,eval_add,eval_mul,eval_pow,eval_X,roots,mul_zero,zero_add]
  simp only [differentiateModel_apply,rwmark]
  change (((X : K[X])^2)*(X*U-C m*D)).derivative.eval (c i)-
      c i*(((X : K[X])^2)*U).derivative.eval (c i)=_
  simp only [paid,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,scaled,rootD]
  ring

#print axioms modelInterpolant_mark
#print axioms differentiateModel_commutator

end RKCert.Forward.ModelPrimitive
end
