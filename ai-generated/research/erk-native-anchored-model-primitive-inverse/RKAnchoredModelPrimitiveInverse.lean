module

public import RKModelPrimitiveCommutator
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The differentiated double anchor is the genuine inverse of integration -/
namespace RKCert.Forward.ModelPrimitive

open Polynomial RKResearch.Certified.Graded
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The unique anchored interpolant, sampled on n+1 ordinary
nonzero distinct clocks, has degree at most n+1 and value zero at 0. -/
noncomputable def firstAnchor (c v : Fin (n+1) → K) : K[X] :=
  X*Lagrange.interpolate Finset.univ c (fun i=>v i/c i)

theorem firstAnchor_deg (c v : Fin (n+1) → K) (distinct : Function.Injective c) :
    (firstAnchor c v).natDegree≤n+1 := by
  have d := Lagrange.degree_interpolate_le (fun i=>v i/c i) (s:=Finset.univ)
    distinct.injOn
  have d' : (Lagrange.interpolate Finset.univ c (fun i=>v i/c i)).natDegree≤n :=
    natDegree_le_of_degree_le (by simpa using d)
  unfold firstAnchor
  simpa only [Nat.add_comm] using
    (natDegree_mul_le_of_le (natDegree_X (R:=K)).le d')

theorem firstAnchor_eval (c v : Fin (n+1) → K) (distinct : Function.Injective c)
    (nonzero : ∀ i,c i≠0) (i : Fin (n+1)) :
    (firstAnchor c v).eval (c i)=v i := by
  unfold firstAnchor
  rw [eval_mul,eval_X,Lagrange.eval_interpolate_at_node _ distinct.injOn (Finset.mem_univ i),
    ←mul_div_assoc]
  exact mul_div_cancel_left₀ _ (nonzero i)

/-- An anchored degree-(n+1) model is determined by its n+1 nonzero
distinct samples. -/
theorem eq_of_anchored_sample_equal (c : Fin (n+1) → K)
    (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0)
    {P Q : K[X]} (pDeg : P.natDegree≤n+1) (qDeg : Q.natDegree≤n+1)
    (origin : P.eval 0=Q.eval 0) (samples : ∀ i,P.eval (c i)=Q.eval (c i)) :
    P=Q := by
  let z : Fin (n+2) → K := Fin.cons 0 c
  have zn : (0:K)∉Set.range c := fun ⟨i,hi⟩ => nonzero i hi
  have zi : Function.Injective z := Fin.cons_injective_of_injective zn distinct
  have all (i : Fin (n+2)) : (P-Q).eval (z i)=0 := by
    refine Fin.cases ?_ (fun j=> ?_) i
    · simp only [z,Fin.cons_zero,eval_sub,origin,sub_self]
    · simp only [z,Fin.cons_succ,eval_sub,samples j,sub_self]
  have deg : (P-Q).natDegree<Fintype.card (Fin (n+2)) := by
    rw [Fintype.card_fin]
    have d : (P-Q).natDegree≤n+1 := by
      simpa only [max_self] using (natDegree_sub_le_of_le pDeg qDeg)
    exact d.trans_lt (Nat.lt_succ_self (n+1))
  exact sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ zi all deg)

/-- The anchored formal integral of the true low model, evaluated
back on its prescribed nodes. -/
noncomputable def integrateModel (c : Fin (n+1) → K) :
    (Fin (n+1) → K) → (Fin (n+1) → K) :=
  fun v i=>(primitive (firstAnchor c v)).eval (c i)

theorem integrate_differentiate_model [CharZero K] (c : Fin (n+1) → K)
    (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0) :
    Function.LeftInverse (integrateModel c) (differentiateModel c) := by
  intro v
  let U := modelInterpolant c v
  let P : K[X] := X^2*U
  let R := P.derivative
  have Pd : P.natDegree≤n+2 := by
    dsimp only [P]
    have h := natDegree_mul_le_of_le (natDegree_X_pow (R:=K) 2).le
      (modelInterpolant_deg c v distinct)
    simpa only [Nat.add_comm] using h
  have Rd : R.natDegree≤n+1 := by
    have h := natDegree_derivative_le P
    change P.derivative.natDegree≤n+1
    omega
  have P0 : P.coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [P]
  have R0 : R.eval 0=0 := by
    simp [R,P,derivative_mul]
  have af : R=firstAnchor c (differentiateModel c v) := by
    apply eq_of_anchored_sample_equal c distinct nonzero Rd
      (firstAnchor_deg c _ distinct)
    · simp [R0,firstAnchor]
    · intro i
      rw [firstAnchor_eval c _ distinct nonzero i]
      rfl
  funext i
  change (primitive (firstAnchor c (differentiateModel c v))).eval (c i)=v i
  rw [←af,show R=P.derivative by rfl,primitive_derivative P P0]
  simp only [P,eval_mul,eval_pow,eval_X,show U.eval (c i)=v i/(c i)^2 from
    modelInterpolant_eval c v distinct i,←mul_div_assoc]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (nonzero i))

theorem differentiateModel_injective [CharZero K] (c : Fin (n+1) → K)
    (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0) :
    Function.Injective (differentiateModel c) :=
  (integrate_differentiate_model c distinct nonzero).injective

#print axioms eq_of_anchored_sample_equal
#print axioms integrate_differentiate_model
#print axioms differentiateModel_injective

end RKCert.Forward.ModelPrimitive
end
