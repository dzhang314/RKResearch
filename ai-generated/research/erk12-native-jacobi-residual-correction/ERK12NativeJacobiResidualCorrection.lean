module
public import ERK12NativeAnchoredDerivativeFamily
public import ERK12NativeJacobiCompletionScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Differentiating the genuine monic quotient gives a residual
part of degree at most s, including the possible top-degree drop.
The padded total s+5 coefficient is compared before any division. -/
theorem jacobi_residual_correction_degree
    {D R U P S : K[X]} {s : ℕ} (a : K)
    (Dmon : D.Monic) (Ddeg : D.natDegree=5)
    (Rd : R.natDegree ≤ s+1) (Ud : U.natDegree ≤ 4) (Pd : P.natDegree ≤ s)
    (Sd : S.natDegree ≤ s) (rep : R*U=P*D.derivative+D*S) :
    ((X-C a)*S-C (U.coeff 4)*R).natDegree ≤ s := by
  have topD : D.coeff 5=1 := by rw [←Ddeg,coeff_natDegree,Dmon.leadingCoeff]
  have deriv4 : D.derivative.natDegree ≤ 4 := by
    have h := natDegree_derivative_le D
    omega
  have Pd4 : (P*D.derivative).natDegree ≤ s+4 :=
    natDegree_mul_le.trans (Nat.add_le_add Pd deriv4)
  have RU : (R*U).coeff (s+5)=R.coeff (s+1)*U.coeff 4 := by
    have idx : s+5=s+1+4 := by omega
    rw [idx]
    exact padded_top_product_coeff R U Rd Ud
  have DS : (D*S).coeff (s+5)=S.coeff s := by
    have idx : s+5=5+s := by omega
    rw [idx,padded_top_product_coeff D S Ddeg.le Sd,topD,one_mul]
  have leading := congrArg (fun p : K[X]=>p.coeff (s+5)) rep
  change (R*U).coeff (s+5)=(P*D.derivative+D*S).coeff (s+5) at leading
  rw [RU,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (P*D.derivative).natDegree<s+5),zero_add,DS] at leading
  have ld : ((X-C a)*S).natDegree ≤ s+1 := by
    have h := natDegree_mul_le (p:=X-C a) (q:=S)
    rw [natDegree_X_sub_C] at h
    omega
  have rd : (C (U.coeff 4)*R).natDegree ≤ s+1 := (natDegree_C_mul_le _ _).trans Rd
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases last : n=s+1
  · have XS : ((X-C a)*S).coeff (s+1)=S.coeff s := by
      have idx : s+1=1+s := by omega
      have xd : (X-C a).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
      rw [idx,padded_top_product_coeff (X-C a) S xd Sd]
      have head : (X-C a).coeff 1=1 := by simp
      rw [head,one_mul]
    rw [last,coeff_sub,XS,coeff_C_mul,←leading,mul_comm,sub_self]
  · have gt : s+1<n := by omega
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (ld.trans_lt gt),
      coeff_eq_zero_of_natDegree_lt (rd.trans_lt gt),sub_self]

/-- The pointwise multiplier forced by the nonzero top read
preserves P_s. The residual polynomial bound is from the genuine
quotient identity, not from dividing an arbitrary function. -/
theorem jacobi_anchored_family_multiplier_preserves
    {M : Finset K} (five : M.card=5) (D : K[X]) (Dmon : D.Monic)
    (Ddeg : D.natDegree=5) (root : ∀ x ∈ M,D.eval x=0)
    (x01 : ∀ x ∈ M,x ≠ 0 ∧ x ≠ 1) (simple : ∀ x ∈ M,D.derivative.eval x ≠ 0)
    (jacobi : ∀ x ∈ M,x*(1-x)*D.derivative.derivative.eval x+
      (2-4*x)*D.derivative.eval x=0)
    {a : K} {z : K→K} {s : ℕ} (spos : 0<s)
    (zn : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z s)
    (R : K[X]) (Rd : R.natDegree ≤ s+1)
    (rvalue : ∀ x ∈ M,R.eval x*z x=x^2*D.derivative.eval x) :
    ∀ P : K[X],P.natDegree ≤ s → ∃ Q : K[X],Q.natDegree ≤ s ∧ ∀ x ∈ M,
      Q.eval x=(x-a)*(2/(1-x)-R.derivative.eval x/R.eval x)*P.eval x := by
  intro P Pd
  let U := Lagrange.interpolate M id (fun x=>z x*P.eval x/x^2)
  let V := F.liftPoly P
  let t := U.coeff 4
  have Ud : U.natDegree ≤ 4 := by
    by_cases zero : U=0
    · simp [zero]
    · have h := Lagrange.degree_interpolate_lt (s:=M) (v:=id)
        (fun x : K=>z x*P.eval x/x^2) (Set.injOn_id (M:Set K))
      change U.degree<(M.card:WithBot ℕ) at h
      have d := (natDegree_lt_iff_degree_lt zero).mpr h
      omega
  have ur (x : K) (hx : x ∈ M) : x^2*U.eval x=z x*P.eval x := by
    have e : U.eval x=z x*P.eval x/x^2 :=
      Lagrange.eval_interpolate_at_node (s:=M) (v:=id)
        (fun x : K=>z x*P.eval x/x^2) (Set.injOn_id (M:Set K)) hx
    rw [e,mul_comm,div_mul_cancel₀ _ (pow_ne_zero 2 (x01 x hx).1)]
  have Vplus : (V+C a*U).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (F.liftDegree P Pd) ((natDegree_C_mul_le _ _).trans Ud)
  have vreads (x : K) (hx : x ∈ M) : (V+C a*U).eval x=x*U.eval x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (x01 x hx).1)
    have h := F.liftRead P Pd x hx
    change x^2*V.eval x=(x-a)*z x*P.eval x at h
    simp only [eval_add,eval_mul,eval_C]
    linear_combination h-(x-a)*ur x hx
  have vr : V=(X-C a)*U-C t*D := by
    have e := five_grid_degree_four_clock_lift M five D Dmon Ddeg root U (V+C a*U) Ud Vplus vreads
    change V+C a*U=X*U-C t*D at e
    rw [sub_mul]
    linear_combination e
  have zeros (x : K) (hx : x ∈ M) : (R*U-P*D.derivative).eval x=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (x01 x hx).1)
    simp only [eval_sub,eval_mul,mul_zero]
    linear_combination R.eval x * ur x hx + P.eval x * rvalue x hx
  obtain ⟨S,hs⟩ := exact_quotient_on_full_monic_grid M D Dmon (by omega)
    (Ddeg.trans five.symm) root (R*U-P*D.derivative) zeros
  have prod : R*U=P*D.derivative+D*S := by linear_combination hs
  have Sd : S.natDegree ≤ s := by
    by_cases zS : S=0
    · simp [zS]
    have c1 : (R*U).natDegree ≤ s+5 := by
      have h := natDegree_mul_le (p:=R) (q:=U)
      omega
    have c2 : (P*D.derivative).natDegree ≤ s+5 := by
      have h := natDegree_mul_le (p:=P) (q:=D.derivative)
      have d := natDegree_derivative_le D
      omega
    have cap := (natDegree_sub_le (R*U) (P*D.derivative)).trans (max_le c1 c2)
    rw [hs,natDegree_mul Dmon.ne_zero zS,Ddeg] at cap
    omega
  let Corr := (X-C a)*S-C t*R
  have Cdegree : Corr.natDegree ≤ s := jacobi_residual_correction_degree a Dmon Ddeg Rd Ud Pd Sd prod
  have derivSmall : ((X-C a)*P.derivative).natDegree ≤ s := by
    have h := natDegree_mul_le (p:=X-C a) (q:=P.derivative)
    rw [natDegree_X_sub_C] at h
    have d := natDegree_derivative_le P
    omega
  let Q := F.derivPoly P - ((X-C a)*P.derivative+P+Corr)
  have qd : Q.natDegree ≤ s := (natDegree_sub_le _ _).trans (max_le (F.derivDegree P Pd)
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le derivSmall Pd) Cdegree))
  refine ⟨Q,qd,fun x hx=>?_⟩
  have nx := (x01 x hx).1
  have x1 : 1-x ≠ 0 := sub_ne_zero.mpr (x01 x hx).2.symm
  have rn : R.eval x ≠ 0 := by
    intro no
    have bad := rvalue x hx
    rw [no,zero_mul] at bad
    exact mul_ne_zero (pow_ne_zero 2 nx) (simple x hx) bad.symm
  have rd := congrArg (fun p : K[X]=>p.derivative.eval x) prod
  change (R*U).derivative.eval x=(P*D.derivative+D*S).derivative.eval x at rd
  simp only [derivative_mul,derivative_add,eval_add,eval_mul,root x hx,zero_mul,add_zero] at rd
  have adv := F.derivativeRead P Pd x hx
  change (((X:K[X])^2*V).derivative).eval x=z x*(F.derivPoly P).eval x at adv
  rw [anchored_lift_derivative_eval,vr] at adv
  simp only [derivative_sub,derivative_mul,derivative_X,derivative_C,eval_sub,eval_mul,
    eval_add,eval_X,eval_C,eval_one,eval_zero,one_mul,zero_mul,mul_zero,sub_zero,add_zero,
    zero_add,root x hx] at adv
  have normalized := jacobi_completion_node_read x a (z x) (R.eval x) (R.derivative.eval x)
    (U.eval x) (U.derivative.eval x) (D.derivative.eval x) (D.derivative.derivative.eval x)
    (P.eval x) (P.derivative.eval x) (S.eval x) ((F.derivPoly P).eval x) t
    nx x1 rn (zn x hx) (ur x hx) (by rw [mul_comm]; exact rvalue x hx) (jacobi x hx) rd
    (by simpa only [mul_assoc] using adv.symm)
  simp only [Q,Corr,eval_sub,eval_add,eval_mul,eval_X,eval_C]
  linear_combination normalized

#print axioms jacobi_residual_correction_degree
#print axioms jacobi_anchored_family_multiplier_preserves
end
end RKResearch.Certified.Graded.ERK12
end
