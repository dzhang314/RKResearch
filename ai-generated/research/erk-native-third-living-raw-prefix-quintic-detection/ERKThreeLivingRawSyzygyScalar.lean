module
public import ERKTwoLivingRawPrefixCubic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The graded primitive agrees with ordinary differentiation in
characteristic zero. -/
private theorem raw_prefix_primitive_derivative (P : K[X]) :
    (primitive P).derivative=P := by
  ext n
  rw [coeff_derivative,primitive_coeff_succ]
  simpa only [Nat.cast_add,Nat.cast_one] using
    div_mul_cancel₀ (P.coeff n) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n+1:ℕ):K)≠0)

/-- A degree-five anchored polynomial is detected by its values at the first
two nonzero clocks and by primitive values at the first three. No ordered
field structure is needed: the primitive has seven roots with multiplicity. -/
theorem raw_prefix_three_clock_hermite_zero {P : K[X]} {x y z : K}
    (d : P.natDegree≤5) (x0 : x≠0) (y0 : y≠0) (z0 : z≠0)
    (yx : y≠x) (zx : z≠x) (zy : z≠y)
    (p0 : P.eval 0=0) (px : P.eval x=0) (py : P.eval y=0)
    (qx : (primitive P).eval x=0) (qy : (primitive P).eval y=0)
    (qz : (primitive P).eval z=0) :
    P=0 := by
  classical
  let Q := primitive P
  have deriv : Q.derivative=P := raw_prefix_primitive_derivative P
  suffices q0 : Q=0 by rw [←deriv,q0,derivative_zero]
  by_contra qn
  have at0 : Q.IsRoot 0 := by
    change (primitive P).eval 0=0
    rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have atX : Q.IsRoot x := qx
  have atY : Q.IsRoot y := qy
  have atZ : Q.IsRoot z := qz
  have d0 : Q.derivative.IsRoot 0 := by rw [deriv]; exact p0
  have dx : Q.derivative.IsRoot x := by rw [deriv]; exact px
  have dy : Q.derivative.IsRoot y := by rw [deriv]; exact py
  have m0 := (one_lt_rootMultiplicity_iff_isRoot qn).2 ⟨at0,d0⟩
  have mx := (one_lt_rootMultiplicity_iff_isRoot qn).2 ⟨atX,dx⟩
  have my := (one_lt_rootMultiplicity_iff_isRoot qn).2 ⟨atY,dy⟩
  have mz := (rootMultiplicity_pos qn).2 atZ
  let S : Multiset K := 0 ::ₘ 0 ::ₘ x ::ₘ x ::ₘ y ::ₘ y ::ₘ z ::ₘ 0
  have inc : S≤Q.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    rw [count_roots]
    by_cases h0 : a=0
    · subst a
      simpa [S,x0,y0,z0,Ne.symm x0,Ne.symm y0,Ne.symm z0] using Nat.succ_le_of_lt m0
    by_cases hx : a=x
    · subst a
      simpa [S,x0,yx,zx,Ne.symm x0,Ne.symm yx,Ne.symm zx] using Nat.succ_le_of_lt mx
    by_cases hy : a=y
    · subst a
      simpa [S,y0,yx,zy,Ne.symm y0,Ne.symm yx,Ne.symm zy] using Nat.succ_le_of_lt my
    by_cases hz : a=z
    · subst a
      simpa [S,z0,zx,zy,Ne.symm z0,Ne.symm zx,Ne.symm zy] using Nat.succ_le_of_lt mz
    simp [S,h0,hx,hy,hz]
  have cap := (Multiset.card_le_card inc).trans (card_roots' Q)
  have six : Q.natDegree≤6 := primitive_natDegree_le d
  have seven : S.card=7 := by simp [S]
  omega

/-- The five grade-five polynomial models of g, Cg, Ag, C²g, CAg. -/
def rawPrefixCubicFive (a d e : K) : Fin 5→K[X] :=
  let P := rawPrefixCubic a d e
  ![P,X*P,primitive P,X^2*P,X*primitive P]

/-- These five anchored polynomial models are independent at a nonzero
first clock and a nonzero leading cubic coefficient. -/
theorem raw_prefix_cubic_five_coefficients_zero
    {e x : K} (en : e≠0) (xn : x≠0)
    (l : Fin 5→K)
    (z : (∑ k,l k • rawPrefixCubicFive (e*x^2/5) (-(e*x)) e k)=0) :
    l=0 := by
  have h1 := congrArg (fun Q : K[X]=>Q.coeff 1) z
  have h2 := congrArg (fun Q : K[X]=>Q.coeff 2) z
  have h3 := congrArg (fun Q : K[X]=>Q.coeff 3) z
  have h4 := congrArg (fun Q : K[X]=>Q.coeff 4) z
  have h5 := congrArg (fun Q : K[X]=>Q.coeff 5) z
  simp only [finsetSum_coeff,smul_eq_C_mul,coeff_C_mul,Fin.sum_univ_succ,
    rawPrefixCubicFive,Matrix.cons_val_zero,Matrix.cons_val_succ,
    rawPrefixCubic,mul_add,map_add,X_mul_monomial,X_pow_mul_monomial,primitive_monomial,
    coeff_add,coeff_monomial_apply,coeff_zero] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  have an : e*x^2/5≠0 := div_ne_zero (mul_ne_zero en (pow_ne_zero _ xn)) (by norm_num)
  have l0 : l 0=0 := h1.resolve_right (fun eOrX=>eOrX.elim en xn)
  have s2 : l 1+l 2/2=0 := by
    have m : (e*x^2/5)*(l 1+l 2/2)=0 := by
      linear_combination h2 - (-(e*x))*l0
    exact (mul_eq_zero.mp m).resolve_left an
  have s5 : l 3+l 4/4=0 := by
    have m : e*(l 3+l 4/4)=0 := by linear_combination h5
    exact (mul_eq_zero.mp m).resolve_left en
  have l2 : l 2= -2*l 1 := by linear_combination 2*s2
  have l4 : l 4= -4*l 3 := by linear_combination 4*s5
  have s4 : l 1/2+x*l 3/3=0 := by
    have m : e*(l 1/2+x*l 3/3)=0 := by
      linear_combination h4-(e/4)*l2+(e*x/3)*l4
    exact (mul_eq_zero.mp m).resolve_left en
  have s3 : l 1/3+x*l 3/5=0 := by
    have m : (-e*x)*(l 1/3+x*l 3/5)=0 := by
      linear_combination h3-e*l0+(e*x/3)*l2-(e*x^2/10)*l4
    exact (mul_eq_zero.mp m).resolve_left (mul_ne_zero (neg_ne_zero.mpr en) xn)
  have c3 : l 3=0 := by
    have m : x*l 3=0 := by linear_combination 30*s4-45*s3
    exact (mul_eq_zero.mp m).resolve_left xn
  have c1 : l 1=0 := by linear_combination 2*s4-(2*x/3)*c3
  funext k
  fin_cases k
  · exact l0
  · exact c1
  · change l 2=0
    rw [l2,c1,mul_zero]
  · exact c3
  · change l 4=0
    rw [l4,c3,mul_zero]

/-- Two scalar identities satisfied by the anchored cubic fixed at the
first six-predecessor receiver. -/
theorem raw_prefix_cubic_five_scalar_relations (e x : K) :
    let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
    primitive (primitive P)+primitive (X*P)=X*primitive P ∧
      (10:K) • primitive (X*P)+(X*(X-C x))*P+(2*x) • primitive P-
        (12:K) • (X*primitive P)=0 := by
  dsimp only
  have prod (P : K[X]) : (X*(X-C x))*P=X^2*P-x • (X*P) := by
    rw [smul_eq_C_mul]
    ring
  rw [prod]
  constructor <;> ext n <;>
    simp only [rawPrefixCubic,mul_add,map_add,
      primitive_monomial,X_mul_monomial,X_pow_mul_monomial,
      coeff_add,coeff_sub,smul_eq_C_mul,coeff_C_mul,
      coeff_monomial_apply,coeff_zero] <;>
    norm_num <;>
    split_ifs <;> ring

#print axioms raw_prefix_three_clock_hermite_zero
#print axioms raw_prefix_cubic_five_coefficients_zero
#print axioms raw_prefix_cubic_five_scalar_relations

end
end RKResearch.Certified.Graded
end
