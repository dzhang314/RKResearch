module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

variable {K : Type*} [Field K] [CharZero K]

/-- Necessity for one genuinely quiet entire fresh pool on the
four nonunit late slots. The seven inputs are exactly original
step-three paid moment equations. This does not read any
step-four transpose output or a reused earlier block. -/
theorem raw_eight_quiet_five_tail_scalar_necessity
    (a c u v βr βq βp e f g : K) (a0 : a≠0) (v0 : v≠0)
    (m2 : 2*(βr+βq+βp)=a^2)
    (m3 : 3*(βr*c+βq*u+βp*v)=a^3)
    (m4 : 4*(βr*c^2+βq*u^2+βp*v^2)=a^4)
    (first : 6*(βr*(f+g)+βq*e)=a^3)
    (shift : 8*(βr*c*(f+g)+βq*u*e)=a^4)
    (second : 12*(βr*(u*f+v*g)+βq*v*e)=a^4)
    (chain : 24*(βr*f*e)=a^4) :
    c=a ∧ βr≠0 ∧ u≠a ∧
      (v=a → a=2*u) ∧ (u=v → a=2*v) ∧
      (2*(f+g)=c → a=2*u) := by
  have qTap : 24*(u-c)*(βq*e)=a^3*(3*a-4*c) := by
    linear_combination 3*shift-4*c*first
  have rTap : 12*βr*(u-v)*f=a^3*(a-2*v) := by
    linear_combination second-2*v*first
  have qWeight : 12*βq*(u-c)*(u-v)=a^2*(3*a^2-4*a*(c+v)+6*c*v) := by
    linear_combination 3*m4-4*(c+v)*m3+6*c*v*m2
  have geometry : a^6*((3*a-4*c)*(a-2*v))=a^6*(3*a^2-4*a*(c+v)+6*c*v) := by
    calc
      _=(a^3*(3*a-4*c))*(a^3*(a-2*v)) := by ring
      _=(24*(u-c)*(βq*e))*(12*βr*(u-v)*f) := by rw [qTap,rTap]
      _=(24*(βr*f*e))*(12*βq*(u-c)*(u-v)) := by ring
      _=_ := by rw [chain,qWeight]; ring
  have cEq : c=a := by
    have residual : a^6*(2*v)*(c-a)=0 := by linear_combination geometry
    have n : a^6*(2*v)≠0 := mul_ne_zero (pow_ne_zero _ a0) (mul_ne_zero (by norm_num) v0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp residual).resolve_left n)
  have bR : βr≠0 := by
    intro zero
    simp only [zero,zero_mul,mul_zero] at chain
    exact pow_ne_zero _ a0 chain.symm
  have uNe : u≠a := by
    intro same
    rw [same,cEq] at qTap
    have bad : a^4=0 := by linear_combination qTap
    exact pow_ne_zero _ a0 bad
  have vEdge (ve : v=a) : a=2*u := by
    rw [cEq,ve] at m3 m4
    have test : a^3*(2*u-a)=0 := by
      linear_combination -3*m4+4*(a+u)*m3-6*a*u*m2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_left (pow_ne_zero _ a0))).symm
  have qEdge (ue : u=v) : a=2*v := by
    rw [ue] at rTap
    have test : a^3*(a-2*v)=0 := by linear_combination -rTap
    exact sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_left (pow_ne_zero _ a0))
  refine ⟨cEq,bR,uNe,vEdge,qEdge,?_⟩
  intro hR
  have rFirst : 24*(c-u)*(βr*(f+g))=a^3*(3*a-4*u) := by
    linear_combination 3*shift-4*u*first
  have rWeight : 12*βr*(c-u)*(c-v)=a^2*(3*a^2-4*a*(u+v)+6*u*v) := by
    linear_combination 3*m4-4*(u+v)*m3+6*u*v*m2
  rw [cEq] at rFirst rWeight hR
  have test : a^3*v*(a-2*u)=0 := by
    linear_combination -(a-v)*rFirst+a*rWeight+12*βr*(a-u)*(a-v)*hR
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp test).resolve_left (mul_ne_zero (pow_ne_zero _ a0) v0))

#print axioms raw_eight_quiet_five_tail_scalar_necessity

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
