module
public import SDIRKSevenHiddenCloneScalar
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.GrindInstances
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.SDIRKSevenHiddenScalar

variable {K : Type*} [Field K] [CharZero K]

theorem headClone_reduced_nonzero {u : K} (h : headCubic u=0) :
    firstReduced u≠0 ∧ secondReduced u≠0 := by
  constructor
  · intro e
    have t := headClone_first_bezout u
    rw [h,e,mul_zero,mul_zero,zero_add] at t
    exact (by norm_num : (12:K)≠0) t.symm
  · intro e
    have t := headClone_second_bezout u
    rw [h,e,mul_zero,mul_zero,zero_add] at t
    exact (by norm_num : (8736:K)≠0) t.symm

theorem headClone_determinant_nonzero {u x : K} (hu : u≠0) (hk : headSeed u≠0)
    (h : headCubic u=0) (hx : x=0 ∨ x=u) : headCloneDet u x≠0 := by
  obtain ⟨f,g⟩ := headClone_reduced_nonzero h
  rcases hx with hx|hx <;> subst x
  · rw [headCloneDet_first,h,mul_zero,sub_zero]
    exact mul_ne_zero (mul_ne_zero hk hu) (mul_ne_zero (by norm_num) f)
  · intro e
    have t := headCloneDet_second u
    rw [e,h,mul_zero,mul_zero,add_zero] at t
    exact mul_ne_zero hu g t.symm

/-- The literal fourth-row normalized taps p,q,r necessarily make
an exact copy if its clock is either first clock and the physical
third row is cubic pure. The four equations are the row sum, true
quadratic seed, seed-clock law and genuine cubic mixed read. -/
theorem headClone_scalar_rank {u x p q r g : K}
    (hu : u≠0) (hk : headSeed u≠0) (d : headCubic u=0) (hx : x=0 ∨ x=u)
    (rowSum : p+q+r=x)
    (gRead : g=2*(p+q*(1+u)+r*(1+2*u)+(1+x))-(1+x)^2)
    (clock : headSeed u*(p+headSeed u*q)=x*g)
    (mixed : 3*(p+q*(1+u)^2+r*(1+2*u)^2+(1+x)^2)-(1+x)^3=
      (2+x)*g+p+headSeed u*q) : p=x ∧ q=0 ∧ r=0 := by
  let k := headSeed u
  have tg : g-headSeed x-2*u*(q+2*r)=0 := by
    unfold headSeed
    linear_combination gRead+2*rowSum
  have base : x*(k-headSeed x)=0 := by
    rcases hx with hh|hh <;> simp [k,hh]
  have f : (k*(k-1)-2*x*u)*q+(-k-4*x*u)*r=0 := by
    change k*(p+k*q)=x*g at clock
    linear_combination clock-k*rowSum+x*tg-base
  have w : (4*u^2-2*x*u)*q+(1+4*u+12*u^2-4*x*u)*r=0 := by
    unfold headSeed at mixed tg
    linear_combination mixed-2*rowSum+(2+x)*tg
  have fn := headClone_determinant_nonzero hu hk d hx
  have q0 : headCloneDet u x*q=0 := by
    change ((k*(k-1)-2*x*u)*(1+4*u+12*u^2-4*x*u)-(-k-4*x*u)*(4*u^2-2*x*u))*q=0
    linear_combination (1+4*u+12*u^2-4*x*u)*f-(-k-4*x*u)*w
  have r0 : headCloneDet u x*r=0 := by
    change ((k*(k-1)-2*x*u)*(1+4*u+12*u^2-4*x*u)-(-k-4*x*u)*(4*u^2-2*x*u))*r=0
    linear_combination (k*(k-1)-2*x*u)*w-(4*u^2-2*x*u)*f
  have qz := (mul_eq_zero.mp q0).resolve_left fn
  have rz := (mul_eq_zero.mp r0).resolve_left fn
  exact ⟨by simpa [qz,rz] using rowSum,qz,rz⟩

#print axioms headClone_scalar_rank
end RKResearch.Certified.SDIRKSevenHiddenScalar
end
