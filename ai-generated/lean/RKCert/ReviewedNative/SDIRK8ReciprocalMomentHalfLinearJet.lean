module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The half-linear candidate has an exact four-column kernel in
any ring where x²=0. It is a single three-coordinate first-order
read, rather than expanded cofactors or a clock-prefix table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def halfLinearCols (x a b : R) : FourCols R :=
  chartCols x a b e0 ⟨0,0,-3+5*x,6-10*x⟩ e1

/-- At the candidate W*=1/2−3x/4, the relation is
20C1+(12−21x)C3−20xC0−12xC2=0 modulo x². -/
theorem half_linear_candidate_kernel (x a b : R) (nil : x^2=0) :
    Kernel (halfLinearCols x a b) ⟨-20*x,20,-12*x,12-21*x⟩ := by
  have hp (n : ℕ) (hn : 2≤n) : x^n=0:=by
    rw [show n=2+(n-2) by omega,pow_add,nil,zero_mul]
  constructor
  all_goals norm_num [halfLinearCols,chartCols,positiveBase,frontHead,leftStar,
    Head4.comb,Head4.shift,zColumns,zRead,zSlots,strictSlot,readPair,Head4.eval,
    Head4.e0,Head4.e1,massMoment,nil]
  all_goals ring_nf
  all_goals simp (disch := omega) [hp]

/-- The unit second coordinate transports the candidate kernel to
all needed first-order cofactor identities, without assuming a
domain: this theorem is used in the principal-power quotient. -/
theorem half_linear_candidate_cofactors (x a b : R) (nil : x^2=0) (unit : IsUnit (20:R)) :
    let q:=cofactors (halfLinearCols x a b)
    q.k0= -x*q.k1 ∧ 20*q.k2= -12*x*q.k1 ∧
      20*q.k3=(12-21*x)*q.k1 ∧ segre q=0 := by
  let q:=cofactors (halfLinearCols x a b)
  have e:=cofactor_relations (half_linear_candidate_kernel x a b nil)
  have e01 : (-20*x)*q.k1=20*q.k0:=e.e01
  have e12 : 20*q.k2=(-12*x)*q.k1:=e.e12
  have e13 : 20*q.k3=(12-21*x)*q.k1:=e.e13
  refine ⟨?_,e12,e13,?_⟩
  · apply unit.mul_right_inj.mp
    linear_combination -e01
  · have sq : (20:R)^2*segre q=0:=calc
      _=(20*q.k0)*(20*q.k3)-(20*q.k1)*(20*q.k2):=by unfold segre;ring
      _=(-20*x*q.k1)*((12-21*x)*q.k1)-(20*q.k1)*(-12*x*q.k1):=by
        rw [←e01,e13,e12]
      _=420*x^2*q.k1^2:=by ring
      _=0:=by rw [nil,mul_zero,zero_mul]
    exact (unit.pow 2).mul_right_inj.mp (by simpa only [mul_zero] using sq)

/-- The actual integral moment scaling is retained in this literal
second cofactor. Its coefficient is nonzero at characteristic 1031. -/
theorem half_linear_border_second (a b : R) :
    (cofactors (halfLinearCols 0 a b)).k1=148002864428482560000*a^2 := by
  norm_num [halfLinearCols,chartCols,positiveBase,frontHead,leftStar,
    Head4.comb,Head4.shift,zColumns,zRead,zSlots,strictSlot,readPair,Head4.eval,
    Head4.e0,Head4.e1,massMoment,cofactors,det3]
  ring

theorem half_linear_border_second_ne [IsDomain R] (a b : R)
    (na : a≠0) (hp : (1031:R)=0) : (cofactors (halfLinearCols 0 a b)).k1≠0 := by
  have live : (148002864428482560000:R)≠0:=by
    have e : (148002864428482560000:R)*123=1+1031*17656985765958637129:=by norm_num
    intro z
    rw [z,zero_mul,hp,zero_mul,add_zero] at e
    exact zero_ne_one e
  rw [half_linear_border_second]
  exact mul_ne_zero live (pow_ne_zero 2 na)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
