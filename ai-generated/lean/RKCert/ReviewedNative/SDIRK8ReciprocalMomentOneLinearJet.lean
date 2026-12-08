module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The one-linear candidate has an exact three-coordinate kernel in
the ordinary principal-power quotient x²=0. The factor six clears
its right head denominator, and is only cancelled as an earned unit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

private def oneScaleColumns (k : R) (C : FourCols R) : FourCols R :=
  ⟨Vec3.scale k C.c0,Vec3.scale k C.c1,Vec3.scale k C.c2,Vec3.scale k C.c3⟩

private theorem one_zSlots_base_scale (x k : R) (p q r s : Read3 R) :
    zSlots x (Read3.comb k p 0 p) (Read3.comb k q 0 q) r s=
      Vec3.scale k (zSlots x p q r s) := by
  apply Vec3.eq_fields
  all_goals simp only [zSlots,Read3.comb,strictSlot,Vec3.scale]
  all_goals ring

private theorem one_chart_base_scale (x a b k : R) (h rh rz : Head4 R) :
    chartCols x a b (Head4.comb k h 0 h) rh rz=
      oneScaleColumns k (chartCols x a b h rh rz) := by
  have pos : positiveBase x (Head4.comb k h 0 h)=
      Head4.comb k (positiveBase x h) 0 (positiveBase x h) := by
    apply Head4.eq_fields
    all_goals simp only [positiveBase,Head4.comb,Head4.shift]
    all_goals ring
  simp only [chartCols,pos,zColumns,oneScaleColumns,zRead,read_right_comb,one_zSlots_base_scale]

private theorem one_kernel_unscale (k : R) (C : FourCols R) (q : FourScalars R)
    (unit : IsUnit k) (h : Kernel (oneScaleColumns k C) q) : Kernel C q := by
  constructor
  · apply unit.mul_right_inj.mp
    have e:=h.u
    simp only [oneScaleColumns,Vec3.scale] at e
    linear_combination e
  · apply unit.mul_right_inj.mp
    have e:=h.v
    simp only [oneScaleColumns,Vec3.scale] at e
    linear_combination e
  · apply unit.mul_right_inj.mp
    have e:=h.w
    simp only [oneScaleColumns,Vec3.scale] at e
    linear_combination e

def oneLinearScaledCols (x a b : R) : FourCols R :=
  chartCols x a b ⟨-3-x,6,0,0⟩ e2 ⟨-1,0,0,0⟩

def oneLinearCols (x a b w : R) : FourCols R :=
  chartCols x a b (oneHead w 0) (oneRhat 0) (oneRz w 0 0)

theorem one_linear_scaled_kernel (x a b : R) (nil : x^2=0) :
    Kernel (oneLinearScaledCols x a b) ⟨24*(1-a)*x,24*a,4*(1-a)*x,(4+x)*a⟩ := by
  have hp (n : ℕ) (hn : 2≤n) : x^n=0:=by
    rw [show n=2+(n-2) by omega,pow_add,nil,zero_mul]
  constructor
  all_goals norm_num [oneLinearScaledCols,chartCols,positiveBase,frontHead,leftStar,
    Head4.comb,Head4.shift,zColumns,zRead,zSlots,strictSlot,readPair,Head4.eval,
    Head4.e2,massMoment,nil]
  all_goals ring_nf
  all_goals simp (disch := omega) [hp]

theorem one_linear_candidate_kernel (x a b w : R) (nil : x^2=0)
    (fit : 6*w= -3-x) (u6 : IsUnit (6:R)) :
    Kernel (oneLinearCols x a b w) ⟨24*(1-a)*x,24*a,4*(1-a)*x,(4+x)*a⟩ := by
  have head : Head4.comb 6 (oneHead w 0) 0 (oneHead w 0)=⟨-3-x,6,0,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [oneHead,Head4.comb,fit]
  have rh : oneRhat (0:R)=e2:=by simp [oneRhat,Head4.e2]
  have rz : oneRz w 0 0=⟨-1,0,0,0⟩:=by simp [oneRz]
  have scaled : oneScaleColumns 6 (oneLinearCols x a b w)=oneLinearScaledCols x a b:=by
    unfold oneLinearCols oneLinearScaledCols
    rw [←one_chart_base_scale,head,rh,rz]
  have ker:=one_linear_scaled_kernel x a b nil
  rw [←scaled] at ker
  exact one_kernel_unscale 6 _ _ u6 ker

theorem one_linear_candidate_cofactors (x a b w : R) (nil : x^2=0)
    (fit : 6*w= -3-x) (u6 : IsUnit (6:R)) (u24 : IsUnit (24:R)) (ua : IsUnit a) :
    let q:=cofactors (oneLinearCols x a b w)
    a*q.k0=x*(1-a)*q.k1 ∧ 24*q.k3=(4+x)*q.k1 ∧ segre q=0 := by
  let q:=cofactors (oneLinearCols x a b w)
  have rel:=cofactor_relations (one_linear_candidate_kernel x a b w nil fit u6)
  have e01 : (24*(1-a)*x)*q.k1=(24*a)*q.k0:=rel.e01
  have e12 : (24*a)*q.k2=(4*(1-a)*x)*q.k1:=rel.e12
  have e13 : (24*a)*q.k3=((4+x)*a)*q.k1:=rel.e13
  refine ⟨?_,?_,?_⟩
  · apply u24.mul_right_inj.mp
    linear_combination -e01
  · apply ua.mul_right_inj.mp
    linear_combination e13
  · have sq : (24*a)^2*segre q=0:=calc
      _=((24*a)*q.k0)*((24*a)*q.k3)-((24*a)*q.k1)*((24*a)*q.k2):=by unfold segre;ring
      _=((24*(1-a)*x)*q.k1)*(((4+x)*a)*q.k1)-((24*a)*q.k1)*((4*(1-a)*x)*q.k1):=by
        rw [←e01,e13,e12]
      _=24*(1-a)*a*x^2*q.k1^2:=by ring
      _=0:=by rw [nil,mul_zero,zero_mul]
    exact ((u24.mul ua).pow 2).mul_right_inj.mp (by simpa only [mul_zero] using sq)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
