module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroLinearRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact first-order A-factor kernel. Each coordinate identity
is a low-degree multiple of the two scalar equations, after x²=0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def zeroKernelA (x a w : R) : FourScalars R :=
  ⟨720*(1-a)*x,720*a,60*(2*w+1)*(1-a)*x,
    60*a*(2*w+1)+a*x*(-77+105*(2*w+1))⟩

theorem zero_A_scaled_kernel (x a b w d : R) (nil : x^2=0)
    (root : 3*(w*(w+1))+1=0) (dFit : 3*d= -2) (unit : IsUnit (3:R)) :
    Kernel (zeroJetScaledCols x a b (w+x*d)) (zeroKernelA x a w) := by
  let r:=60*(2*w+1)
  let s:= -77+105*(2*w+1)
  have read : zRead x e0 (zeroLinearLeg x 1)
      (Head4.comb 1 (zeroLinearBase0 w) x (zeroLinearBase1 w d))
      (Head4.comb 1 (zeroLinearAlt0 w 720 r) x (zeroLinearAlt1 d 720 r s))=Vec3.zero := by
    rw [zero_jet_read_truncated _ _ _ _ _ _ nil]
    apply Vec3.eq_fields
    all_goals apply unit.mul_right_inj.mp
    all_goals norm_num only [zeroLinearReadValue,zeroLinearCross,zeroLinearTangent,
      zeroLinearBase0,zeroLinearBase1,zeroLinearAlt0,zeroLinearAlt1,Head4.eval,massMoment,Vec3.zero,r,s]
    · linear_combination 3251404800*(-18-30*w+x*(41+3*w-45*w^2))*root+
        6502809600*x*(-9-38*w-45*w^2)*dFit
    · linear_combination 154828800*(168+294*w+x*(-349+21*w+441*w^2))*root+
        6502809600*x*(4+17*w+21*w^2)*dFit
    · linear_combination 77414400*(672+1176*w+x*(-1303+252*w+1764*w^2))*root+
        13005619200*x*(4+17*w+21*w^2)*dFit
  have fit : a*((1-a)+a)=a*(1:R) := by ring
  have h:=zero_jet_kernel_of_linear_read x a b w d (1-a) a 1 720 r s nil fit read
  have eq : (⟨(x*(1-a))*720,a*720,(x*(1-a))*(r+x*s),a*(r+x*s)⟩:FourScalars R)=
      zeroKernelA x a w := by
    apply FourScalars.eq_fields
    · simp only [zeroKernelA] <;> ring
    · simp only [zeroKernelA] <;> ring
    · simp only [zeroKernelA,r,s]
      linear_combination ((1-a)*s)*nil
    · simp only [zeroKernelA,r,s] <;> ring
  rw [eq] at h
  exact h

theorem zero_A_candidate_cofactors (x a b ct cq j w d : R)
    (nil : x^2=0) (root : 3*(w*(w+1))+1=0) (dFit : 3*d= -2)
    (ctFit : 4*ct=2+3*x*(w+x*d)) (cqFit : cq=1) (jFit : x*j=3*x)
    (u4 : IsUnit (4:R)) (un : IsUnit (3:R)) (uk : IsUnit (720:R)) (ua : IsUnit a) :
    let q:=cofactors (zeroJetCols x a b ct cq j (w+x*d))
    a*q.k0=x*(1-a)*q.k1 ∧
      720*q.k3=(60*(2*w+1)+x*(-77+105*(2*w+1)))*q.k1 ∧ segre q=0 := by
  let C:=zeroJetCols x a b ct cq j (w+x*d)
  let k:=zeroKernelA x a w
  let q:=cofactors C
  have ker : Kernel C k:=zero_jet_candidate_kernel x a b ct cq j (w+x*d) k ctFit cqFit jFit u4
    (zero_A_scaled_kernel x a b w d nil root dFit un)
  have rel : CoRelations k q:=cofactor_relations ker
  have e01 : (720*(1-a)*x)*q.k1=(720*a)*q.k0:=rel.e01
  have e13 : (720*a)*q.k3=(60*a*(2*w+1)+a*x*(-77+105*(2*w+1)))*q.k1:=rel.e13
  have sg : segre k=0:=by
    unfold k zeroKernelA segre
    dsimp only
    linear_combination 720*(1-a)*a*(-77+105*(2*w+1))*nil
  refine ⟨?_,?_,cofactor_segre_of_unit_second ker (uk.mul ua) sg⟩
  · apply uk.mul_right_inj.mp
    linear_combination -e01
  · apply ua.mul_right_inj.mp
    linear_combination e13

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
