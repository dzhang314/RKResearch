module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroLinearRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact first-order B-factor kernel. Each coordinate identity
is a low-degree multiple of the two scalar equations, after x²=0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def zeroKernelB (x w : R) : FourScalars R :=
  ⟨-300*x,300,-5*(3*(2*w+1)-2)*x,
    5*(3*(2*w+1)-2)+x*(11-25*(2*w+1))⟩

theorem zero_B_scaled_kernel (x a b w d : R) (nil : x^2=0)
    (root : 5*(w*(w+1))+1=0) (dFit : 20*d=3-10*(2*w+1)) (unit : IsUnit (20:R)) :
    Kernel (zeroJetScaledCols x a b (w+x*d)) (zeroKernelB x w) := by
  let r:=5*(3*(2*w+1)-2)
  let s:=11-25*(2*w+1)
  have read : zRead x e0 (zeroLinearLeg x 0)
      (Head4.comb 1 (zeroLinearBase0 w) x (zeroLinearBase1 w d))
      (Head4.comb 1 (zeroLinearAlt0 w 300 r) x (zeroLinearAlt1 d 300 r s))=Vec3.zero := by
    rw [zero_jet_read_truncated _ _ _ _ _ _ nil]
    apply Vec3.eq_fields
    all_goals apply unit.mul_right_inj.mp
    all_goals norm_num only [zeroLinearReadValue,zeroLinearCross,zeroLinearTangent,
      zeroLinearBase0,zeroLinearBase1,zeroLinearAlt0,zeroLinearAlt1,Head4.eval,massMoment,Vec3.zero,r,s]
    · linear_combination 2709504000*(-20-60*w+x*(79+230*w-90*w^2))*root+
        2709504000*x*(-5-34*w-45*w^2)*dFit
    · linear_combination 1083801600*(20+70*w+x*(-81-255*w+105*w^2))*root+
        2709504000*x*(2+15*w+21*w^2)*dFit
    · linear_combination 541900800*(80+280*w+x*(-319-1000*w+420*w^2))*root+
        5419008000*x*(2+15*w+21*w^2)*dFit
  have fit : a*((-1:R)+1)=1*(0:R) := by ring
  have h:=zero_jet_kernel_of_linear_read x a b w d (-1) 1 0 300 r s nil fit read
  have eq : (⟨(x*(-1))*300,1*300,(x*(-1))*(r+x*s),1*(r+x*s)⟩:FourScalars R)=
      zeroKernelB x w := by
    apply FourScalars.eq_fields
    · simp only [zeroKernelB] <;> ring
    · simp only [zeroKernelB] <;> ring
    · simp only [zeroKernelB,r,s]
      linear_combination (-s)*nil
    · simp only [zeroKernelB,r,s] <;> ring
  rw [eq] at h
  exact h

theorem zero_B_candidate_cofactors (x a b ct cq j w d : R)
    (nil : x^2=0) (root : 5*(w*(w+1))+1=0) (dFit : 20*d=3-10*(2*w+1))
    (ctFit : 4*ct=2+3*x*(w+x*d)) (cqFit : cq=1) (jFit : x*j=3*x)
    (u4 : IsUnit (4:R)) (un : IsUnit (20:R)) (uk : IsUnit (300:R)) :
    let q:=cofactors (zeroJetCols x a b ct cq j (w+x*d))
    q.k0= -x*q.k1 ∧
      300*q.k3=(5*(3*(2*w+1)-2)+x*(11-25*(2*w+1)))*q.k1 ∧ segre q=0 := by
  let C:=zeroJetCols x a b ct cq j (w+x*d)
  let k:=zeroKernelB x w
  let q:=cofactors C
  have ker : Kernel C k:=zero_jet_candidate_kernel x a b ct cq j (w+x*d) k ctFit cqFit jFit u4
    (zero_B_scaled_kernel x a b w d nil root dFit un)
  have rel : CoRelations k q:=cofactor_relations ker
  have e01 : (-300*x)*q.k1=300*q.k0:=rel.e01
  have e13 : 300*q.k3=(5*(3*(2*w+1)-2)+x*(11-25*(2*w+1)))*q.k1:=rel.e13
  have sg : segre k=0:=by
    unfold k zeroKernelB segre
    dsimp only
    linear_combination -300*(11-25*(2*w+1))*nil
  refine ⟨?_,?_,cofactor_segre_of_unit_second ker uk sg⟩
  · apply uk.mul_right_inj.mp
    linear_combination -e01
  · linear_combination e13

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
