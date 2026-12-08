module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual doubled zero-chart kernel, with a live second
coordinate, is a small polynomial identity in a square-zero jet.
The common right-base scale is cancelled only as a unit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

private def zeroJetScale (k : R) (C : FourCols R) : FourCols R :=
  ⟨Vec3.scale k C.c0,Vec3.scale k C.c1,Vec3.scale k C.c2,Vec3.scale k C.c3⟩

private theorem zero_jet_slots_scale (x k : R) (p q r s : Read3 R) :
    zSlots x (Read3.comb k p 0 p) (Read3.comb k q 0 q) r s=
      Vec3.scale k (zSlots x p q r s) := by
  apply Vec3.eq_fields
  all_goals simp only [zSlots,Read3.comb,strictSlot,Vec3.scale]
  all_goals ring

private theorem zero_jet_base_scale (x a b k : R) (h rh rz : Head4 R) :
    chartCols x a b (Head4.comb k h 0 h) rh rz=
      zeroJetScale k (chartCols x a b h rh rz) := by
  have pos : positiveBase x (Head4.comb k h 0 h)=
      Head4.comb k (positiveBase x h) 0 (positiveBase x h) := by
    apply Head4.eq_fields
    all_goals simp only [positiveBase,Head4.comb,Head4.shift]
    all_goals ring
  simp only [chartCols,pos,zColumns,zeroJetScale,zRead,read_right_comb,zero_jet_slots_scale]

private theorem zero_jet_kernel_unscale (k : R) (C : FourCols R) (q : FourScalars R)
    (unit : IsUnit k) (h : Kernel (zeroJetScale k C) q) : Kernel C q := by
  constructor
  · apply unit.mul_right_inj.mp
    have e:=h.u
    simp only [zeroJetScale,Vec3.scale] at e
    linear_combination e
  · apply unit.mul_right_inj.mp
    have e:=h.v
    simp only [zeroJetScale,Vec3.scale] at e
    linear_combination e
  · apply unit.mul_right_inj.mp
    have e:=h.w
    simp only [zeroJetScale,Vec3.scale] at e
    linear_combination e

def zeroJetScaledCols (x a b W : R) : FourCols R :=
  chartCols x a b ⟨2*W^2+3*x*W^3,4*W,4,0⟩ ⟨0,0,W,2⟩ ⟨-1,3*x,0,0⟩

def zeroJetCols (x a b ct cq j W : R) : FourCols R :=
  chartCols x a b (zeroHead (ct*W^2) (cq*W)) (zeroRhat (cq*W)) (zeroRz x j)

theorem zero_jet_candidate_kernel (x a b ct cq j W : R) (q : FourScalars R)
    (ctFit : 4*ct=2+3*x*W) (cqFit : cq=1) (jFit : x*j=3*x)
    (u4 : IsUnit (4:R)) (ker : Kernel (zeroJetScaledCols x a b W) q) :
    Kernel (zeroJetCols x a b ct cq j W) q := by
  have tf : 4*(ct*W^2)=2*W^2+3*x*W^3:=by
    linear_combination W^2*ctFit
  have h : Head4.comb 4 (zeroHead (ct*W^2) (cq*W)) 0 (zeroHead (ct*W^2) (cq*W))=
      ⟨2*W^2+3*x*W^3,4*W,4,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb,zeroHead,tf,cqFit]
  have rh : zeroRhat (cq*W)=⟨0,0,W,2⟩:=by simp [zeroRhat,cqFit]
  have rz : zeroRz x j=⟨-1,3*x,0,0⟩:=by simp [zeroRz,jFit]
  have scaled : zeroJetScale 4 (zeroJetCols x a b ct cq j W)=zeroJetScaledCols x a b W:=by
    unfold zeroJetCols zeroJetScaledCols
    rw [←zero_jet_base_scale,h,rh,rz]
  rw [←scaled] at ker
  exact zero_jet_kernel_unscale 4 _ _ u4 ker

theorem cofactor_segre_of_unit_second {C : FourCols R} {k : FourScalars R}
    (ker : Kernel C k) (unit : IsUnit k.k1) (sg : segre k=0) :
    segre (cofactors C)=0 := by
  let q:=cofactors C
  have e : CoRelations k q:=cofactor_relations ker
  have z : k.k1^2*segre q=0:=calc
    _=(k.k1*q.k0)*(k.k1*q.k3)-(k.k1*q.k1)*(k.k1*q.k2):=by unfold segre;ring
    _=(k.k0*q.k1)*(k.k3*q.k1)-(k.k1*q.k1)*(k.k2*q.k1):=by rw [←e.e01,e.e13,e.e12]
    _=segre k*q.k1^2:=by unfold segre;ring
    _=0:=by rw [sg,zero_mul]
  exact (unit.pow 2).mul_right_inj.mp (by simpa only [mul_zero] using z)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
