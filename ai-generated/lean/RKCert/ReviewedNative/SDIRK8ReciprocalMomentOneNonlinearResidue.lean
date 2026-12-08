module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOneBorder
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The nonlinear one-center residue reads reduce to the single
quadratic equation z²=5. Every denominator is shown live over any
characteristic-1031 residue extension, not merely F1031. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

section Ring
variable {R : Type*} [CommRing R]

theorem one_border_cofactor_reads (a w : R) :
    let q:=cofactors (oneBorderCols a w)
    q.k0=1381360067999170560000*a*(1+2*w) ∧
    8*q.k1= -1381360067999170560000*a^2*(8*w+3) ∧
    16*q.k2= -(8*w+1)*q.k0 := by
  norm_num [oneBorderCols,zColumns,zRead,zSlots,strictSlot,readPair,
    Head4.eval,Head4.e0,Head4.e1,Head4.e2,massMoment,cofactors,det3]
  constructor
  · ring
  · constructor <;> ring

theorem one_nonlinear_eta_den_identity (w r : R)
    (root : (8*w+4)^2=5) (fit : 16*r=3-(8*w+4)) :
    64*(w^2-r)=9-4*(8*w+4) := by
  linear_combination root-4*fit

theorem one_nonlinear_front_cross (w r : R) (fit : 16*r=3-(8*w+4)) :
    crossDen (readPair (e0:Head4 R) ⟨w,1,0,0⟩) (readPair e0 ⟨-r,0,1,0⟩)=2822400 ∧
    crossNum 0 (readPair (e0:Head4 R) ⟨w,1,0,0⟩) (readPair e0 ⟨-r,0,1,0⟩)=2822400 := by
  constructor
  · norm_num [crossDen,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination 8467200*fit
  · norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination 8467200*fit

theorem one_nonlinear_rear_cross_scaled (a w l : R) (root : (8*w+4)^2=5)
    (fit : 2*(8*w+4)*l=a*(1-(8*w+4))) :
    let p:=readPair (e0:Head4 R) ⟨w,1,0,0⟩
    let q:=readPair ⟨0,l,a,0⟩ ⟨w,1,0,0⟩
    (2*(8*w+4))*crossDen p q=2116800*a*(9-4*(8*w+4)) ∧
    (2*(8*w+4))*crossNum 0 p q=6350400*a := by
  let z:=8*w+4
  let p:=readPair (e0:Head4 R) ⟨w,1,0,0⟩
  let q:=readPair ⟨0,l,a,0⟩ ⟨w,1,0,0⟩
  have D : crossDen p q=70560*(10*l*(31-12*z)+a*(155-64*z)):=by
    dsimp [p,q,z]
    norm_num [crossDen,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination (2116800*l+1058400*a)*root
  have N : crossNum 0 p q=70560*(10*l+a*(5+8*z)):=by
    dsimp [p,q,z]
    norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination -(2116800*l+1058400*a)*root
  change (2*z)*crossDen p q=2116800*a*(9-4*z) ∧ (2*z)*crossNum 0 p q=6350400*a
  constructor
  · rw [D]
    linear_combination (705600*(31-12*z))*fit-564480*a*root
  · rw [N]
    linear_combination 705600*fit+1128960*a*root

theorem one_nonlinear_head_mass (w : R) :
    8*(⟨w,1,0,0⟩:Head4 R).eval 0=40320*(8*w+4) := by
  norm_num [Head4.eval,massMoment]
  ring

end Ring

variable {R : Type*} [Field R]

private theorem live_of_integer_identity (hp : (1031:R)=0) (n k q : R)
    (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem one_nonlinear_constants (hp : (1031:R)=0) :
    (1381360067999170560000:R)≠0 ∧ (2822400:R)≠0 ∧
    (2116800:R)≠0 ∧ (64:R)≠0 := by
  exact ⟨live_of_integer_identity hp _ 50 66991273908786157129 (by norm_num),
    live_of_integer_identity hp _ 110 301129 (by norm_num),
    live_of_integer_identity hp _ 834 1712329 (by norm_num),
    live_of_integer_identity hp _ 145 9 (by norm_num)⟩

theorem one_nonlinear_z_units (w : R) (hp : (1031:R)=0) (root : (8*w+4)^2=5) :
    let z:=8*w+4
    z≠0 ∧ 9-4*z≠0 ∧ 27+12*z≠0 ∧ 29+12*z≠0 := by
  let z:=8*w+4
  have five : (5:R)≠0:=live_of_integer_identity hp _ 825 4 (by norm_num)
  have three : (3:R)≠0:=live_of_integer_identity hp _ 344 1 (by norm_num)
  have c121 : (121:R)≠0:=live_of_integer_identity hp _ 409 48 (by norm_num)
  have nz : z≠0:=by
    intro h
    change z^2=5 at root
    rw [h] at root
    exact five (by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using root.symm)
  have e0 : (9-4*z)*(9+4*z)=1:=by linear_combination -16*root
  have e1 : (27+12*z)*(9-4*z)=3:=by linear_combination -48*root
  have e2 : (29+12*z)*(29-12*z)=121:=by linear_combination -144*root
  refine ⟨nz,?_,?_,?_⟩
  · intro h
    rw [h,zero_mul] at e0
    exact zero_ne_one e0
  · intro h
    rw [h,zero_mul] at e1
    exact three e1.symm
  · intro h
    rw [h,zero_mul] at e2
    exact c121 e2.symm

theorem one_nonlinear_first_ne (a w : R) (hp : (1031:R)=0)
    (na : a≠0) (notLinear : 2*w+1≠0) :
    (cofactors (oneBorderCols a w)).k0≠0 := by
  rw [(one_border_cofactor_reads a w).1,add_comm 1 (2*w)]
  exact mul_ne_zero (mul_ne_zero (one_nonlinear_constants hp).1 na) notLinear

theorem one_nonlinear_ratio_data (a w L r : R) (hp : (1031:R)=0) (na : a≠0)
    (lfit : L*(cofactors (oneBorderCols a w)).k0=(cofactors (oneBorderCols a w)).k1)
    (rfit : r*(cofactors (oneBorderCols a w)).k0=(cofactors (oneBorderCols a w)).k2)
    (live : (cofactors (oneBorderCols a w)).k0≠0) :
    2*(8*w+4)*L=a*(1-(8*w+4)) ∧ 16*r=3-(8*w+4) := by
  let q:=cofactors (oneBorderCols a w)
  obtain ⟨e0,e1,e2⟩:=one_border_cofactor_reads a w
  change q.k0=1381360067999170560000*a*(1+2*w) at e0
  change 8*q.k1= -1381360067999170560000*a^2*(8*w+3) at e1
  change 16*q.k2= -(8*w+1)*q.k0 at e2
  change L*q.k0=q.k1 at lfit
  change r*q.k0=q.k2 at rfit
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (one_nonlinear_constants hp).1 na)
    linear_combination 8*lfit+e1-8*L*e0
  · apply mul_right_cancel₀ live
    linear_combination 16*rfit+e2

theorem one_nonlinear_eta_den_ne (w r : R) (hp : (1031:R)=0)
    (root : (8*w+4)^2=5) (fit : 16*r=3-(8*w+4)) : w^2-r≠0 := by
  have e:=one_nonlinear_eta_den_identity w r root fit
  intro h
  rw [h,mul_zero] at e
  exact (one_nonlinear_z_units w hp root).2.1 e.symm

theorem one_nonlinear_eta_read (w r eta : R) (hp : (1031:R)=0)
    (root : (8*w+4)^2=5) (fit : 16*r=3-(8*w+4))
    (etaFit : eta*(w^2-r)=r) : eta=28+12*(8*w+4) := by
  let z:=8*w+4
  have D:=one_nonlinear_eta_den_identity w r root fit
  have paid : (28+12*z)*(w^2-r)=r:=by
    apply mul_left_cancel₀ (one_nonlinear_constants hp).2.2.2
    linear_combination (28+12*z)*D-4*fit-48*root
  apply mul_right_cancel₀ (one_nonlinear_eta_den_ne w r hp root fit)
  exact etaFit.trans paid.symm

theorem one_nonlinear_rear_cross_fit (a w l : R) (hp : (1031:R)=0) (na : a≠0)
    (root : (8*w+4)^2=5) (fit : 2*(8*w+4)*l=a*(1-(8*w+4))) :
    let p:=readPair (e0:Head4 R) ⟨w,1,0,0⟩
    let q:=readPair ⟨0,l,a,0⟩ ⟨w,1,0,0⟩
    crossDen p q≠0 ∧ crossNum 0 p q=(27+12*(8*w+4))*crossDen p q := by
  let z:=8*w+4
  let p:=readPair (e0:Head4 R) ⟨w,1,0,0⟩
  let q:=readPair ⟨0,l,a,0⟩ ⟨w,1,0,0⟩
  obtain ⟨D,N⟩:=one_nonlinear_rear_cross_scaled a w l root fit
  change (2*z)*crossDen p q=2116800*a*(9-4*z) at D
  change (2*z)*crossNum 0 p q=6350400*a at N
  obtain ⟨nz,nd,_nl,_nplus⟩:=one_nonlinear_z_units w hp root
  have n2 : (2:R)≠0:=live_of_integer_identity hp _ 516 1 (by norm_num)
  constructor
  · intro h
    rw [h,mul_zero] at D
    exact mul_ne_zero (mul_ne_zero (one_nonlinear_constants hp).2.2.1 na) nd D.symm
  · apply mul_left_cancel₀ (mul_ne_zero n2 nz)
    linear_combination N-(27+12*z)*D+101606400*a*root

theorem one_nonlinear_head_mass_ne (w : R) (hp : (1031:R)=0)
    (root : (8*w+4)^2=5) : (⟨w,1,0,0⟩:Head4 R).eval 0≠0 := by
  have nz:=(one_nonlinear_z_units w hp root).1
  have nm : (40320:R)≠0:=live_of_integer_identity hp _ 483 18889 (by norm_num)
  have e:=one_nonlinear_head_mass w
  intro h
  rw [h,mul_zero] at e
  exact mul_ne_zero nm nz e.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
