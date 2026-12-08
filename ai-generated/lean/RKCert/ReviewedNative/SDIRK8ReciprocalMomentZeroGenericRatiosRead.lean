module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericBorderRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Generic zero-center cofactor ratios and all right-complement
guards use only the checked low-degree ZeroGuards identities.
No enumeration of residues or new resultant is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open ZeroGuards Head4

private theorem value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro h
  rw [h,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

section Field
variable {R : Type*} [Field R]

theorem zero_generic_simple_units (w : R) (hp : (1031:R)=0)
    (root : genericG (w*(w+1))=0) :
    let z:=w*(w+1)
    w≠0 ∧ 3*z+1≠0 ∧ 5*z+1≠0 ∧ 2*w+1≠0 ∧ 240*z+45≠0 ∧ planeR w≠0 := by
  let z:=w*(w+1)
  have guard:=generic_simple_ne z hp root
  have nz : z≠0:=by intro h;apply guard;simp [simpleGuard,h]
  have nw : w≠0:=by intro h;apply nz;simp [z,h]
  have nA : 3*z+1≠0:=by intro h;apply guard;simp [simpleGuard,h]
  have nB : 5*z+1≠0:=by intro h;apply guard;simp [simpleGuard,h]
  have n4 : 4*z+1≠0:=by intro h;apply guard;simp [simpleGuard,h]
  have n16 : 16*z+3≠0:=by intro h;apply guard;simp [simpleGuard,h]
  have nt : 2*w+1≠0:=by
    have e : (2*w+1)^2=4*z+1:=by unfold z;ring
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at e
    exact n4 e.symm
  have n15 : (15:R)≠0:=value_live hp _ 275 4 (by norm_num)
  have n240 : 240*z+45≠0:=by
    rw [show 240*z+45=15*(16*z+3) by ring]
    exact mul_ne_zero n15 n16
  have nR : planeR w≠0:=by
    rw [show planeR w=(2*w+1)*(240*z+45) by unfold planeR z;ring]
    exact mul_ne_zero nt n240
  exact ⟨nw,nA,nB,nt,n240,nR⟩

theorem zero_generic_first_ne (a t w : R) (hp : (1031:R)=0) (na : a≠0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0) :
    (cofactors (zeroBorderCols a t w)).k0≠0 := by
  obtain ⟨_nw,nA,nB,nt,_n240,_nR⟩:=zero_generic_simple_units w hp root
  have n10752 : (10752:R)≠0:=value_live hp _ 7 73 (by norm_num)
  have n296 : (296352000:R)≠0:=value_live hp _ 492 141421129 (by norm_num)
  have e:=(zero_border_cofactor_reads a t w fit).1
  intro h
  rw [h,mul_zero] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 3 n10752) n296) na) nt) nA) nB e.symm

theorem zero_generic_ratio_data (a t w s r : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0)
    (sfit : s*(cofactors (zeroBorderCols a t w)).k0=(cofactors (zeroBorderCols a t w)).k1)
    (rfit : r*(cofactors (zeroBorderCols a t w)).k0=(cofactors (zeroBorderCols a t w)).k2)
    (live : (cofactors (zeroBorderCols a t w)).k0≠0) :
    planeR w*s=a*planeP w ∧ 840*(2*w+1)*r= -2*zeroGenericL w := by
  let q:=cofactors (zeroBorderCols a t w)
  obtain ⟨_e0,e2,e1⟩:=zero_border_cofactor_reads a t w fit
  change 840*(2*w+1)*(8*q.k2)= -2*zeroGenericL w*(8*q.k0) at e2
  change planeR w*(8*q.k1)-a*planeP w*(8*q.k0)=
    -(10752:R)^3*21168000*a^2*(2*w+1)*genericG (w*(w+1)) at e1
  rw [root,mul_zero] at e1
  have n8 : (8:R)≠0:=value_live hp _ 129 1 (by norm_num)
  constructor
  · apply mul_right_cancel₀ live
    apply mul_left_cancel₀ n8
    linear_combination e1+8*planeR w*sfit
  · apply mul_right_cancel₀ live
    apply mul_left_cancel₀ n8
    linear_combination e2+8*840*(2*w+1)*rfit

theorem zero_generic_head_mass_ne (t w : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0) :
    (⟨t,w,1,0⟩:Head4 R).eval 0≠0 := by
  have e : 6*(⟨t,w,1,0⟩:Head4 R).eval 0=40320*(3*(w*(w+1))+1):=by
    norm_num [Head4.eval,massMoment]
    linear_combination 120960*fit
  have nA:=(zero_generic_simple_units w hp root).2.1
  have m : (40320:R)≠0:=value_live hp _ 483 18889 (by norm_num)
  intro h
  rw [h,mul_zero] at e
  exact mul_ne_zero m nA e.symm

end Field

section Ring
variable {R : Type*} [CommRing R]

theorem zero_generic_eta_den_values (t w r : R) (fit : 2*t=w^2)
    (rfit : 840*(2*w+1)*r= -2*zeroGenericL w) :
    840*(2*w+1)*(t*w-r)=8*(etaA (w*(w+1))-w*etaB (w*(w+1))) ∧
    840*(2*w+1)*(t*w-3*r)=24*deltaGuard (w*(w+1)) := by
  unfold zeroGenericL at rfit
  constructor
  · unfold etaA etaB
    linear_combination 420*(2*w+1)*w*fit-rfit
  · unfold deltaGuard
    linear_combination 420*(2*w+1)*w*fit-3*rfit

end Ring

variable {R : Type*} [Field R]

theorem zero_generic_eta_den_ne (t w r : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0)
    (rfit : 840*(2*w+1)*r= -2*zeroGenericL w) : t*w-r≠0 := by
  let z:=w*(w+1)
  obtain ⟨_nw,nA,_nB,nt,_n240,_nR⟩:=zero_generic_simple_units w hp root
  have n4z : 4*z+1≠0:=by
    rw [show 4*z+1=(2*w+1)^2 by unfold z;ring]
    exact pow_ne_zero 2 nt
  have n50 : (50:R)≠0:=value_live hp _ 598 29 (by norm_num)
  have nAeta : etaA z-w*etaB z≠0:=by
    intro h
    have norm : (etaA z-w*etaB z)*(etaA z+(w+1)*etaB z)=
        (etaA z)^2+etaA z*etaB z-z*(etaB z)^2:=by unfold z;ring
    have e:=eta_norm_identity z
    rw [←norm,h,zero_mul,mul_zero,show genericG z=0 from root,sub_zero] at e
    exact mul_ne_zero (mul_ne_zero n50 (pow_ne_zero 2 nA)) n4z e.symm
  have n8 : (8:R)≠0:=value_live hp _ 129 1 (by norm_num)
  have e:=(zero_generic_eta_den_values t w r fit rfit).1
  intro gone
  rw [gone,mul_zero] at e
  exact mul_ne_zero n8 nAeta e.symm

theorem zero_generic_eta_last_units (t w r eta : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : genericG (w*(w+1))=0)
    (rfit : 840*(2*w+1)*r= -2*zeroGenericL w)
    (etaFit : eta*(t*w-r)=2*r) :
    eta-1≠0 ∧ eta+2≠0 := by
  have n24 : (24:R)≠0:=value_live hp _ 43 1 (by norm_num)
  have nD:=generic_delta_ne (w*(w+1)) hp root
  have n3r : t*w-3*r≠0:=by
    have e:=(zero_generic_eta_den_values t w r fit rfit).2
    intro gone
    rw [gone,mul_zero] at e
    exact mul_ne_zero n24 nD e.symm
  have nw:=(zero_generic_simple_units w hp root).1
  have nt : t≠0:=by
    intro gone
    rw [gone,mul_zero] at fit
    exact pow_ne_zero 2 nw fit.symm
  have n2 : (2:R)≠0:=value_live hp _ 516 1 (by norm_num)
  constructor
  · intro h
    have h':eta=1:=sub_eq_zero.mp h
    rw [h',one_mul] at etaFit
    apply n3r
    linear_combination etaFit
  · intro h
    have h':eta= -2:=by linear_combination h
    rw [h'] at etaFit
    have bad : (2:R)*(t*w)=0:=by linear_combination -etaFit
    exact mul_ne_zero n2 (mul_ne_zero nt nw) bad

theorem zero_generic_incidence_ratio_impossible (a w s : R) (hp : (1031:R)=0)
    (na : a≠0) (root : genericG (w*(w+1))=0)
    (ratio : planeR w*s=a*planeP w) (physical : s= -a*(1+w)) : False := by
  rw [physical] at ratio
  have p : planeP w+(1+w)*planeR w=0:=by
    apply mul_left_cancel₀ na
    linear_combination -ratio
  have ip : incidenceP w=0:=p
  have e:=plane_symmetric_G w
  rw [root] at e
  have q : planeQ w-(1+w)*planeP w=0:=by
    apply mul_right_cancel₀ (zero_generic_simple_units w hp root).2.2.2.2.2
    linear_combination e-(planeP w)*p
  exact incidence_q_ne w hp ip q

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
