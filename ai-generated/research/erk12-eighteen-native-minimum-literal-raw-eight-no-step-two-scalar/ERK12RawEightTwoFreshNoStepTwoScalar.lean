module
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

variable {K : Type*} [Field K]

/-- An exact three-moment confluent coincidence test. -/
theorem raw_eight_three_adjusted_moments_force_same_clock
    (a z d k : K) (a0 : a≠0)
    (m2 : 2*d+k*z^2=a^2) (m3 : 3*z*d+k*z^3=a^3)
    (m4 : 4*z^2*d+k*z^4=a^4) :
    a=z := by
  have zd : z*d=a^2*(a-z) := by
    calc
      _=(3*z*d+k*z^3)-z*(2*d+k*z^2) := by ring
      _=_ := by rw [m3,m2]; ring
  have zzd : z^2*d=a^3*(a-z) := by
    calc
      _=(4*z^2*d+k*z^4)-z*(3*z*d+k*z^3) := by ring
      _=_ := by rw [m4,m3]; ring
  have product : a^2*(a-z)^2=0 := by
    calc
      _=a^3*(a-z)-z*(a^2*(a-z)) := by ring
      _=z^2*d-z*(z*d) := by rw [←zd,←zzd]
      _=0 := by ring
  have e := (mul_eq_zero.mp product).resolve_left (pow_ne_zero 2 a0)
  apply sub_eq_zero.mp
  by_contra nz
  exact pow_ne_zero _ nz e

/-- Two normalized fresh original block reads, with no primitive
step-two mass outside the allowed dual. The parameters rhoQ,rhoP
are the weight ratios for just those q,p rows belonging to the
entire r-clock block. Their clock guards transfer all three
adjusted moments. The only step-three comparison is a rank-one
minor between the K and quartic seed total masses. -/
theorem raw_eight_no_step_two_scalar_forces_same_clock
    (a z u v βr βq βp γq γp ρq ρp hR hQ hP gR gQ : K)
    (a0 : a≠0) (hp : hP≠0) (pivot : γq*gQ≠0)
    (guardQ : ρq*(u-z)=0) (guardP : ρp*(v-z)=0)
    (hRow : hR=-(ρq*hQ)-ρp*hP) (gRow : gR=-(ρq*gQ))
    (βH : βr*hR+βq*hQ+βp*hP=0) (γH : γq*hQ+γp*hP=0)
    (β2 : 2*(βr+βq+βp)=a^2) (β3 : 3*(βr*z+βq*u+βp*v)=a^3)
    (γ2 : 2*(γq+γp)=z^2) (γ3 : 3*(γq*u+γp*v)=z^3)
    (rank : (γq*gQ)*(4*(βr*z^2+βq*u^2+βp*v^2)-a^4)=
      (βr*gR+βq*gQ)*(4*(γq*u^2+γp*v^2)-z^4)) :
    a=z := by
  let q := βq-ρq*βr
  let p := βp-ρp*βr
  let d := βr*(1+ρq+ρp)
  let k := q/γq
  have qH : q*hQ+p*hP=0 := by
    calc
      _=βr*(-(ρq*hQ)-ρp*hP)+βq*hQ+βp*hP := by dsimp [q,p]; ring
      _=0 := by rw [←hRow,βH]
  have qMatch : k*γq=q := div_mul_cancel₀ _ (mul_ne_zero_iff.mp pivot).1
  have pMatch : k*γp=p := by
    have γP : γp*hP=-(γq*hQ) := by
      calc
        _=(γq*hQ+γp*hP)-γq*hQ := by ring
        _=_ := by rw [γH,zero_sub]
    have qP : p*hP=-(q*hQ) := by
      calc
        _=(q*hQ+p*hP)-q*hQ := by ring
        _=_ := by rw [qH,zero_sub]
    apply mul_right_cancel₀ hp
    calc
      _=k*(γp*hP) := by ring
      _=-(k*γq)*hQ := by rw [γP]; ring
      _=_ := by rw [qMatch,qP]; ring
  have sum0 : βr+βq+βp=d+q+p := by dsimp [d,q,p]; ring
  have sum1 : βr*z+βq*u+βp*v=d*z+q*u+p*v := by
    calc
      _=d*z+q*u+p*v+βr*(ρq*(u-z)+ρp*(v-z)) := by dsimp [d,q,p]; ring
      _=_ := by rw [guardQ,guardP,zero_add,mul_zero,add_zero]
  have sum2 : βr*z^2+βq*u^2+βp*v^2=d*z^2+q*u^2+p*v^2 := by
    calc
      _=d*z^2+q*u^2+p*v^2+βr*((u+z)*(ρq*(u-z))+(v+z)*(ρp*(v-z))) := by
        dsimp [d,q,p]
        ring
      _=_ := by rw [guardQ,guardP,mul_zero,mul_zero,zero_add,mul_zero,add_zero]
  have tap : βr*gR+βq*gQ=k*(γq*gQ) := by
    calc
      _=q*gQ := by rw [gRow]; dsimp [q]; ring
      _=_ := by rw [←qMatch]; ring
  have qrank : 4*(βr*z^2+βq*u^2+βp*v^2)-a^4=
      k*(4*(γq*u^2+γp*v^2)-z^4) := by
    apply mul_left_cancel₀ pivot
    calc
      _=(βr*gR+βq*gQ)*(4*(γq*u^2+γp*v^2)-z^4) := rank
      _=_ := by rw [tap]; ring
  apply raw_eight_three_adjusted_moments_force_same_clock a z d k a0
  · calc
      _=2*(d+q+p) := by rw [←γ2,←qMatch,←pMatch]; ring
      _=a^2 := by rw [←sum0,β2]
  · calc
      _=3*(d*z+q*u+p*v) := by rw [←γ3,←qMatch,←pMatch]; ring
      _=a^3 := by rw [←sum1,β3]
  · calc
      _=(4*(βr*z^2+βq*u^2+βp*v^2)-a^4)-
        k*(4*(γq*u^2+γp*v^2)-z^4)+a^4 := by rw [sum2,←qMatch,←pMatch]; ring
      _=a^4 := by rw [qrank,sub_self,zero_add]

#print axioms raw_eight_three_adjusted_moments_force_same_clock
#print axioms raw_eight_no_step_two_scalar_forces_same_clock

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
