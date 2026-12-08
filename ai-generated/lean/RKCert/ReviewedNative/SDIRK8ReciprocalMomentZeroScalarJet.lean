module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar coefficient fits of the actual zero-center polynomial.
The first-order identities are valid in all square-zero quotients;
nothing is inferred by confusing the residue ideal with (x). -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

structure ZeroScalarFits {R : Type*} [CommRing R] (v ct cq j : R) : Prop where
  tFit : ct*((v-1)*(v-2))=1
  qFit : cq*(v-1)^2= -(2*v-1)
  jFit : j*((v-1)*(2*v-1))=2*v^2-6*v+3

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem ZeroScalarFits.map {v ct cq j : R} (F : ZeroScalarFits v ct cq j)
    (f : R→+*S) : ZeroScalarFits (f v) (f ct) (f cq) (f j) := by
  constructor
  · simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg f F.tFit
  · simpa only [map_mul,map_sub,map_pow,map_neg,map_one,map_ofNat] using congrArg f F.qFit
  · simpa only [map_mul,map_sub,map_add,map_pow,map_one,map_ofNat] using congrArg f F.jFit

theorem zero_scalar_at_zero (v ct cq j : R) (F : ZeroScalarFits v ct cq j)
    (zero : v=0) : 2*ct=1 ∧ cq=1 := by
  have t:=F.tFit
  have q:=F.qFit
  rw [zero] at t q
  constructor
  · linear_combination t
  · linear_combination q

theorem zero_scalar_jet_fit (x w v ct cq j : R) (nil : x^2=0)
    (wv : v=x*w) (F : ZeroScalarFits v ct cq j) :
    4*ct=2+3*x*w ∧ cq=1 ∧ x*j=3*x := by
  have v2 : v^2=0:=by rw [wv,mul_pow,nil,zero_mul]
  have xv : x*v=0:=by rw [wv,←mul_assoc,←pow_two,nil,zero_mul]
  have t : ct*(2-3*v)=1:=by linear_combination F.tFit-ct*v2
  have q : cq*(1-2*v)=1-2*v:=by linear_combination F.qFit-cq*v2
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc,←wv]
    linear_combination (2+3*v)*t+9*ct*v2
  · linear_combination (1+2*v)*q+4*(cq-1)*v2
  · linear_combination x*F.jFit-(2*j-2)*v*xv+(3*j-6)*xv

end Ring

variable {K : Type*} [Field K]

theorem zero_actual_scalar_fits (T : ValuationSubring K) (x V W t Q J : T)
    (nx : (x:K)≠0) (center : IsLocalRing.residue T V=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (wval : (W:K)=zeroW (x:K) (V:K)) (tval : (t:K)=zeroT (x:K) (V:K))
    (qval : (Q:K)=zeroQ (x:K) (V:K)) (jval : (J:K)=zeroK (V:K)) :
    ∃ ct cq : T, V=x*W ∧ t=ct*W^2 ∧ Q=cq*W ∧ ZeroScalarFits V ct cq J := by
  let ρ:=IsLocalRing.residue T
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n2bar : ρ (V-2)≠0:=by
    simpa [ρ,center,map_ofNat] using neg_ne_zero.mpr (residue_two_ne hp)
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have dt : ρ ((V-1)*(V-2))≠0:=by rw [map_mul];exact mul_ne_zero n1bar n2bar
  have dq : ρ ((V-1)^2)≠0:=by rw [map_pow];exact pow_ne_zero 2 n1bar
  have dj : ρ ((V-1)*(2*V-1))≠0:=by rw [map_mul];exact mul_ne_zero n1bar ncbar
  let ct:=unitQuotient T 1 ((V-1)*(V-2)) dt
  let cq:=unitQuotient T (-(2*V-1)) ((V-1)^2) dq
  have ctv : (ct:K)=1/(((V:K)-1)*((V:K)-2)):=coe_unitQuotient T _ _ dt
  have cqv : (cq:K)= -(2*(V:K)-1)/((V:K)-1)^2:=coe_unitQuotient T _ _ dq
  have vfit : V=x*W:=by
    apply Subtype.ext
    change (V:K)=(x:K)*(W:K)
    rw [wval,zeroW,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have tf : t=ct*W^2:=by
    apply Subtype.ext
    change (t:K)=(ct:K)*(W:K)^2
    rw [tval,zeroT,ctv,wval]
    ring
  have qf : Q=cq*W:=by
    apply Subtype.ext
    change (Q:K)=(cq:K)*(W:K)
    rw [qval,zeroQ,cqv,wval]
    ring
  refine ⟨ct,cq,vfit,tf,qf,⟨?_,?_,?_⟩⟩
  · apply Subtype.ext
    change (ct:K)*(((V:K)-1)*((V:K)-2))=1
    rw [ctv]
    exact div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T _ dt)
  · apply Subtype.ext
    change (cq:K)*((V:K)-1)^2= -(2*(V:K)-1)
    rw [cqv]
    exact div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T _ dq)
  · apply Subtype.ext
    change (J:K)*(((V:K)-1)*(2*(V:K)-1))=2*(V:K)^2-6*(V:K)+3
    rw [jval,zeroK]
    exact div_mul_cancel₀ _ (coe_ne_zero_of_residue_ne T _ dj)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
