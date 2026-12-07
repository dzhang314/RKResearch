module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentBlowupHalf
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLiftedChart
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The normalized half-center pencil is integral, with the actual
kernel coefficients x² and 1−delta. Its cubic residue equation
follows from the already checked border, not a new large tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem half_base_units (T : ValuationSubring K) (V : T)
    (center : 2*IsLocalRing.residue T V=1) :
    IsLocalRing.residue T V≠0 ∧ IsLocalRing.residue T (V-1)≠0 := by
  constructor
  · intro z
    rw [z,mul_zero] at center
    exact zero_ne_one center
  · intro z
    have e : IsLocalRing.residue T V=1:=sub_eq_zero.mp (by simpa using z)
    rw [e,mul_one] at center
    have bad : (1:IsLocalRing.ResidueField T)=0:=by linear_combination center
    exact one_ne_zero bad

theorem simple_head_integral_lift (T : ValuationSubring K) (x V : T)
    (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (nv : IsLocalRing.residue T V≠0) (n1 : IsLocalRing.residue T (V-1)≠0) :
    ∃ h : Head4 T, h.map T.subtype=simpleHead (x:K) (V:K) ∧
      h.map (IsLocalRing.residue T)=e0 ∧ headP0 (V:K)≠0 := by
  let p0 : T:=2*V^2*(V-1)
  let p1 : T:=-2*V*(2*V-1)*(V-2)
  let p2 : T:=(V-1)^2*(V-2)
  have d : IsLocalRing.residue T p0≠0:=by
    have e:=mul_ne_zero (mul_ne_zero (residue_two_ne hp) (pow_ne_zero 2 nv)) n1
    simpa [p0,map_ofNat] using e
  let A:=unitQuotient T p1 p0 d
  let B:=unitQuotient T (2*p2) p0 d
  let h : Head4 T:=⟨1,A*x,B*x^2,0⟩
  have eA : (A:K)=headP1 (V:K)/headP0 (V:K):=coe_unitQuotient T p1 p0 d
  have eB : (B:K)=2*headP2 (V:K)/headP0 (V:K):=coe_unitQuotient T (2*p2) p0 d
  refine ⟨h,?_,?_,coe_ne_zero_of_residue_ne T p0 d⟩
  · apply Head4.eq_fields
    all_goals simp [h,Head4.map,simpleHead,eA,eB]
  · apply Head4.eq_fields
    all_goals simp [h,Head4.map,Head4.e0,small]

variable [CharZero K]

theorem half_lifted_chart (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : 2*IsLocalRing.residue T V=1) (n2 : (V:K)-2≠0) :
    ∃ (W : T) (D : LiftedChart T x a b (1-alpha)),
      (W:K)=(2*(V:K)-1)/(x:K) ∧
      D.h.map T.subtype=simpleHead (x:K) (V:K) ∧
      D.rh.map T.subtype=halfRhat (V:K) (W:K) ∧ D.rz=D.h.shift ∧
      D.lam=(x:K)^2 ∧ D.nu=1-delta ∧
      D.h.map (IsLocalRing.residue T)=e0 ∧
      D.rh.map (IsLocalRing.residue T)=⟨0,0,-6*IsLocalRing.residue T W,6⟩ ∧
      (2*IsLocalRing.residue T W-1)*
        ((56*IsLocalRing.residue T W-28)^2+3)=0 := by
  let ρ:=IsLocalRing.residue T
  obtain ⟨nvbar,n1bar⟩:=half_base_units T V center
  let W : T:=⟨(2*(V:K)-1)/(x:K),half_blowup_mem T x a b V c4 c5 edge alpha delta p
    nx small na hp center n2⟩
  have coord : 2*(V:K)-1=(x:K)*(W:K):=by
    change 2*(V:K)-1=(x:K)*((2*(V:K)-1)/(x:K))
    rw [mul_comm (x:K),div_mul_cancel₀ _ nx]
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  obtain ⟨h,hm,h0,np0⟩:=simple_head_integral_lift T x V small hp nvbar n1bar
  have den2 : ρ (V*(V-1))≠0:=by
    rw [map_mul]
    exact mul_ne_zero nvbar n1bar
  have den3 : ρ (V^2)≠0:=by
    rw [map_pow]
    exact pow_ne_zero 2 nvbar
  let R2:=unitQuotient T ((2-V)*W) (V*(V-1)) den2
  let R3:=unitQuotient T (2*(V-1)*(V-2)) (V^2) den3
  let rh : Head4 T:=⟨0,0,R2,R3⟩
  have e2 : (R2:K)=(2-(V:K))*(W:K)/((V:K)*((V:K)-1)):=
    coe_unitQuotient T ((2-V)*W) (V*(V-1)) den2
  have e3 : (R3:K)=2*((V:K)-1)*((V:K)-2)/(V:K)^2:=
    coe_unitQuotient T (2*(V-1)*(V-2)) (V^2) den3
  have rm : rh.map T.subtype=halfRhat (V:K) (W:K):=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,halfRhat,e2,e3]
  have n1res : ρ V-1≠0:=by simpa [ρ] using n1bar
  have r2read : ρ R2=(2-ρ V)*ρ W/(ρ V*(ρ V-1)):=by
    simpa only [map_mul,map_sub,map_ofNat,map_one] using
      residue_unitQuotient T ((2-V)*W) (V*(V-1)) den2
  have r3read : ρ R3=2*(ρ V-1)*(ρ V-2)/(ρ V)^2:=by
    simpa only [map_mul,map_sub,map_ofNat,map_one,map_pow] using
      residue_unitQuotient T (2*(V-1)*(V-2)) (V^2) den3
  have r2 : ρ R2=-6*ρ W:=by
    rw [r2read]
    apply (div_eq_iff (mul_ne_zero nvbar n1res)).2
    linear_combination ((3*ρ V-2)*ρ W)*center
  have r3 : ρ R3=6:=by
    rw [r3read]
    apply (div_eq_iff (pow_ne_zero 2 nvbar)).2
    linear_combination -(2*ρ V+4)*center
  have r0 : rh.map ρ=⟨0,0,-6*ρ W,6⟩:=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,r2,r3]
  have pp:=p (headP0 (V:K))⁻¹
  rw [normalize_simple_head (x:K) (V:K) np0,←hm] at pp
  have rem:=half_remainder (x:K) (V:K) (W:K) nv n1 coord
  rw [←hm,←rm] at rem
  have ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
      (rh.map T.subtype) (h.shift.map T.subtype))
      (physicalKernel (x:K) (1-alpha) ((x:K)^2) (1-delta)):=by
    rw [Head4.map_shift]
    exact simple_chart_kernel pp rem nx
  let D : LiftedChart T x a b (1-alpha):=
    ⟨h,rh,h.shift,(x:K)^2,1-delta,Or.inl (pow_ne_zero 2 nx),ker⟩
  have sh : h.shift.map ρ=e1:=by rw [Head4.map_shift,h0]; rfl
  have root:=half_chart_residue_root ρ (D.segre_zero nx) small na hp (ρ W) h0 r0 sh
  exact ⟨W,D,rfl,hm,rm,rfl,rfl,rfl,h0,r0,root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
