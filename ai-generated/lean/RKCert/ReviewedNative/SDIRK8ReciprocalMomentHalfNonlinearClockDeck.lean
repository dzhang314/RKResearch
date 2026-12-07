module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfNonlinearResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentFirstRatioPencil
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both non-linear half-center roots are treated simultaneously.
Only the nonzero first residue cofactor, its two exact ratios, and
two unit cross denominators are needed. No expansion in x is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K] [CharZero K]

theorem half_nonlinear_clock_deck (T : ValuationSubring K) (x a b V W : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : 2*IsLocalRing.residue T V=1) (notLinear : 2*IsLocalRing.residue T W≠1)
    (wval : (W:K)=(2*(V:K)-1)/(x:K))
    (hm : D.h.map T.subtype=simpleHead (x:K) (V:K))
    (rm : D.rh.map T.subtype=halfRhat (V:K) (W:K)) (rz : D.rz=D.h.shift)
    (lam : D.lam=(x:K)^2) (nu : D.nu=1-delta)
    (h0 : D.h.map (IsLocalRing.residue T)=e0)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,-6*IsLocalRing.residue T W,6⟩) :
    ∃ A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=1 ∧ IsLocalRing.residue T A4=1 ∧
      IsLocalRing.residue T A5= -1 ∧ IsLocalRing.residue T A6= -1 := by
  let ρ:=IsLocalRing.residue T
  let Q:=cofactors (halfBorderCols (ρ a) (ρ W))
  have xs : ρ x=0:=small
  have sh : D.h.shift.map ρ=e1:=by rw [Head4.map_shift,h0];rfl
  have shr : D.rz.map ρ=e1:=by rw [rz];exact sh
  have qmap : D.cofs.map ρ=Q:=by
    simp only [Q,LiftedChart.cofs,LiftedChart.cols,map_cofactors,map_chartCols,
      xs,shr,chartCols_at_zero,halfBorderCols]
    rw [h0,rh0]
  have q0 : ρ D.cofs.k0=Q.k0:=congrArg FourScalars.k0 qmap
  have q1 : ρ D.cofs.k1=Q.k1:=congrArg FourScalars.k1 qmap
  have q2 : ρ D.cofs.k2=Q.k2:=congrArg FourScalars.k2 qmap
  have Qlive : Q.k0≠0:=half_nonlinear_first_ne (ρ a) (ρ W) hp na notLinear
  have live : ρ D.cofs.k0≠0:=by rw [q0];exact Qlive
  obtain ⟨L,R,lv,rv,nlam,lr,rr⟩:=D.first_residue_cofactor_ratios nx live
  have lf : ρ L*Q.k0=Q.k1:=by
    rw [q0,q1] at lr
    exact ((div_eq_iff Qlive).mp lr.symm).symm
  have rf : ρ R*Q.k0=Q.k2:=by
    rw [q0,q2] at rr
    exact ((div_eq_iff Qlive).mp rr.symm).symm
  obtain ⟨leftLive,rightFit⟩:=half_nonlinear_ratio_data (ρ a) (ρ W) (ρ L) (ρ R) hp na lf rf Qlive
  have lv' : (x:K)*(L:K)=1-alpha:=by rw [lv,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have rv' : D.lam*(R:K)=1-delta:=by rw [rv,mul_comm D.lam,div_mul_cancel₀ _ nlam,nu]
  have eta : (x:K)^2*(R:K)=1-delta:=by rw [←lam];exact rv'
  obtain ⟨nvbar,n1bar⟩:=half_base_units T V center
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have np0 : headP0 (V:K)≠0:=by
    unfold headP0
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero 2 nv)) n1
  have coord : 2*(V:K)-1=(x:K)*(W:K):=by
    rw [wval,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have rem:=half_remainder (x:K) (V:K) (W:K) nv n1 coord
  rw [←hm,←rm,←lam] at rem
  have pp:=family (headP0 (V:K))⁻¹
  rw [normalize_simple_head (x:K) (V:K) np0,←hm] at pp
  obtain ⟨P,l0,l1,r0,r1⟩:=integral_pencil_of_first_ratios T x a b L R D.h D.rh
    c4 c5 edge alpha delta D.lam pp rem lv' rv' nx nlam
  have L0 : P.l0.map ρ=e0:=by
    rw [l0,positiveBase,Head4.map_comb,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.map,frontHead,Head4.shift,Head4.comb,Head4.e0,xs]
  have L1 : P.l1.map ρ=⟨0,ρ L,ρ a,0⟩:=by
    rw [l1,Head4.map_comb,map_one,Head4.map_shift]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.map,leftStar,frontHead,Head4.shift,xs]
  have R0 : P.r0.map ρ=e0:=by
    rw [r0,positiveBase,Head4.map_comb,Head4.map_shift,h0]
    simp only [map_one,map_neg,xs,neg_zero]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e0]
  have R1 : P.r1.map ρ=⟨0,ρ R,-6*ρ W,6⟩:=by
    rw [r1,Head4.map_comb,map_one,rh0,sh]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e1]
    exact Or.inl rfl
  let d4:=crossDen (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let n4:=crossNum x (readPair P.l0 P.r0) (readPair P.l0 P.r1)
  let d5:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let n5:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  obtain ⟨D4,N4⟩:=half_nonlinear_front_cross (ρ R) (ρ W) rightFit
  obtain ⟨D5,N5⟩:=half_nonlinear_rear_cross (ρ a) (ρ L)
  have d40 : ρ d4= -1451520:=by
    unfold d4
    rw [map_crossDen,map_readPair,map_readPair,L0,R0,R1]
    exact D4
  have n40 : ρ n4= -1451520:=by
    unfold n4
    rw [map_crossNum,map_readPair,map_readPair,xs,L0,R0,R1]
    exact N4
  have d50 : ρ d5=67737600*(2*ρ L+ρ a):=by
    unfold d5
    rw [map_crossDen,map_readPair,map_readPair,L0,L1,R0]
    exact D5
  have n50 : ρ n5= -(67737600*(2*ρ L+ρ a)):=by
    unfold n5
    rw [map_crossNum,map_readPair,map_readPair,xs,L0,L1,R0]
    exact N5
  have d4live : ρ d4≠0:=by rw [d40];exact (half_nonlinear_constants hp).2.2
  have d5live' : (67737600:IsLocalRing.ResidueField T)*(2*ρ L+ρ a)≠0:=
    mul_ne_zero (half_nonlinear_constants hp).2.1 leftLive
  have d5live : ρ d5≠0:=by rw [d50];exact d5live'
  obtain ⟨A4,z4,r4⟩:=integral_quotient_of_fit T d4 n4 ((x:K)*c4) P.scaled_clocks.1 d4live
  obtain ⟨A5,z5,r5⟩:=integral_quotient_of_fit T d5 n5 ((x:K)*c5) P.scaled_clocks.2 d5live
  have a4 : ρ A4=1:=by
    rw [r4,n40,d40,div_self (half_nonlinear_constants hp).2.2]
  have a5 : ρ A5= -1:=by
    rw [r5,n50,d50]
    apply (div_eq_iff d5live').2
    ring
  let A3 : T:=1-x*L
  let A6 : T:=x-1+x^2*R
  have z3 : (A3:K)=alpha:=by
    change 1-(x:K)*(L:K)=alpha
    rw [lv']
    ring
  have z6 : (A6:K)=(x:K)-delta:=by
    change (x:K)-1+(x:K)^2*(R:K)=(x:K)-delta
    rw [eta]
    ring
  have a3 : ρ A3=1:=by simp [A3,xs]
  have a6 : ρ A6= -1:=by simp [A6,xs]
  exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,a3,a4,a5,a6⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
