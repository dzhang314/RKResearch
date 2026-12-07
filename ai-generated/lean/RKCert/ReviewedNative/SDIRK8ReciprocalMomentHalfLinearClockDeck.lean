module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfScalarActual
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearMiddle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The complete clock deck limit for the actual half-linear branch.
The first and last fourth clocks and both middle clocks are integral
at the same chosen place, with precisely the needed nonzero residues.
The ordinary incidence obstruction is a separate use of these data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K] [CharZero K]

theorem half_linear_clock_deck (T : ValuationSubring K) (x a b V W : T)
    (c4 c5 edge alpha delta : K) (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (center : 2*IsLocalRing.residue T V=1) (linear : 2*IsLocalRing.residue T W=1)
    (wval : (W:K)=(2*(V:K)-1)/(x:K))
    (hm : D.h.map T.subtype=simpleHead (x:K) (V:K))
    (rm : D.rh.map T.subtype=halfRhat (V:K) (W:K)) (rz : D.rz=D.h.shift)
    (lam : D.lam=(x:K)^2) (nu : D.nu=1-delta)
    (h0 : D.h.map (IsLocalRing.residue T)=Head4.e0)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,-6*IsLocalRing.residue T W,6⟩) :
    ∃ A3 A4 A5 A6 : T,
      (A3:K)=alpha ∧ (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧ (A6:K)=(x:K)-delta ∧
      IsLocalRing.residue T A3=2 ∧ IsLocalRing.residue T A4≠0 ∧
      IsLocalRing.residue T A5= -1 ∧ IsLocalRing.residue T A6= -1 := by
  obtain ⟨c,d,e,rh,root⟩:=actual_half_scalar_equations T x a b V W (1-alpha) D nx center wval hm rm rz
  obtain ⟨_H,_hH,_first,_second,qmap⟩:=
    half_linear_root_jet T x a b V W c d D.h e small na hp center linear root
  have jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b)):=by
    unfold LiftedChart.cofs LiftedChart.cols
    rw [rh,rz]
    exact qmap
  obtain ⟨B,R,bv,rB,_unit,eta,rR⟩:=
    half_linear_fourth_clocks T x a b alpha delta D nx small na hp lam nu jet
  obtain ⟨A4,A5,z4,z5,r4,r5⟩:=actual_half_linear_middle_clocks T x a b V W B R
    c4 c5 edge alpha delta D family nx small na hp a0 b0 center linear wval hm rm rz
    h0 rh0 bv rB eta rR jet
  let A3 : T:=1-B
  let A6 : T:=x-1+x^2*R
  have z3 : (A3:K)=alpha:=by
    change 1-(B:K)=alpha
    rw [bv]
    ring
  have z6 : (A6:K)=(x:K)-delta:=by
    change (x:K)-1+(x:K)^2*(R:K)=(x:K)-delta
    rw [eta]
    ring
  have r3 : IsLocalRing.residue T A3=2:=by norm_num [A3,rB]
  have r6 : IsLocalRing.residue T A6= -1:=by simp [A6,small]
  exact ⟨A3,A4,A5,A6,z3,z4,z5,z6,r3,r4,r5,r6⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
