module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A normalized chart with integral heads but unrestricted field
kernel coordinates. The original fourth and middle clocks need not
be integral. Unit cofactor ratios are lifted with their exact physical
cross identities and residue values; no choice of a DVR uniformizer. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

structure LiftedChart (T : ValuationSubring K) (x a b : T) (beta : K) where
  h : Head4 T
  rh : Head4 T
  rz : Head4 T
  lam : K
  nu : K
  live : lam≠0 ∨ nu≠0
  ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
    (rh.map T.subtype) (rz.map T.subtype)) (physicalKernel (x:K) beta lam nu)

namespace LiftedChart
variable {T : ValuationSubring K} {x a b : T} {beta : K}

def cols (D : LiftedChart T x a b beta) : FourCols T :=
  chartCols x a b D.h D.rh D.rz

def cofs (D : LiftedChart T x a b beta) : FourScalars T := cofactors D.cols

theorem cofs_map (D : LiftedChart T x a b beta) :
    D.cofs.map T.subtype=
      cofactors (chartCols (x:K) (a:K) (b:K)
        (D.h.map T.subtype) (D.rh.map T.subtype) (D.rz.map T.subtype)) := by
  unfold cofs cols
  rw [map_cofactors,map_chartCols]
  rfl

theorem segre_zero (D : LiftedChart T x a b beta) (nx : (x:K)≠0) :
    segre D.cofs=0 :=
  field_kernel_pays_integral_segre T x a b D.h D.rh D.rz beta D.lam D.nu D.ker nx D.live

/-- A live first residue cofactor pays both integral physical ratios. -/
theorem first_residue_cofactor_ratios (D : LiftedChart T x a b beta) (nx : (x:K)≠0)
    (h0 : IsLocalRing.residue T D.cofs.k0≠0) :
    ∃ L R : T, (L:K)=beta/(x:K) ∧ (R:K)=D.nu/D.lam ∧ D.lam≠0 ∧
      IsLocalRing.residue T L=IsLocalRing.residue T D.cofs.k1/IsLocalRing.residue T D.cofs.k0 ∧
      IsLocalRing.residue T R=IsLocalRing.residue T D.cofs.k2/IsLocalRing.residue T D.cofs.k0 := by
  let q:=D.cofs
  have n0 : (q.k0:K)≠0:=coe_ne_zero_of_residue_ne T q.k0 h0
  have n0K : (cofactors (chartCols (x:K) (a:K) (b:K)
      (D.h.map T.subtype) (D.rh.map T.subtype) (D.rz.map T.subtype))).k0≠0:=by
    rw [←D.cofs_map]
    exact n0
  have eq:=physical_ratios_of_first D.ker nx D.live n0K
  rw [←D.cofs_map] at eq
  change D.lam≠0 ∧ beta*(q.k0:K)=(x:K)*(q.k1:K) ∧
    D.nu*(q.k0:K)=D.lam*(q.k2:K) at eq
  obtain ⟨nl,eL,eR⟩:=eq
  let L:=unitQuotient T q.k1 q.k0 h0
  let R:=unitQuotient T q.k2 q.k0 h0
  have lv : (L:K)=beta/(x:K):=by
    calc
      _=(q.k1:K)/(q.k0:K):=coe_unitQuotient T q.k1 q.k0 h0
      _=_:=(div_eq_div_iff n0 nx).2 (by linear_combination -eL)
  have rv : (R:K)=D.nu/D.lam:=by
    calc
      _=(q.k2:K)/(q.k0:K):=coe_unitQuotient T q.k2 q.k0 h0
      _=_:=(div_eq_div_iff n0 nl).2 (by linear_combination -eR)
  exact ⟨L,R,lv,rv,nl,residue_unitQuotient T q.k1 q.k0 h0,
    residue_unitQuotient T q.k2 q.k0 h0⟩

/-- A live second residue cofactor pays the right ratio and the exact
left relation even if the first residue cofactor vanishes. -/
theorem second_residue_cofactor_ratios (D : LiftedChart T x a b beta) (nx : (x:K)≠0)
    (h1 : IsLocalRing.residue T D.cofs.k1≠0) :
    ∃ R : T, (R:K)=D.nu/D.lam ∧ D.lam≠0 ∧ beta≠0 ∧ (D.cofs.k0:K)≠0 ∧
      beta*(D.cofs.k0:K)=(x:K)*(D.cofs.k1:K) ∧
      IsLocalRing.residue T R=IsLocalRing.residue T D.cofs.k3/IsLocalRing.residue T D.cofs.k1 := by
  let q:=D.cofs
  have n1 : (q.k1:K)≠0:=coe_ne_zero_of_residue_ne T q.k1 h1
  have n1K : (cofactors (chartCols (x:K) (a:K) (b:K)
      (D.h.map T.subtype) (D.rh.map T.subtype) (D.rz.map T.subtype))).k1≠0:=by
    rw [←D.cofs_map]
    exact n1
  have eq:=physical_ratios_of_second D.ker nx D.live n1K
  rw [←D.cofs_map] at eq
  change (q.k0:K)≠0 ∧ D.lam≠0 ∧ beta≠0 ∧ beta*(q.k0:K)=(x:K)*(q.k1:K) ∧
    D.nu*(q.k1:K)=D.lam*(q.k3:K) at eq
  obtain ⟨n0,nl,nb,eL,eR⟩:=eq
  let R:=unitQuotient T q.k3 q.k1 h1
  have rv : (R:K)=D.nu/D.lam:=by
    calc
      _=(q.k3:K)/(q.k1:K):=coe_unitQuotient T q.k3 q.k1 h1
      _=_:=(div_eq_div_iff n1 nl).2 (by linear_combination -eR)
  exact ⟨R,rv,nl,nb,n0,eL,residue_unitQuotient T q.k3 q.k1 h1⟩

end LiftedChart
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
