module

/-! Rank-plane affine eliminations and exact guarded scalar contrasts. -/@[expose] public section
namespace RKResearch.ERK11Dormant8InexactAffineRankArithmetic
open Lean.Grind

theorem rightNoEtaDivision {R : Type} [CommRing R]
    (eta q w ks kd s p d ef iw : R)
    (hs : eta*q+w*ks=-(s*p)) (hd : -q+w*kd=s*d)
    (hv : s*ef=-(6*w)) (hi : iw*w=1) :
    ef*(ks+eta*kd)+6*eta*d-6*p=0 := by
  have h₀ : w*(ks+eta*kd)=s*(eta*d-p) := by
    have h := congrArg (fun x => eta*x) hd
    grind
  have h₁ : w*(ef*(ks+eta*kd)+6*eta*d-6*p)=0 := by
    have h := congrArg (fun x => ef*x) h₀
    grind
  calc
    _ = iw*(w*(ef*(ks+eta*kd)+6*eta*d-6*p)) := by grind
    _ = 0 := by rw [h₁]; grind

theorem leftNoDefectDivision {R : Type} [CommRing R]
    (eta q w ka ks rho pa ps d er x : R)
    (hs : eta*q+w*ks=-(rho*ps)) (ha : x+w*ka=-(rho*pa))
    (hw : d*w=er) :
    d*(ps*x-pa*eta*q)+er*(ps*ka-pa*ks)=0 := by
  have hv : ps*x-pa*eta*q+w*(ps*ka-pa*ks)=0 := by
    have hh := congrArg (fun y => ps*y) ha
    have hh' := congrArg (fun y => pa*y) hs
    grind
  have h := congrArg (fun y => d*y) hv
  grind

theorem guardedAffineResiduals :
    ((34+31*35 : Int)%37)=9 ∧ ((7+29*25 : Int)%37)=29 ∧
    ((23+8*13 : Int)%29)=11 ∧ ((22+28*13 : Int)%29)=9 ∧
    ((7+38*19 : Int)%47)=24 ∧ ((15+45*25 : Int)%47)=12 := by decide

end RKResearch.ERK11Dormant8InexactAffineRankArithmetic
#print axioms RKResearch.ERK11Dormant8InexactAffineRankArithmetic.rightNoEtaDivision
#print axioms RKResearch.ERK11Dormant8InexactAffineRankArithmetic.leftNoDefectDivision
#print axioms RKResearch.ERK11Dormant8InexactAffineRankArithmetic.guardedAffineResiduals
