module

public import RKCert.ReviewedNative.GradedTwoClockProjectiveTransport
public import RKCert.ReviewedNative.ValuationProjectiveTangentIngress
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil Moment

variable {K : Type*} [Field K]

/-- A finite actual field clock has an integral homogeneous pair
whose residue is nonzero, regardless of whether the clock is integral. -/
theorem integral_projective_pair (T : ValuationSubring K) (a : K) :
    ∃ p : Pair T,(p.x:K)=(p.z:K)*a ∧
      (IsLocalRing.residue T p.x≠0 ∨ IsLocalRing.residue T p.z≠0) := by
  by_cases ha : a∈T
  · refine ⟨⟨⟨a,ha⟩,1⟩,?_,Or.inr ?_⟩
    · change a=(1:K)*a
      rw [one_mul]
    · rw [map_one]
      exact one_ne_zero
  · obtain ⟨r,rv,_⟩:=outside_reciprocal_small T a ha
    have nz : a≠0 := by
      intro gone
      apply ha
      rw [gone]
      exact T.zero_mem
    refine ⟨⟨1,r⟩,?_,Or.inl ?_⟩
    · change (1:K)=(r:K)*a
      rw [rv,inv_mul_cancel₀ nz]
    · rw [map_one]
      exact one_ne_zero

/-- Retain the ordinary integral strict table if its residue is
nonzero; otherwise choose a projective direction with a residue-unit
coordinate, cancelling a single actual nonzero normalization scalar. -/
theorem normalize_projective_table (T : ValuationSubring K) (t : Two T)
    (live : ∃ i j,t i j≠0) :
    ∃ (z : Two T) (k : T),k≠0 ∧ t=(fun i j=>k*z i j) ∧
      (∃ i j,IsLocalRing.residue T (z i j)≠0) ∧
      (z=t ∨ ∀ i j,IsLocalRing.residue T (t i j)=0) := by
  classical
  let ρ:=IsLocalRing.residue T
  by_cases res : ∃ i j,ρ (t i j)≠0
  · refine ⟨t,1,one_ne_zero,?_,res,Or.inl rfl⟩
    funext i j
    exact (one_mul _).symm
  · have allSmall (i j : Bool) : ρ (t i j)=0 := by
      by_contra gone
      exact res ⟨i,j,gone⟩
    let x : Bool×Bool→T:=fun i=>t i.1 i.2
    have small (i : Bool×Bool) : x i∈IsLocalRing.maximalIdeal T :=
      (IsLocalRing.residue_eq_zero_iff (x i)).1 (allSmall i.1 i.2)
    have active : ∃ i,x i≠0 := by
      obtain ⟨i,j,nz⟩:=live
      exact ⟨(i,j),nz⟩
    obtain ⟨i,y,nz,_small,yi,eq⟩:=
      ValuationProjectiveTangent.maximal_coordinate_normalization T x small active
    let z : Two T:=fun a b=>y (a,b)
    refine ⟨z,x i,nz,?_,⟨i.1,i.2,?_⟩,Or.inr allSmall⟩
    · funext a b
      have e:=congrFun eq (a,b)
      simpa only [x,z,Pi.smul_apply,smul_eq_mul] using e
    · change ρ (y (i.1,i.2))≠0
      have eta : (i.1,i.2)=i := by cases i; rfl
      rw [eta,yi,map_one]
      exact one_ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Projective
