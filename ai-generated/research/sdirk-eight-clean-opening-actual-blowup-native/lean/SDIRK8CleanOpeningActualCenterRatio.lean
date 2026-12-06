module

public import RKCert.ReviewedNative.ValuationBivariateWeightedCenter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningCenterCharts
public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualOrientedCenters

@[expose] public section

/-! The actual center numerator is divisible by the reciprocal
diagonal in the same valuation subring. This pays the first
blowup coordinate without invoking algebraicity, formal series, or
the unproved gamma-integrality endpoint. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open Polynomial
open RKResearch.Certified.ValuationBivariateWeightedCenter

variable {K : Type*} [Field K]

theorem actual_chart_ratio_mem (T : ValuationSubring K)
    (f : Sqrt2Section.Base→+*T) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (reduce : (IsLocalRing.residue T).comp f=j.comp Sqrt2Section.residue)
    (x v : T) (k : InfinityChart) (nx : (x:K)≠0)
    (small : IsLocalRing.residue T ((k.scale:T)*v-(k.center:T))=0)
    (root : (archiveInfinityS x (f Sqrt2Section.firstOpening)).eval v=0) :
    ∃ w : T, (k.scale:T)*v-(k.center:T)=w*x := by
  let y : T:=(k.scale:T)*v-(k.center:T)
  let P : (T[X])[X]:=archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale
  have lower (r a : ℕ) (low : r+a<k.degree) : ((P.coeff r).coeff a)=0 :=
    actual_chart_lower f k r a low
  have pure : IsLocalRing.residue T ((P.coeff 0).coeff k.degree)≠0 :=
    actual_chart_pure_nonzero T f j reduce k
  have central : (P.eval (C x)).eval y=0 := by
    change ((archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale).eval (C x)).eval
      ((k.scale:T)*v-(k.center:T))=0
    rw [archive_infinity_center_eval,root,mul_zero]
  by_cases hz : y=0
  · refine ⟨0,?_⟩
    change y=0*x
    rw [hz,zero_mul]
  · have mem := ratio_mem_of_bivariate_center T P x y k.degree hz small lower pure central
    let w : T:=⟨(y:K)/(x:K),mem⟩
    refine ⟨w,?_⟩
    change y=w*x
    apply Subtype.ext
    change (y:K)=((y:K)/(x:K))*(x:K)
    exact (div_mul_cancel₀ _ nx).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open Sqrt2Section LightClock

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- On the actual clean chart, choose one oriented place and, on
its nonintegral-diagonal branch, an integral first blowup of the
actual opposite opening about one of the three clock centers.
Only the original order-eight tensor zero is used. -/
theorem actual_clean_oriented_center_ratios
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      Function.Injective (T.subtype.comp i) ∧
      (T.subtype.comp i) firstOpening=F.t/g ∧
      (IsLocalRing.residue T).comp i=j.comp residue ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) ∧
      (g∉T → ∃ (x v w : T) (k : InfinityChart),
        (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧ (v:K)=F.u/g ∧
        (archiveInfinityS x (i firstOpening)).eval v=0 ∧
        IsLocalRing.residue T ((k.scale:T)*v-(k.center:T))=0 ∧
        (k.scale:T)*v-(k.center:T)=w*x) := by
  obtain ⟨T,i,j,char,inj,op,reduce,orientation,branch⟩ :=
    actual_clean_oriented_infinity_centers F o lo ng hd clean
  refine ⟨T,i,j,char,inj,op,reduce,orientation,?_⟩
  intro nonintegral
  obtain ⟨x,v,recip,small,opp,root,centers⟩:=branch nonintegral
  obtain ⟨k,ysmall⟩:=exists_small_chart T v centers
  have nx : (x:K)≠0 := by
    rw [recip]
    exact inv_ne_zero ng
  obtain ⟨w,factor⟩:=actual_chart_ratio_mem T i j reduce x v k nx ysmall root
  exact ⟨x,v,w,k,recip,small,opp,root,ysmall,factor⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
