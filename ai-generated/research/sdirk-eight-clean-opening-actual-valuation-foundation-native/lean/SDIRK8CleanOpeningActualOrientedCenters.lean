module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualInfinityCenters
public import RKCert.ReviewedNative.SDIRK8CleanOpeningQuadraticPlace

@[expose] public section

/-! Choose the prescribed place directly from the actual clean
opening and then use the original normalized clock if the diagonal
is nonintegral. No common-incidence root is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open Sqrt2Section

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The clean opening alone pays a prescribed valuation place.
On its nonintegral-diagonal branch the exact reciprocal clock root
and three residue alternatives hold in that same original field. -/
theorem actual_clean_oriented_infinity_centers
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
      (g∉T → ∃ x v : T, (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧
        (v:K)=F.u/g ∧ (archiveInfinityS x (i firstOpening)).eval v=0 ∧
        (IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
          2*IsLocalRing.residue T v=1)) := by
  have q : (F.t/g)^2=1+2*(F.t/g) := by
    change 1+2*(F.t/g)-(F.t/g)^2=0 at clean
    exact (sub_eq_zero.mp clean).symm
  obtain ⟨T,i,j,char,inj,op,reduce,orientation⟩ :=
    quadratic_opening_oriented_place (F.t/g) q
  refine ⟨T,i,j,char,inj,op,reduce,orientation,?_⟩
  intro nonintegral
  have opening : (i firstOpening:K)=F.t/g := op
  exact (actual_clean_archive_infinity_centers F o lo ng hd clean T j
    (i firstOpening) opening orientation nonintegral).2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
