module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ResidueRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CubicLift

@[expose] public section

/-! Transfer the exact oriented read and the converted Euclidean
identity to the same chosen valuation. This is not a statement
about the moving diagonal or its path derivative. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open VerticalCenter1Model (centerOneCubic center_one_cubic_map)

variable {R : Type*} [CommRing R] [IsDomain R]

theorem center_one_A01_mapped_nonzero {S : Type*} [CommRing S] [IsDomain S] [CharZero R]
    (f : R→+*S) (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (live : a≠0)
    (hp : (1031:S)=0) (orient : f u=559) :
    f (centerOneA01 a u)≠0 := by
  have root : centerOneCubic (559:S) (f a)=0 := by
    simpa only [center_one_cubic_map,orient,map_zero] using congrArg f cubic
  rw [center_one_A01_oriented_read f a u clean cubic live hp orient]
  exact center_one_A01_residue_nonzero (f a) hp root

theorem center_one_A01_unit_at_lift {K : Type*} [Field K] [CharZero K]
    (W : ValuationSubring K) (a u : W) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:IsLocalRing.ResidueField W)=0)
    (orient : IsLocalRing.residue W u=559)
    (live : IsLocalRing.residue W a≠0) : IsUnit (centerOneA01 a u) := by
  have ha : a≠0 := by
    intro dead
    exact live (by rw [dead,map_zero])
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (center_one_A01_mapped_nonzero (IsLocalRing.residue W) a u clean cubic ha hp orient)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
