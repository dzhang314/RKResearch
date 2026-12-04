module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Degree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveG1Cofactors

@[expose] public section

/-! This specializes the native degree bound to the actual
finite-section polynomial. Its match to the coefficient
receipt still requires the distinct-point comparisons. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial G1RawFit

theorem archive_opposite_I3_g1_natDegree_le :
    (archiveOppositeI3 (1:ZMod 1031) 559).natDegree≤252 := by
  have cofs : archiveSectionCofactors (C (1:ZMod 1031)) (C (559:ZMod 1031)) X=archiveG1Q :=
    funext archive_g1_primitive_q
  rw [archiveOppositeI3,cofs]
  exact archive_primitive_I3_X_degree_le (1:ZMod 1031) 559 archiveG1Q 12 archive_g1_q_degree

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
