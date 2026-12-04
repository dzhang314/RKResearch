module

import RKCert.ReviewedNative.SplitFibreProjection
import RKCert.ReviewedNative.SDIRK8Split337SaturationData
import RKCert.ReviewedNative.SDIRK8Split337RootTransport
import RKCert.ReviewedNative.SDIRK8Split337PolynomialData
import RKCert.ReviewedNative.SDIRK8Split337PilotWhole

open RKResearch.Certified.IntegerPolyRootReplay
open RKResearch.Certified.Graded.NativePencilProjection
open RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

#print axioms SmallResidue.correct
#print axioms no_common_root_from_split_fibres
#print axioms saturation_check
#print axioms saturation_identity
#print axioms saturated_root
#print axioms inverse_power
#print axioms recover_value
#print axioms nativeExpr_value
#print axioms coprime_of_root_nonzero
#print axioms diagonalPoly_read
#print axioms openingPoly_read
#print axioms openingNorm_read
#print axioms Pilot.sample_checked
#print axioms Pilot.quadratic_checked
#print axioms Pilot.computed_unit
#print axioms Pilot.inverse_at_root
