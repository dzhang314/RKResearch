module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt00
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt03
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt06
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt09
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt12
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt16
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJAt19
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateJPilotAlias
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem regular_J_columns (i : Fin 21) : idealCheckColumn (2^32) regularNegMods [[1]] modSourceJ resJ witJ i.val=true := by
  fin_cases i
  · exact regular_J_col00
  · exact regular_J_col01
  · exact regular_J_col02
  · exact regular_J_col03
  · exact regular_J_col04
  · exact regular_J_col05
  · exact regular_J_col06
  · exact regular_J_col07
  · exact regular_J_col08
  · exact regular_J_col09
  · exact regular_J_col10
  · exact regular_J_col11
  · exact regular_J_col12
  · exact regular_J_col13
  · exact regular_J_col14
  · exact regular_J_col15
  · exact regular_J_col16
  · exact regular_J_col17
  · exact regular_J_col18
  · exact regular_J_col19
  · exact regular_J_col20

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
