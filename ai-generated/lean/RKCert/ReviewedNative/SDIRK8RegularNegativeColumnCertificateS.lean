module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt00
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt03
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt06
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt09
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt12
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt15
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnGateSAt18
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem regular_S_columns (i : Fin 21) : idealCheckColumn (2^32) regularNegMods [[1]] modSourceS resS witS i.val=true := by
  fin_cases i
  · exact regular_S_col00
  · exact regular_S_col01
  · exact regular_S_col02
  · exact regular_S_col03
  · exact regular_S_col04
  · exact regular_S_col05
  · exact regular_S_col06
  · exact regular_S_col07
  · exact regular_S_col08
  · exact regular_S_col09
  · exact regular_S_col10
  · exact regular_S_col11
  · exact regular_S_col12
  · exact regular_S_col13
  · exact regular_S_col14
  · exact regular_S_col15
  · exact regular_S_col16
  · exact regular_S_col17
  · exact regular_S_col18
  · exact regular_S_col19
  · exact regular_S_col20

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
