module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftFixtureWeightsChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftNPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftNPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftNPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftNPrefixThree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftWPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftWPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftWPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftWPrefixThree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the two physical left-x dot reads entirely from
the checked shared six weights and eight 15-slot prefixes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem actual_quadratic_W0_I3_left_dots_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticW0I3MiddleLeftDotFit a b quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape := by
  refine actual_quadratic_W0_I3_left_dot_fit_of_prefix a b ha hb quadraticW0I3MiddleLeftWeights
    quadraticW0I3MiddleLeftClockTape quadraticW0I3MiddleLeftWedgeTape
    (actual_quadratic_W0_I3_left_weights_of_lists a b ha hb quadraticW0I3MiddleLeftWeights
      quadratic_W0_I3_left_fixture_weight_lists) ?_ ?_
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_left_n_prefix_zero
    · exact quadratic_W0_I3_left_n_prefix_one
    · exact quadratic_W0_I3_left_n_prefix_two
    · exact quadratic_W0_I3_left_n_prefix_three
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_left_w_prefix_zero
    · exact quadratic_W0_I3_left_w_prefix_one
    · exact quadratic_W0_I3_left_w_prefix_two
    · exact quadratic_W0_I3_left_w_prefix_three

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
