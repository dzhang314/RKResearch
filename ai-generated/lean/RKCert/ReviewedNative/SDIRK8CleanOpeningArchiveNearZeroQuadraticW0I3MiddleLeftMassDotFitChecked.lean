module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWeightTail
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassNPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassNPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassNPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassNPrefixThree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWPrefixThree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Join the physical left-z dot reads from exactly six fitted weights and eight paid 16-slot prefixes. No concrete loop is run in this join. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_W0_I3_left_mass_fixture_weight_lists (i : Fin 6) :
    QuadraticI3LeftMassWeightListFit quadraticW0I3MiddleLeftMassFixtureWeights i := by
  fin_cases i
  · exact quadratic_W0_I3_left_mass_weight_zero
  · exact quadratic_W0_I3_left_mass_weight_one
  · exact quadratic_W0_I3_left_mass_weight_two
  · exact quadratic_W0_I3_left_mass_weight_three
  · exact quadratic_W0_I3_left_mass_weight_four
  · exact quadratic_W0_I3_left_mass_weight_five

theorem actual_quadratic_W0_I3_left_mass_dots_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticW0I3MiddleLeftMassDotFit a b
      quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape := by
  refine actual_quadratic_W0_I3_left_mass_dot_fit_of_window a b ha hb quadraticW0I3MiddleLeftMassFixtureWeights
    quadraticW0I3MiddleLeftMassClockTape quadraticW0I3MiddleLeftMassWedgeTape
    (actual_quadratic_W0_I3_left_mass_weights_of_lists a b ha hb quadraticW0I3MiddleLeftMassFixtureWeights
      quadratic_W0_I3_left_mass_fixture_weight_lists) ?_ ?_
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_left_mass_n_prefix_zero
    · exact quadratic_W0_I3_left_mass_n_prefix_one
    · exact quadratic_W0_I3_left_mass_n_prefix_two
    · exact quadratic_W0_I3_left_mass_n_prefix_three
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_left_mass_w_prefix_zero
    · exact quadratic_W0_I3_left_mass_w_prefix_one
    · exact quadratic_W0_I3_left_mass_w_prefix_two
    · exact quadratic_W0_I3_left_mass_w_prefix_three

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
