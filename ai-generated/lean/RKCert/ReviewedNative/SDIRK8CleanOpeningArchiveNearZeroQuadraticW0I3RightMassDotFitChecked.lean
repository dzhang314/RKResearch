module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassDotFitOfWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNWeightZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNWeightTail
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWWeightZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWWeightTail
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassNPrefixThree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWPrefixZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWPrefixOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWPrefixTwo
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWPrefixThree
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the two actual right mass dot reads from exactly twelve small weight equalities and eight sixteen-slot prefixes. No numerical decision in the join. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_W0_I3_right_mass_n_weight_lists (i : Fin 6) :
    QuadraticI3RightMassWeightTapeFit true quadraticW0I3RightMassNWeights i := by
  fin_cases i
  · exact quadratic_W0_I3_right_mass_n_weight_zero
  · exact quadratic_W0_I3_right_mass_n_weight_one
  · exact quadratic_W0_I3_right_mass_n_weight_two
  · exact quadratic_W0_I3_right_mass_n_weight_three
  · exact quadratic_W0_I3_right_mass_n_weight_four
  · exact quadratic_W0_I3_right_mass_n_weight_five

theorem quadratic_W0_I3_right_mass_w_weight_lists (i : Fin 6) :
    QuadraticI3RightMassWeightTapeFit false quadraticW0I3RightMassWWeights i := by
  fin_cases i
  · exact quadratic_W0_I3_right_mass_w_weight_zero
  · exact quadratic_W0_I3_right_mass_w_weight_one
  · exact quadratic_W0_I3_right_mass_w_weight_two
  · exact quadratic_W0_I3_right_mass_w_weight_three
  · exact quadratic_W0_I3_right_mass_w_weight_four
  · exact quadratic_W0_I3_right_mass_w_weight_five

theorem actual_quadratic_W0_I3_right_mass_dots_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticW0I3RightMassDotFit a b quadraticW0I3RightMassN quadraticW0I3RightMassW := by
  refine actual_quadratic_W0_I3_right_mass_dot_fit_of_windows a b ha hb
    quadraticW0I3RightMassNWeights quadraticW0I3RightMassWWeights
    quadraticW0I3RightMassN quadraticW0I3RightMassW
    quadratic_W0_I3_right_mass_n_weight_lists quadratic_W0_I3_right_mass_w_weight_lists ?_ ?_
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_right_mass_n_prefix_zero
    · exact quadratic_W0_I3_right_mass_n_prefix_one
    · exact quadratic_W0_I3_right_mass_n_prefix_two
    · exact quadratic_W0_I3_right_mass_n_prefix_three
  · intro j
    fin_cases j
    · exact quadratic_W0_I3_right_mass_w_prefix_zero
    · exact quadratic_W0_I3_right_mass_w_prefix_one
    · exact quadratic_W0_I3_right_mass_w_prefix_two
    · exact quadratic_W0_I3_right_mass_w_prefix_three

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
