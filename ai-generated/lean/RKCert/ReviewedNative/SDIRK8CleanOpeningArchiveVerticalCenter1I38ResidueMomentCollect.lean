module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJJMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJJClock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJJStrict
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWJMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWJClock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWJStrict
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJWMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJWClock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentJWStrict
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWWMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWWClock
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentWWStrict
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The literal modular moment bank is dispatched through its
twelve paid group theorems. This file performs no numeric computation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_all_moment_slots (i : Fin 4) (kind : MomentSlot)
    (rear front : Bool) (j : Fin 5) :
    i38CubicWeightedMoment i kind rear front j.val=i38CubicMomentTableSlot i kind rear front j.val := by
  fin_cases i
  · cases kind with
    | mass=> exact i38_cubic_moment_band_jj_mass rear front j
    | clock=> exact i38_cubic_moment_band_jj_clock rear front j
    | strict=> exact i38_cubic_moment_band_jj_strict rear front j
  · cases kind with
    | mass=> exact i38_cubic_moment_band_wj_mass rear front j
    | clock=> exact i38_cubic_moment_band_wj_clock rear front j
    | strict=> exact i38_cubic_moment_band_wj_strict rear front j
  · cases kind with
    | mass=> exact i38_cubic_moment_band_jw_mass rear front j
    | clock=> exact i38_cubic_moment_band_jw_clock rear front j
    | strict=> exact i38_cubic_moment_band_jw_strict rear front j
  · cases kind with
    | mass=> exact i38_cubic_moment_band_ww_mass rear front j
    | clock=> exact i38_cubic_moment_band_ww_clock rear front j
    | strict=> exact i38_cubic_moment_band_ww_strict rear front j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
