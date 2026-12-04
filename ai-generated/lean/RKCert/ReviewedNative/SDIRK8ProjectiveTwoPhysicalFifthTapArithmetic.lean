module

public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalFifthTapData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.TapFifthTwo
open Graded.VerticalSexticProjection.Two IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem exact_residue_link : certified 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection formalNumerator 4697085165547666455778961193578674054751365097816639741414581943064418050229216886927397996769537406063869952 = true := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem target_is_unit : IsUnit (IntegerPolyRootReplay.eval targetNumerator
    (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])))) := by
  have mem : targetNumerator ∈ projectiveNumerators := by decide
  let ev : ZP → AdjoinRoot (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])) :=
    fun f => IntegerPolyRootReplay.eval f (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal X))
  have seen : ev targetNumerator ∈ projectiveNumerators.map ev := List.mem_map_of_mem (f:=ev) mem
  exact isUnit_of_dvd_unit (List.dvd_prod seen) entire_projective_product_isUnit

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.TapFifthTwo
