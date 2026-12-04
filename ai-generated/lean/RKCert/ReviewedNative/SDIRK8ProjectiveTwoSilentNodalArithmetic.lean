module

public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoSilentNodalData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentTwo
open Graded.VerticalSexticProjection.Two IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem exact_residue_link : certified 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection formalNumerator 93035356709837681990313447409664580397266094167976711716030745495121828878514934185752454491361736391777602765602070775492429008462675968 = true := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem target_is_unit : IsUnit (IntegerPolyRootReplay.eval targetNumerator
    (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])))) := by
  have mem : targetNumerator ∈ projectiveNumerators := by decide
  let ev : ZP → AdjoinRoot (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])) :=
    fun f => IntegerPolyRootReplay.eval f (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal X))
  have seen : ev targetNumerator ∈ projectiveNumerators.map ev := List.mem_map_of_mem (f:=ev) mem
  exact isUnit_of_dvd_unit (List.dvd_prod seen) entire_projective_product_isUnit

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentTwo
