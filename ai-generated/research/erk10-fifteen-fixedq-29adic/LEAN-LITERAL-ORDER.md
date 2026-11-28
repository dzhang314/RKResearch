# Native exact order-ten result for the actual physical chart

The following are full Lean theorems for the actual strict 15-stage explicit
tableau built by tableau15 from the 11 reverse rows of actualK and the four
literal retained rows.

* actual_forward_host_laws: both actual forward-contact laws on all eleven
  slots, without any assumed host-contact predicate. The three terminal
  ports and the invertible grade-four prefix pay the global residuals.
* actual_low_edge and actual_fourth_edge: the first two true tree-edge
  receipts, no additional host-law hypothesis.
* actual_high_edge: edge filtration for the true tree stage defects of sizes
  five through nine. The genuine retained decoder has constant coefficient
  zero for nonleaf trees, so the edge is B times the true defect plus three
  certified monomial primitive gaps.
* actual_exact10: RKResearch.ERK and RKResearch.HasOrder 10, with failure
  of RKResearch.HasOrder 11.
* actual_exact10_unit_bush: the actual normalized order-eleven bush
  discrepancy is a unit, with residue 10.

Only the original local coefficient chart is assumed: a commutative ring R
with a local homomorphism to F_29, a root c of the fixed decic with residue 2,
a root a of the head quadratic with residue 11, and the other root
b=headSum(c)-a with residue 20. No assumed order, tableau kernel, three-edge
receipt, or extra nonvanishing hypothesis appears in the endpoint.

After the verified WeightedAdjoint/AdjointMoments and literal order-assembly
modules, run from ai-generated/lean with the objects on LEAN_PATH:
    for m in AdjointHost AdjointHigh; do
      file=RKCert/ReviewedNative/ERK10FixedQ29Adic$m
      lean --threads=1 -o "$file.olean" "$file.lean" || exit
    done

The standalone Lean 4.36.0 audit lists only propext, Classical.choice and
Quot.sound. The coefficient root existence and all-power projection are a
separate endpoint, so this transaction does not need any topological
or analytic p-adic library.
