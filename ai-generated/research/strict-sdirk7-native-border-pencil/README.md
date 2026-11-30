# Native order-seven ingress to the actual six-border quadratic pencil

These modules start with the reviewed `HasOrder 7 A b`, the native lower-triangular/nonzero-diagonal hypotheses at literal width eight, and all eight actual output weights nonzero. They prove the **actual** six-border pencil has rank at most one and every two-by-two minor vanishes. They do not take a matrix-rank or moment-table premise, and they calculate the three quadratic interpolants on each bank from the actual physical data. Their remaining border guards are that the three clocks on **each** bank are internally distinct and that the six actual seeds there are nonzero. There is no condition on clock matches across banks, no sign assumption, and no middle-pivot premise.

The new native result is an attachment for the [completed mathematical real lower proof](../strict-sdirk7-eight-complete/README.md). It does not by itself claim a native `HasOrder` nonexistence theorem.

## Paid physical column space

`SDIRKSevenBorderIngress.lean` defines `paidSpace A b` as the preimage of the ordinary row annihilator of the actual `treeSpace A 2` under the physical `diag b`. The published width-eight flags yield `finrank (treeSpace A 2) = 4`; the ordinary annihilator is dimension four. All eight weights nonzero give injectivity of `diag b`, hence the preimage has dimension at most four. This uses the reviewed stage ranks instead of postulating a six-column dependence.

The proof works for any scalar `z`, and defines the actual physical clock and seed from `B = z • A`, i.e. `x = B 1` and `g = 2 B x - x²`. `clockSeed_mem` proves paid membership of `g`, `x g`, and `x² g` by the native homogeneous defect and clock-advance rules. `seedSquare_mem` uses the native product theorem with exact grade `2+2=4`. All these are paired with grade two at paid total `4+2+1 ≤ 7`. `leg3_mem` and `leg4_mem` pay both shifted Legendre columns by the exact normalized rooted probes on **every** tree of order 1, 2, or 3; the relevant maximal budget is `4+3 ≤ 7`. Scaling back from normalized trees uses the already paid forest-factorial unit. There is no need to identify the full pure grade-four space with this annihilator.

## The two literal Vandermonde maps

`SDIRKSevenBorderPencil.lean` uses the original `Fin 8` rows `0,1,2` and `7,6,5`, not reindexed or shortened tableaux. For each bank, sample a column at its three actual rows, divide by their literal seeds, and invert the genuine quadratic Vandermonde. Work in the same physical polynomial variable `X` at both ends. The difference of these two linear maps kills the three-dimensional clock signal because on each bank the columns `g`, `xg`, `x²g` evaluate to `1,X,X²` after division. The actual front inverse also proves this clock signal injective, so rank-nullity on the paid space bounds the difference image by one.

`frontProfiles` and `rearProfiles` are the literal quadratic interpolants `(A_F³,A_F⁴,q_F)`, `(A_R³,A_R⁴,q_R)` with `σ` equal to the actual last seed. The Legendre pair interpolates the two shifted Legendre reads divided by their bank-normalized seeds; the final interpolant recovers the seed itself (divide the square column, and on the rear divide by `σ`). In particular `pencilColumns` is exactly

\[
 [A_R^3-\sigma A_F^3,\ A_R^4-\sigma A_F^4,\ q_F-\sigma q_R].
\]

The main entry points in `RKResearch.Certified.Graded.SDIRKSeven.Border` are:

- `actual_pencil_rank_le_one` and `actual_pencil_minors_zero` under the reviewed order and literal guards;
- `actual_pencil_projection_zero`, the fraction-free exterior removal of `σ` from the two Legendre projections, including aligned seed quadratics;
- `literalBanks_of_arithmetic`, which discharges within-bank clock distinctness directly from the literal arithmetic clock equations with nonzero spacings; the six actual nonzero-seed guards remain its inputs.

## Remaining composition

This fills the actual stage-space/rank bridge, not the earlier chronological classification: a complete native SDIRK7 lower still needs the written all-active and A/A classifications and six nonzero-seed result attached to `HasOrder`. The reduction of the actual arithmetic profiles to the displayed polynomial coefficients `H_u(X)/H_u(1)`, `H_v(z-X)/H_v(1)` is not a hypothesis of `actual_pencil_minors_zero`; it is the next link needed to rewrite those native actual interpolants into the exact polynomial projection. The actual causal `Q,P` cuts, the resulting polynomial identities and complete geometric residue certificate must also be attached. The independent [native finite-free lift](../strict-sdirk7-finite-free-lift-native/README.md) is already available for the last step, with its unit-ideal premise still explicit.

## Replay

The intended pin is Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This direct check uses the module-style reviewed sources of RKResearch commit `4630d6865942e6799ad57761400e0dc90324e594`. With the usual pinned Mathlib package paths and the compiled upstream `ai-generated/lean` modules on `LEAN_PATH`, compile the two files in order:

    lean -j1 -M3500 -o "$OBJECTS/SDIRKSevenBorderIngress.olean" SDIRKSevenBorderIngress.lean
    LEAN_PATH="$OBJECTS:$LEAN_PATH" lean -j1 -M3500 SDIRKSevenBorderPencil.lean

`RKCert.Research.SDIRKSevenEightStageSigns` is the only research import. On a cache missing the native width-eight objects, compile its source prerequisites `ChangeCoefficients`, `Explicit`, `NonsingularDIRKStageFloor`, `SDIRKSixFlags`, `SDIRKSixFront`, and `SDIRKSevenEightStageSigns` directly in that order after the reviewed core (`GradedSeparation`, `GradedProducts`, and `RowAnnihilator`). Matched Mathlib's `Positivity.Finset` object is needed for the existing signs module. The new files use no `native_decide`, no RAM-sized checking matrices, and no broad Lake build.
