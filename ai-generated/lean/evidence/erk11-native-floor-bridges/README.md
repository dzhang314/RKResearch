# Native Lean bridges toward the order-eleven explicit floor

The modules are stated on the repository's reviewed `RKResearch.HasOrder`, with literal chronological native `Matrix` indexing. They assume a characteristic-zero field, so they apply over the reals. They do **not** assert an unrestricted seventeen-stage floor by themselves.

## Verified mathematical scope

- `ERK11PaidPrefixProfiles` proves the normalized unary moment directly by adjoining a rooted vertex, the pure-span kernel, the paid reflected-clock identity, and the exact inverse of the 5-by-5 Beta moment matrix. If every positive output factorizes on the first ten rows, this matrix and the literal origin separate nominal profiles from true defects on that prefix.
- `ERK11PaidPrefixDecoder` shows unconditionally that at least 16 rows are required; at exactly 16 it proves the ordinary rooted rank 11, pure rooted rank 5, live last physical weight, and the reviewed reverse odd-horizon flag. Combining the actual prefix separation with the reviewed grade-five surplus exhibits an actual first-ten-zero rooted column read nontrivially by a positive tap. No ordinary output on the prefix is assumed or manufactured.
- `ERK11BudgetFiveMissingPath` and `ERK11BudgetFiveWords` prove the complete zero-top path branch. If the terminal six-row site list has a missing adjacent edge, all possible contributing four-edge paths omit one of its endpoints. In the middle exception the three-edge path at the first insertion would use precisely the missing edge. There is no assumption that the clocks are distinct, and contributions ending at the penultimate stage are retained.
- `ERK11BudgetFiveNativeLate` and `ERK11FloorReviewedBridge` transfer that exact path computation to the literal last six of a native 16-stage tableau. On every actual late grade-five vector the fourth tap vanishes if the fifth vanishes. The final weight required by the path proof is proved live by the native frame; it is not an extra premise in `native_fin16_no_top_penultimate`.
- `ERK11PaidClockWords` proves the one- and two-reflected-clock commutator readings under their exact native grades. It does not require separate model-separation or polynomial-commutator axioms.
- `ERK11BudgetFiveVisibleTap` proves the local comparison of the fourth- and fifth-cost equations, including all whole-space kernel cases and equal adjacent clocks. Its scalar `PaidR3Cut` premises are still explicit and are not supplied by the main bridge in this packet.

The native visible-top cut derivation, the clock-delay classification, and the Newton/detector short-prefix reweighting remain separate obligations. The mathematical floor is in `ai-generated/lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md`.

## Reproduce

Compile the eight listed `RKCert.ReviewedNative` modules in dependency order in the repository's reviewed Lean/Mathlib environment. With them on `LEAN_PATH`, run `lean ai-generated/lean/evidence/erk11-native-floor-bridges/Audit.lean`. Run `sha256sum -c evidence/erk11-native-floor-bridges/SHA256SUMS` from `ai-generated/lean` to verify this freeze. `verified.txt` records the toolchain and kernel axiom audit.
