# Both-singleton genuine quadratic exactly-seven clock census

Assume an ordinary order-eight strict ten-stage SDIRK tableau over a characteristic-zero field, with ten physical nonzero quadratic defects, exactly seven distinct clock labels, genuinely quadratic singleton graph, and both literal endpoint labels singleton. The [seven-clock shape theorem](../sdirk-eight-all-dirty-seven-clock/README.md) gives four distinct singleton and three distinct doubled labels. By the actual paid first-three phase laws, all three labels in each actual end prefix are distinct: arithmetic and star satisfy the explicit nonzero departure and offset guards. Consequently, in each orientation the two labels after the singleton endpoint include zero, one, or two D labels. Here labels called “shared” refer to a clock shared between the two physical prefixes, not equality of physical rows or weights.

## Complete mixed-count disjoint case

Orient so that the front consumes two later doubled labels and the rear consumes one. The disjoint case requires that the rear's observed D is the third true D label. A genuine S,D,D prefix is arithmetic or star; the true rear is A2, A3 or star. The symbolic star formulas use the actual chronological offset and allow either physical order. The [actual phase and graph frame](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md) observes all those possibilities.

First remove the exact boundaries \(\lambda=1\) by [equal-scale parity](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-equal-scale/README.md), \(\Delta=0\) by the [two-D scale proof](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md), and the centered-intercept-zero case by [all literal centered and antipodal D surfaces](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-odd-boundary/README.md). In the regular remainder:

| Actual SDD / reverse phase | Complete certificate |
|---|---|
| star/star and star/A3 | [Folded star paid reads](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-star-end/README.md) |
| star/A2 and arithmetic/star | [Measured quadratic paired phases](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases/README.md) |
| arithmetic/A3 | [Arithmetic A3](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-arithmetic-a3/README.md) |
| arithmetic/A2 | [Arithmetic A2](README.md) |

All six regular phases and the overlapping boundary surfaces are therefore covered. No modular leading coefficient loss or coincident physical-row case is dismissed on the basis of a generic degree.

## Assembly with the earlier two-ended charts

* If either prefix is S,S,S, it consumes all but the terminal singleton. Thus the other end is genuinely S,D,D. Its two phases are handled by the separate [SSS-star](../sdirk-eight-all-dirty-seven-quadratic-both-s-sss-star/README.md) and [SSS-arithmetic](../sdirk-eight-all-dirty-seven-quadratic-both-s-sss-arithmetic/README.md) packets.
* If the later-D counts are \((2,2)\), two subsets of size two among only three D labels must share one or two. The [two SDD end ledger](../sdirk-eight-all-dirty-seven-quadratic-both-s-one-shared-double/LEDGER.md) covers both overlap sizes.
* If they are \((2,1)\), the only possibilities are one observed D in common or none. Use the [mixed shared-D ledger](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-share-arithmetic/LEDGER.md) in the first case, and the complete mixed-disjoint assembly above in the second.
* If they are \((1,1)\), the two observed D labels coincide or differ. Use the [shared two-S ledger](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-shared/LEDGER.md) or the [complete disjoint \((1,1)\) ledger](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-large-factor/SYNTHESIS.md).

The stated both-singleton genuine-quadratic exactly-seven-clock chart is exhausted. This ledger does not independently reprove the endpoint-census or affine/constant-graph packets and says nothing about additional clock labels. The exact arithmetic and selected scalar Lean modules are separate proofs, not one end-to-end native Lean theorem. The general stage interval remains unchanged.
