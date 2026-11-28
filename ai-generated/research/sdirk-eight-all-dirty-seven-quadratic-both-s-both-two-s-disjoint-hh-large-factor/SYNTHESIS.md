# Exact characteristic-zero disjoint \((1,1)\) closure

Scope: strict ten-stage SDIRK of ordinary order at least eight, every literal quadratic defect nonzero, exactly seven distinct clock labels, genuinely quadratic singleton graph, both literal endpoints singleton. In each actual three-row end prefix there is one later singleton and one doubled row, and the observed doubled labels at the two ends are different. \(a,b\) are the normalized offsets to the later singleton at each end. All decisions use the true phase and mirror without permuting stages. No coefficient-field ordering is used.

Use the actual [phase and scale setup](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-scale/README.md). The possible same-end laws are A2 (high), A3 (low), and star (low). The two literal star orders expose the same paid pair data. The weighted mirror handles reversals.

| Actual law pair and slice | Complete exclusion |
|---|---|
| A3/A3, A3/star, star/star, unequal \(a,b\) | [Low/low off-diagonal](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-ll-offdiag/README.md), with [low-law scale boundaries](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-low-boundaries/README.md) |
| A3/star, equal \(a,b\) | [Low-law mixed equal-offset boundary](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-low-boundaries/README.md) |
| A3/A3, star/star, A2/A2, equal \(a,b\) | [Same-law diagonal](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-equal-offsets/README.md) |
| A2/A3, A2/star, any \(a,b\) allowed by the six distinct labels | [Lost scale rank and regular \(Q=0\)](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl/README.md) plus [full univariate off-\(Q\) residual proof](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual/README.md) |
| A2/A2, unequal \(a,b\) | Exhausted below |

In the high/high off-diagonal slice, first use [lost R scale \(M=0\)](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-rankzero/README.md), then [regular scale but zero odd quartic pivot \(J\)](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-odd-pivot/README.md). All remaining clock data are in the explicit regular mirror-folded system with \(s=a+b,z=ab\). The [exact projection identities](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md) give four exhaustive branches:

1. \(F=0\): [projective shared-curve proof](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-rank-curve/README.md), including the loss of every rank-root coefficient.
2. \(F\ne0,\ C(s)=0\): [pure-\(s\) factors](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md).
3. \(F\ne0,\ C(s)\ne0,\ G=0\): [degree-16 diagonal fibre](README.md).
4. \(F C(s) G\ne0\): [remaining two small factors](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md).

The case list does not treat the mixed-count disjoint \((2,1)\) chronology. It does not close larger clock counts or yield a global stage-minimum improvement. The exact polynomial and fixed-place arguments are verified by their replay scripts with scalar Lean companions, not one complete Lean theorem for this assembly.
