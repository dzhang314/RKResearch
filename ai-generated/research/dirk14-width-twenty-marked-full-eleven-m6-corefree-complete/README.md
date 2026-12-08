# Complete zero-reverse-core exclusion of the full-eleven M6 double

**Theorem.** There is no original real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})
                                =(13,15,17,18,19,20)
\]
and zero maximal reverse clock-invariant core in \(M_6\).

This completes the corefree part of the full-eleven \(M_6\) double without a \(C(2)\), signed-pool, clean count, stage-abscissa sign, or forward invariant rank assumption. It is not an exclusion of that rank tuple for nonzero reverse invariant core, nor a new unrestricted real DIRK14 stage lower bound.

## Exact dispatch

The [common zero-pool completion](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-zero-pools-complete/README.md) excludes the case where the genuine escaping reverse \(q\) has zero numerical signed pool at every actual clock. It covers both later double placements, including the stated M6 tuple, without a \(C(2)\) premise.

For live numerical \(q\)-pools the [common live rank dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-dispatch/README.md) gives the genuine maximal forward invariant rank \(z\in\{1,2,3\}\) (rank zero and four are already excluded). Its flags use the actual high reverse bands, the genuine terminal, and precise actual projection; no smaller-tableau order condition is assumed.

* \(z=1\) is excluded by the [complete rank-one proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-one-complete/README.md), including all reflected/forward pole multiplicities and actual signed support roles.
* \(z=2\) with failure of \(C(2)\) is excluded by the [complete non-C(2) rank-two proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-nonc2-rank-two-complete/README.md). Under \(C(2)\), an invisible fourth \(F_4\subset U\) is excluded by the [complete invariant-fourth proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-two-invariant-fourth-complete/README.md), whose replacement arguments need no grade-eight clock closure. A visible fourth is independently excluded in both the [full fifth refund](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-two-visible-full-refund-complete/README.md) and [missing fifth refund](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-two-visible-missing-refund-complete/README.md) cases. These two alternatives are exhaustive for the actual \(U\subset F_5\) question.
* \(z=3\) under \(C(2)\) is excluded by the [complete rank-three C(2) proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-rank-three-c2-complete/README.md), including both physical zero-base residuals via the actual low support and exact pair reweighting, rather than a grade-eight premise. Failure of \(C(2)\) is excluded by the [complete non-C(2) rank-three proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-nonc2-rank-three-complete/README.md), whose preceding partial-refund projection and final degree-four/five causal interpolation exclude every actual fourth rank and pole allocation.

Thus all cases of the common live dispatch are excluded, as are all zero-pool cases. This proves the stated zero-reverse-core theorem.

The separate [M5 corefree completion](../dirk14-width-twenty-marked-full-eleven-m5-corefree-complete/README.md) had already excluded zero reverse core in the adjacent rank tuple \((13,15,16,18,19,20)\). The present result does not conflate those two tuples or transfer a rank-one advance between them.

## Replay

The shared verifier checks exactly the nine necessary scalar-pool and forward-rank dispatcher manifests and their entries. Their local exact arithmetic and written mathematical arguments are the evidence for the theorem; this join adds no duplicated arithmetic or Lean-native whole-tableau certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
