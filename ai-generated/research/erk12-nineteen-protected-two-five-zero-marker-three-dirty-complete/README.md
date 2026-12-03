# Complete three-dirty exclusion for the protected zero-marker two/five chart

**Theorem (written).** There is no real strict nineteen-stage ordinary
rooted ERK12 tableau in the following actual chart:
\[
 \begin{gathered}
 C=\operatorname{diag}(A\mathbf1),\quad Y=I-C,\quad
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\\
 (\dim L_4,\dim L_5;r,q)=(4,5;2,5),\qquad Q=0,
 \qquad \dim L_3=2 ,
 \end{gathered}
\]
with the **two-layer** lower core and **exactly three dirty
effective head labels**, equivalently exactly four effective clean
head labels. Here \(F_j,L_j,r,q,Q\) are the original flags and
marker in the
[fixed-cardinal ledger](../erk12-nineteen-protected-two-five-zero-marker-cardinal-closure/README.md).
The theorem is stated for original tableaux, since the
[positive normalization](../erk12-nineteen-protected-two-five-zero-marker-positive-normalization/README.md)
is an actual strict order-preserving tableau change which retains
these flags and core type. All subsequent proofs work in that
normalized tableau's literal rows. In particular no reduced
weighted tableau is substituted for ordinary order.

This is a dispatch of written original-tableau deductions and
exact arithmetic certificates, not a native Lean theorem.
It leaves the **one-dirty, six-clean** rank-two two-layer
zero-marker alternative untouched. It does not exclude all
protected width nineteen or all width nineteen. The unrestricted
real stage interval remains **19–20**.

## 1. Genuine census and first-cut alternatives

The [three-dirty charge proof](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-charge/README.md)
gives the actual two ordinary singletons at origin and terminal,
the first positive scored interior \(x\) as a clean singleton,
four positive fixed clean head groups each with one clean
mate and one nonzero scorer, and five dirty indicator blocks.
The three dirty heads are distinct labels, disjoint from the
four paired clean labels, and each has precisely two original
members. The literal first member of every one of the five
dirty blocks lies before \(x\). Each unseen clean mate lies
strictly before the second positive score, by the
[actual cardinal theorem](../erk12-nineteen-protected-two-five-zero-marker-cardinal-closure/README.md).
The \(p=2c_3\) clean raw mate is physical 5 and seen
before \(x\); hence at least one of the four other fixed clean
labels is seen (has its clean member strictly before the
first positive score).

Let \(k\) be the number of those four seen clean labels and
\(d\) the number of the three later dirty peers strictly
before that score. No other raw types are left. The actual
score index is
\[
                                      i_x=7+k+d .
\]
The [actual grade-six singleton and penultimate tap](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-weighted-cuts/README.md#1-literal-support-and-the-actual-grade-six-first-score-axis)
give \(i_x\le13\), not a cap on a shortened or reindexed list.

## 2. Exhaustive original-coordinate dispatch

* \(k=1\): the [three-unseen polynomial cut](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-unseen/README.md)
  independently excludes this possibility.
* \(k=2\): the [physical timing](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-two-unseen-timing/README.md)
  forces \(i_x=9\), first unseen mate 10, second unseen mate
  11 or 12. The
  [mate-at-12 exclusion](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-twelfth-mate-exit/README.md)
  rules out the latter. With the second mate at 11 the
  [next literal stage test](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-eleventh-mate-exit/README.md)
  excludes both dirty and scored possibilities at actual 12.
* \(k=3\): the
  [physical timing](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-three-seen-timing/README.md)
  forces \(i_x=10\), with the sole unseen clean mate and
  the first later dirty peer at actual 11/12, in either
  order. Both are ruled out by the
  [two independent fixed-field cuts](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-three-seen-exit/README.md).
* \(k=4\): the census and \(i_x\le13\) give \(d=0,1,2\).
  The independent proper paid cuts exclude respectively
  [first score 11](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-all-seen-eleven/README.md),
  [first score 12](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-all-seen-twelve/README.md),
  and [first score 13](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-all-seen-thirteen/README.md).
  The last proof treats a potential same-clock early/late
  dirty peer before using the added polynomial root.

This is exhaustive for the three-dirty alternative.
The [one-dirty axis reduction](../erk12-nineteen-protected-two-five-zero-marker-one-dirty-axes/README.md)
is a separate, still conditional result. No member of its
two-late-axes topology was rejected by this dispatch.
