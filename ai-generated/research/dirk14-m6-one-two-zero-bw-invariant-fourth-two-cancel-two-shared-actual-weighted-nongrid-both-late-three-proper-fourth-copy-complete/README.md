> **Withdrawn as an exclusion of original tableaux.** The proof uses an unproved elimination of the exterior clock. See the [correction](CORRECTION.md). The historical argument below is preserved for audit.

# Real DIRK14 M6 (1,2): the first nongrid signed copy cannot open fourth

**Scope.** Original real ordinary width-19 order-14 DIRK,
full \(E_{11}\), original M6 \((1,2)\), nonzero numerical
\(q\) pools, nonlocal cubic \(d\), zero \(bw\) pools,
true \(F_4=U_f\), and \(h=e=2\) with its two actual
mismatched proper shared heads. Work in the
[actual both-late nongrid chart](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md).
The two opposite nonzero ordinary copies \(j,p\), in
true reverse order, are both forward later than \(i_3\).
Suppose there are exactly three proper weighted
predecessors of the second copy \(p\) in reverse.
Then the first copy \(j\) cannot be the fourth
distinct nonzero weighted debut. This is a timing
restriction in the stated original chart only.
The earlier three openings, and the unrestricted
real width-19 question, remain separate.

Let \(\eta\) count the actual off-pair ordinary-zero
exteriors strictly forward later than \(i_3\), as in
the exact both-late tail count. That proof gives
\(0\le\eta\le2\) and \(i_3=13-\eta\), with precisely the
literal terminal, the two copies, four proper weighted
rows (the last one \(i_3\) in reverse), and those
\(\eta\) exteriors in the true tail. The fourth-debut
premise means the first three nonzero weighted
debut raws are exactly the three genuine proper
predecessors of \(p\), all strictly before \(j\) in
reverse. Call their last one \(c\). No other nonzero
ordinary donor can intervene in this prefix.

* If \(\eta=2\), the already proved
  [complete two-exterior dispatcher](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-complete/README.md)
  excludes it, in fact for every signed-copy position
  in this three-proper chart.
* If \(\eta=0\), the
  [exterior-free fourth-copy high test, case A](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-no-prior-late-tests/README.md)
  excludes the actual fourth proper continuation.
* If \(\eta=1\), the single exterior \(X\) cannot be
  before \(c\), by the
  [one-exterior early result](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-one-exterior-early/README.md).
  Its other possible positions are disjoint and
  exhaustive:
  * After \(p\): the
    [exterior-free fourth-copy high test, case B](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-no-prior-late-tests/README.md)
    excludes the first true exterior after both copies.
  * Between \(c,j\): the
    [pre-copy finite exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-pre-copy-finite/README.md)
    uses the fixed proper three-row prefix and all
    three actual high pair conditions. It covers
    every actual proper and pair ratio, not just a
    pure-ratio subcase.
  * Between \(j,p\): the
    [complete between-copy exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-regular-exclusion/README.md)
    joins the protected actual mean, its zero-ratio
    and exceptional cases, the excluded singular-mean
    cubic, and the final monic corrected projection.
    Its exact division takes place in characteristic
    zero, with no unproved degree or integrality of an
    exterior value.

These are statements about the actual reverse physical
order; there is no assumption of monotone numerical
clocks. The two signed ordinary copies are never merged
into an independently reweighted tableau.

The short replay pins each direct predecessor and
checks its canonical receipt. Each of the arithmetic
parents separately provides its two independent exact
modes; use them for independent cold computation of
the corresponding branches. No new stage interval
or Lean statement is made by this join.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

