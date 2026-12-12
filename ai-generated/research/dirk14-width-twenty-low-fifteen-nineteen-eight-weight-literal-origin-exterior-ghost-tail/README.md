# Exterior ghost deletion and early weighted chronology

Throughout, consider the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, and a weighted literal first class. An exterior ghost is an actual unweighted row outside the dirty pairs. Let the first and second nonorigin physically weighted rows be \(r_0,r_1\), as physical row indices counted from \(1\).

**Tail deletion theorem.** If an exterior ghost \(g\) is later than \(r_0\), its physical suffix cannot have at most four distinct unweighted dirty labels with at most one later unweighted dirty raw per label. This theorem uses neither the invariant-mask exclusion nor the all-debut chronology.

**Chronology theorem.** Assume the first three proper retained base-live debuts have live sixth head and that there are one or two weighted exterior singletons. Then all exterior ghosts precede \(r_0\). In particular this holds throughout the two-exterior branch, by the [invariant-mask early-live theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md). With the [all-debut chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-chronology-join/README.md), in either of these all-live cases at most two unweighted raws follow \(r_1\), so \(13\le r_1\le15\).

The results are structural restrictions on the normalized chart, not a new unrestricted stage bound.

## 1. No weighted or dirty tap into an admissible late ghost column

The [physical mask flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) gives \(\mathbf e_g\in K\subset F_7\) for the actual exterior ghost coordinate \(\mathbf e_g\). The literal first class is weighted, so no exterior ghost is an excluded first mask direction. Advancing this actual vector gives \(A\mathbf e_g\in F_8\). Its ordinary weighted moments against scalar powers through degree five vanish by the grade \(8+5=13\) pairing. Its value at the literal first weighted raw is zero by actual lower triangularity. The eight weighted clocks are [distinct](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-distinct-clock/README.md), with the literal first at zero. Thus on the seven proper weights, the moment conditions are the six Vandermonde tests up to degree five. Every nonzero vector in their weighted nullspace has all seven coordinates nonzero: a zero coordinate leaves at most six distinct nonzero weights and the six scalar tests are injective there. But \(g>r_0\) forces \((A\mathbf e_g)_{r_0}=0\). Hence the actual column \(g\) is zero at all weighted raws. No pooled adjacency or projected coefficient matrix has been used.

The [actual adjoint flag](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#1-what-the-actual-ranks-pay) gives \(\mathbf q P(C)\in M_5=\operatorname{Ann}E_8\) for every \(P\) of degree at most three. By genuine grade advance \(AE_7\subset E_8\), the transpose advance of each such covector is in \(M_6=\mathbf q\mathcal P_4(C)\). Its coordinate at the exterior \(g\) is zero. Consequently
\[
                \sum_{l\ \mathrm{dirty}}
                     q_l P(c_l) A_{lg}=0\qquad(\deg P\le3).
\]
Only unweighted dirty raws later than \(g\) can contribute: the weighted taps were just shown to vanish, and earlier taps are zero by triangularity. If those later raws have at most four distinct labels, with no repeated raw at a label, the four scalar tests force \(q_l A_{lg}=0\) at every contributor. Each actual dirty \(q_l\ne0\), so the tap is zero. The no-repeat condition concerns later **unweighted dirty** raws only, not all physical clocks or any pooling of ordinary weights.

## 2. Exact deletion and the width contradiction

Suppose a ghost \(g>r_0\) satisfies that suffix hypothesis. Delete every exterior ghost whose physical index is at least \(g\). Every deleted column satisfies the same hypothesis, since its dirty suffix is a subset of the one at \(g\). Section 1 makes it zero at all weighted and all dirty retained raws. The only other retained raws are earlier exterior ghosts, where it is zero by lower triangularity. Thus the original coefficient matrix has **no tap from any retained row into any deleted column**. Induction on rooted extension and rooted sum shows that restricting every original rooted weight vector to the retained rows gives exactly the corresponding vector of the principal subtableau. This prevents any indirect contribution from deleted ghosts, even when deleted rows feed each other. All deleted weights are zero, so the elementary weights through order fourteen stay unchanged.

At least one row was deleted. If there are fewer than nineteen rows left, appending zero rows with zero weights pads the result to nineteen without changing any elementary weight or lower triangularity. This contradicts the [original real nineteen-stage exclusion](../dirk14-width-nineteen-original-complete-audit/README.md). This proves the tail theorem independently of the later arithmetic and all-debut statements.

## 3. All exterior ghosts are early in the specified all-live cases

Here the retained base is from projection along the full \(K\) of the [physical mask flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#3-prefix-mask-compensation-and-first-possible-completion), not just the four-dimensional \(U\). Because the literal first class is weighted, \(K\) contains every unweighted class indicator. A ghost singleton is removed outright; the earlier raw of an unweighted pair is removed and its later raw has scalar base zero. Thus the proper retained base-live debuts in this section are exactly the first physical occurrences of distinct nonzero **ordinary weighted classes**. An unweighted pair at \(\sigma\) may appear physically before the third such debut, but is never counted among these proper base-live debuts, even if its clock coincides with a weighted class.

We first check that no pair completes **strictly before the fourth** distinct proper retained base-live debut. On the actual prefix immediately before the fourth, let the first three proper base-live labels be \(a,b,c\), and use the scalar family
\[
                 P\in x(x-a)(x-b)(x-c)\mathcal P_2 .
\]
Impose the one condition that its values on the full physical prefix mask lie in \(U=F_6^0=\ker_K\alpha\). Each mask class is compensated as a whole once its earliest raw is in the prefix. The compensated input is zero on the full prefix. The projected real grade-seven discrepancies are the negatives of its primitives on \(a,b,c\), and belong to the head times the affine clock polynomials. The three primitive evaluations have rank three before the one cut: a kernel primitive would have four distinct double roots in degree at most seven, including the literal origin. Thus their image after the cut has rank at least two. If any dirty pair has completed, its two equal scalar values with unequal heads force the affine multiplier to vanish at that pair's clock. For a masked completed pair the scalar value on the retained later raw is zero and its head nonzero, with the same consequence. This would leave image rank at most one, a contradiction. This argument concerns the full prefix, including repeated and masked physical raws between the third and fourth proper debuts.

If the first three heads are live, an ordinarily weighted raw among their three debuts is impossible, since \(F_6\) is zero at all weighted raws. If the first nonorigin weighted raw occurs strictly before the fourth proper debut but is not itself among the first three debuts, its weighted dirty class must already have appeared at its unweighted helper. It would complete that pair too early. A weighted exterior singleton instead debuts at its own raw. Therefore \(r_0\) is at or after the fourth proper debut, and the first three proper debuts are unweighted helpers of three distinct weighted dirty pairs before \(r_0\).

Let \(m\) be the number of weighted exterior singletons and \(z\) the number of unweighted dirty pairs. The physical count is \(7-z+m=8\), or \(z=m-1\).
* For \(m=1\), all seven dirty pairs are weighted and have one unweighted helper each, with distinct dirty labels. At least three helpers precede \(r_0\), leaving at most four later.
* For \(m=2\), six dirty pairs are weighted. At least three of their distinct unweighted helpers precede \(r_0\), leaving at most three. The unique unweighted dirty pair supplies the single missing class in \(K/U\): \(U\) is the four exterior ghost axes by the [two-exterior invariant-mask argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md#1-the-actual-one-clock-cut). The rank-five prefix test forces its earliest raw to occur by the third proper debut: otherwise the one-cut functional would vanish on the full test family, contradicting its three independent primitive evaluations. Thus at most the second raw of this pair is after \(r_0\), and its dirty clock is distinct from every other dirty label. Its possible numerical equality with an exterior weighted clock creates no second **unweighted dirty** raw in this suffix.

In either case every exterior ghost after \(r_0\) satisfies the tail theorem's forbidden hypothesis. This establishes the first part of the chronology theorem. The all-live premise holds for \(m=2\) by the separately checked invariant-mask result; for \(m=1\) it is explicitly retained.

## 4. The second nonorigin physical weight is at stage 13, 14, or 15

Use now the [all-debut theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-chronology-join/README.md): all seven proper weighted classes have debuted by \(r_1\). Consequently all \(m\) weighted exterior singleton raws (including a possible exterior origin) are in the first three ordinary weighted raws, since each such class's own raw is its debut. There are \(3-m\) weighted dirty members among these first three weights. Each can have at most one late helper. Every other weighted dirty class has had its helper already, since its ordinary weighted member is still later but its class has debuted. Finally each of the \(z=m-1\) unweighted dirty pairs has at most one late raw: there are none for \(m=1\), and the unique pair's earlier raw was already shown to be before \(r_0\) for \(m=2\). No exterior ghosts are late by §3. Thus there are at most \((3-m)+(m-1)=2\) unweighted raws after \(r_1\). Distinct physical classes at the same numerical clock do not change this count: the helper and exterior singleton rules concern actual class membership.

There are exactly \(8-3=5\) ordinary weighted raws after \(r_1\), so the number of all later physical raws is between five and seven inclusive. At physical width twenty this proves \(13\le r_1\le15\). The result does not specify the later dirty ordering or exclude a tableau in either interval endpoint.

## Replay

This is a source-only proof. The replay verifies the separate exact inputs of the tail theorem and its strengthened chronology consequences. It launches no arithmetic sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
