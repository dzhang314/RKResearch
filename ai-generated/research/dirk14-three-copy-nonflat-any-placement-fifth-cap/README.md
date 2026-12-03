# All original-copy placements at the five-label unequal return

The two polynomial identities below extend the
[late-original seventh exclusion](../dirk14-three-copy-nonflat-late-original-seventh-cap/README.md)
to every placement of the original proper copy when the
first unequal-height return occurs with exactly five
previous numerical labels. They do not alter the
[positive literal six](../dirk14-three-copy-nonflat-late-original-six/README.md).
The exclusion is of a next **separated** receiver. A first unequal
return after more than five numerical labels is not covered.

Retain the three low marked and six scalar original actions
and degree bounds of those proofs. In the
[one-proper-repeat rank-four chart](../dirk14-three-copy-one-repeat-pre-anchor-rank/README.md)
assume individually live scalar weights on the proper labels,
nonzero cardinal \(\mathsf H\) pools, and nonzero
\(\lambda\in P_1\) in the actual \(G=\lambda\mathsf H\) law.
At a proper singleton, the normalized height vanishes
exactly when \(\lambda\) vanishes there. In particular two
distinct exterior singleton heights cannot both be zero.
The local argument more generally needs only this last
nonzero-height condition.

## Recover the same primitive identity without chronology

Put the repeated label at \(1\) by nonzero scaling. If the
first unequal return occurs with five numerical labels,
write the exterior proper hull as
\[
 R=Y^3-sY^2+tY-u,\qquad F_4=Y R,\qquad F_5=(Y-1)F_4 .
\]
Here \(F_4\) is now a numerical hull, **not** an assertion
about the first four physical rows. The
[actual five-label return criterion](../dirk14-three-copy-nonflat-late-original-six/README.md#the-exact-five-label-return-criterion)
gives \(JF_5(1)=0\) and exterior normalized heights
\(r(Y)=\alpha Y e(Y)\), \(e=Y^2-Y+1/5\).
Consequently \(\alpha\ne0\), since otherwise all three
exterior heights would vanish. The scalar primitive is
equivalent to
\[
                         u=1/5-3s/10+t/2 .
\]
This is the exact integral of \(R\) against \(Y(1-Y)\).

Set \(A=5s-5t-4\). The two explicit remainders are
\[
 \operatorname{rem}_e R=-\frac{(2Y-1)A}{10},\qquad
 \operatorname{rem}_e\!\bigl(Jr/(\alpha Y)\bigr)
                         =-\frac{2Y-1}{60}.
\]
If \(A=0\), \(e\) divides \(R\), so both distinct roots of
\(e\) are exterior proper singletons with zero heights.
This violates the stated height condition. At live \(A\)
define
\[
 k=\frac{\alpha}{6A},\qquad
 \ell=\frac{Jr/(\alpha Y)-(k/\alpha)R}{e}\in P_1 .
\]
The remainders show exact divisibility, and comparison of
the leading coefficient gives \(k=\alpha(1/4-\ell')\).
Thus \(Jr=\ell r+kF_4\) with \(k\ne0\), without invoking
that identity on any earlier forbidden donor.

## Preserve the physical marked proof

On **every** prior physical row the two inputs
\((Y-1)g,\ Y(Y-1)g\) agree with the scalar polynomials
\((Y-1)r,\ Y(Y-1)r\): both inputs vanish at both copies,
and agree by actual heights at the other labels. This
fact restricts to the available donors of each earlier
row even when the original copy at \(1\) came first.
The degree-three output polynomials therefore still
follow from the same proper-site primitive evaluations.
The scalar blind input \(F_5\) is likewise zero on all
those physical donors. No rows are merged and no signed
scalar weights are divided by in this transfer.

All the hypotheses of the original debt calculation
are now paid. In particular the exact formula
\[
     \frac{30 k\,Y^2(Y-1)^3F_4(Y)}{C(Y)^2}
\]
still excludes a separated receiver, with the same
undivided mixed equation excluding the polar. It depends
only on the true available labels and low actions,
not on the position of the earlier copy.

Combined with the no-return proof at at most four
numerical labels, this requires at least **six** prior
numerical labels for the first unequal proper return in
any completed one-repeat rank-four chart with further
proper receivers. In this specific twelve-new-row fold
there are eleven proper physical rows and only one
repeat, so there must indeed be more fresh proper
receivers after a five-label return. This is not a
global impossibility for the fold, or a new width bound.
The zero-\(A\) branch remains outside the result if two
distinct exterior singleton heights are allowed to vanish.

## Replay

The replay checks both symbolic remainders and the
primitive recovery, in addition to its pin on the exact
unchanged debt theorem.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
