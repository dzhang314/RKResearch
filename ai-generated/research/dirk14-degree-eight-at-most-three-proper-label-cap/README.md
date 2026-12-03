# At most three proper new labels fail in the disjoint degree-eight fold

This is a **chronology-independent** scope extension for the
literal degree-eight \(13+7\) fold with six distinct measured
old sites, among them the physical old origin \(X=1\).
Only these old sites carry old output weights. All new
numerical labels are off the old measured hull \(B\).
Among the seven physical new rows there are at most
three distinct **nonzero** numerical labels. There may
be no new origin, one such row anywhere, or several
\(X=0\) rows; all individual and pooled weights are
allowed to be zero or signed. No row is deleted, and
no equality of two literal same-clock profiles is assumed.

This is a short weighted argument, distinct from the
stronger **equal-profile** assertion on the three-proper
singleton-first-origin subcase. There is no claim for
four proper labels, an old/new numerical overlap, or
another decoder.

## Scalar null input and actual weighted group projectors

Use the
[original degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md),
\(M=N^\top\), \(W_j=Z_j^\perp\), and
\(D_j=M(wX^j)-wX^{j+1}/(j+1)\).
The true degree budget gives \(D_j\in W_9\)
for \(0\le j\le4\), and \(BP_2\subseteq Z_9\).
Let \(S\) be the set of the nonzero new numerical
labels, and form the polynomial
\[
                       P(T)=T\prod_{x\in S}(T-x).
\]
Its degree is at most four. It vanishes on every new
physical donor, **including every origin if present**.
The actual scalar primitive on this input therefore gives
\[
                          Q=w\,JP(X)\in W_9
\]
from the corresponding linear combination of
\(D_0,\ldots,D_4\), where \(J\) integrates from zero.
In particular \(Q_i=0\) whenever \(X_i=0\), regardless
of its placement or weight. Testing \(Q\) against the
true \(BP_2\) sees all its nonzero-clock pools separately:
there are at most three distinct proper sites, and all
have \(B(x)\ne0\). Thus the pool of \(Q\) at every
numerical label is zero. With \(m_x\) the actual
new scalar pool at \(x\), this proves \(m_x JP(x)=0\).

There is a live proper pool, by the positive scalar
integral of \(X B(X)^2\) at degree thirteen; all old
weighted nodes and all new zero clocks are killed.
The polynomial \(JP\) has degree at most five and a
double zero at zero. Every proper zero of \(JP\) among
these new numerical labels is also double since
\((JP)'=P\). There is consequently only one such proper
zero \(x_*\), and precisely its scalar pool is live.
In particular \(JP(x)\ne0\) at every other nonzero
new label, and there are at most two of those canceled
groups.

The degree-eight clock commutator, in the exact form
\[
     X Z(v)-Z(Xv)=[D(X_o v_o)-X D(v_o)](X_n),
\]
is the evaluation of an old polynomial at the new
clocks. It is **constant within each numerical
group**, including all physical zero rows; this holds
also for its degree-nine term. Since *every* pool
of \(Q\) is zero, it annihilates the whole commutator.
For an actual profile \(v\) through size eight,
\(Xv\) is through size nine by leaf padding.
Consequently \(XQ\in W_8\), as well as \(Q\in W_8\).
No global unearned \(XW_9\subset W_8\) is being used.

The linear span of \(Q,XQ\) contains the actual new
weight vector restricted to each canceled proper
group: \(Q\) vanishes at \(x_*\) and at each origin;
on the remaining one or two numerical labels its value
is the weight times the nonzero scalar \(JP(x)\).
Use the degree-at-most-one Lagrange projector on those
one or two labels. Its only factors are their distinct
clock difference and the nonzero \(JP(x)\), not an
individual weight. For every actual input through size
eight, its weighted value at each canceled group is
therefore zero: its residual pairs to zero with this
restricted weight vector, and its decoder polynomial
contribution is constant there and paired to the
zero pooled weight.

## Scalar support and old causal contradiction

The possible live scalar support has six old sites,
one proper new label, and optionally a single numerical
new origin, regardless of its physical multiplicity.
If there were at most six live sites, square their
hull. If there were seven, at least one is an endpoint:
there are at most six proper labels because the old
physical origin is among the six measured sites.
Multiply the remaining six-site hull squared by \(X\)
at endpoint zero or \(1-X\) at endpoint one.
These test polynomials have degree at most thirteen,
positive integrals, and zero weighted values. Thus
all eight possible sites must be live. This already
rules out absent or canceled numerical new origin,
without assuming where it appears.

For every actual size-eight zero-baseline profile, the
six true \(X^j\) padded moments for \(1\le j\le6\) are
paid by ordinary order fourteen. Old \(X=1\) contributes
zero from its literal zero first row, and all new zero
rows are erased only **in these padded reads**. The
canceled proper groups contribute zero by the weighted
projectors just proved, without identifying their
physical profiles. The remaining six live proper
weighted values are annihilated by an invertible
Vandermonde matrix after factoring out the six nonzero
clocks. The five old proper values are individually zero
since those old weights are nonzero and no new label
is old. This re-earns actual purity through eight
at all six measured old rows.

By the
[causal Hermite bound](../dirk-stage-pure-causal-hermite-rank/README.md),
their actual old \(F_7\) has rank at most four. The
degree-eight decoder's exact \(F_6\) kernel has rank
four and its actual size-seven \(d\) satisfies
\(D(d)\ne0\), so \(F_7\) has rank at least five.
This is the obstruction.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
