# Every six-live-label multiplicity pattern fails the exact Lobatto support test

In the seven-old/two-zero-helper/local-\(D_1\) fold, **no**
real ordinary order-fourteen tableau can have exactly six distinct
ordinary proper labels among nine ordinary positions with all
six pooled weights nonzero. This includes triple, quadruple and
multiple binary repeats in arbitrary physical chronology. It is
not an unrestricted real width bound and does not cover additional
zero-pooled ordinary groups.

## Exact scalar support

Use the literal old rows, decoder, two first raw zero helpers,
three restores and original defect lift of the
[repeated-proper fold](../dirk14-seven-old-repeated-proper-donor/README.md),
with one early/terminal opposite live co-site pair surrounding the
nine ordinary positions. Every ordinary physical output weight is
live, all ordinary labels are strict proper, and the co-site is
proper and distinct from them. Keep actual \(D_0=0\) and localized
\(d=D_1=w_i x^2/2\) supported on the co-site in reverse \(X=1-c\)
coordinates. All scalar moments through degree 13 hold at the two
old endpoints and the effective ordinary labels; the cancelling
co-site contributes zero.

In \(U=2X-1,\ I=\frac12\int_{-1}^1\), if there were at most five
distinct ordinary labels with monic hull \(Q\), the scalar
quadrature of \((1-U^2)Q^2\) would be zero while its true positive
integral has degree at most 12. Thus at least six distinct proper
ordinary labels are necessary. With exactly six, the monic hull
must satisfy \(I((1-U^2)Q U^j)=0\), \(0\le j\le5\):
these polynomial degrees are at most 13 and all scalar sites
are zeros. This monic polynomial is unique: subtract two such
polynomials and test the difference, of degree at most five,
against itself under the strictly positive interior weight
\(1-U^2\). The exact moment receipt identifies
\[
                   429Q(U)=429U^6-495U^4+135U^2-5 .
\]
This is the proper Lobatto-8 hull, determined by the actual
scalar rule, not an imposed quadrature template. The replay gives
six disjoint rational sign-change isolators in reverse \(X\)
units; as a degree-six polynomial it has exactly those six
real, simple, proper roots.

## First physical appearance and exact quartic moments

Under ordinary order fourteen, the original padded-tree
comparison for \(p\) leaves uses tree size \(|\tau|+p+1\).
It therefore gives \(D_p\perp Z_{13-p}\) for \(p=1,2,3,4\)
after exact triangular expansion of \(c^p=(1-X)^p\), as in
the [actual marked-order derivation](../dirk14-seven-old-repeated-proper-order14-tail-cap/README.md).
The old/new lift is the original one of the unchanged decoder
fold, valid for \(p=4\) as well: scalar precision is ample for
its degree-four cardinals and their primitives. The first actual
unary step gives \(h=N^\top d\perp Z_{11}\); its polynomial
decoder correction cancels against the local opposite \(d\).
The old true \(Z_7\) polynomial/helper span persists on the
seven distinct proper labels including the cancelling pair
(evaluation of \(BP_4\) remains injective there).
The actual size-eight and size-nine bushes extend the span
in \(Z_9\) to \(BP_6\), \(B=U^2-1\). Thus every \(D_p\) just
listed and \(h\) has **zero pooled value** on all seven proper
labels, by a square seven-site Vandermonde after multiplying
by \(B\), and zero on both original raw helpers. No signs of
the output weights are used in this step.

Let \(y\) be the ordinary label whose **first physical occurrence**
is latest among the six first occurrences. Combine the columns
of **all** ordinary physical copies at \(y\).
Their final co-site taps cancel:
\(w_f\sum_{j:X_j=y}N_{fj}=(w_f/d_f)\sum_{j:X_j=y}h_j=0\).
The equality uses the earlier co-site member preceding all
ordinary columns, so it cannot contribute to any \(h_j\) there.
Likewise the two raw helpers precede these columns.
Because \(D_0,\ldots,D_4\) have zero sums over that group,
division by its nonzero pooled ordinary weight gives actual
quadrature exact through degree **four** for
\(\int_0^y\). The only ordinary reachable labels are \(y\)
and labels with at least one physical copy after the first
occurrence of \(y\). Every such *different* label has its own
first occurrence strictly before \(y\), so each consumes one of
the \(9-6=3\) extra copies. There are at most three different
extra labels, independent of how many copies of \(y\) follow.
This is a causal support count for the combined original
columns; it does not order the clocks by numerical value.

Thus the support is contained in \(\{y\}\cup S\), with at most
three further distinct Lobatto labels in \(S\). The polynomial
\[
                         (T-y)\prod_{s\in S}(T-s)
\]
vanishes on the entire support and has degree at most four.
Its required primitive at \(y\) would have to vanish.

## Exhaustive strict rational obstruction

There are \(6(1+5+10+10)=156\) choices for \(y,S\). The two
independent exact receipts use rational intervals for all six
roots and evaluate the primitive by ordinary polynomial
arithmetic and Horner interval bounds. All 156 intervals
strictly avoid zero, with absolute values \(>4/10^6\).
Including the empty set, the negative/positive counts for
\(|S|=0,1,2,3\) are respectively \((6,0),(7,23),(46,14),(16,44)\).
Hence not even the largest allowed combined support can pay
the required scalar primitive. No cases are dropped based
on estimated sign or a tolerance.

## Replay

Python 3 standard library only. Independent stock Lean
4.36.0 receipt, without Mathlib, checks the six rational
moments, sign-change/disjointness guards and all 26 supports
at each of the six endpoints. This is an arithmetic receipt,
not a formalization of the real tableau implication above.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
    env -u LEAN_PATH lean -j1 LobattoSupportReceipt.lean | diff -u expected-lean.txt -
