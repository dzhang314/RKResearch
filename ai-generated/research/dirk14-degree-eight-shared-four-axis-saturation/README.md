# A full-support three-plane on four measured shares saturates size eight

This is a **local clock-transfer lemma** for the
[degree-eight decoder](../dirk14-degree-eight-seven-new-filter-transfer/README.md).
It uses the actual old evaluation at each shared numerical label.
It does not assume any weight or mass is nonzero. The conclusion
concerns the true rooted residual through size eight, not
saturation of the size-nine dual itself.

Let \(E_m\) be the span of the original stage profiles of trees
through size \(m\), and put \(Z(v)=v_n-P_v(X_n)\), where the
old degree-eight decoder polynomial \(P_v=D(v_o)\) is written
in the reflected variable \(X=1-c\). Set
\(W_m=Z(E_m)^\perp\). At each of the six original measured
old sites, the decoder gives that literal old row's value.
Let \(S\) consist of four distinct shared new labels, and
\(E_S\) of the four corresponding new coordinate axes. No
other old or new sites are involved in the lemma.

## Exact shared clock transfer

For \(v\in E_8\), \(Xv=v-cv\in E_9\) by original
leaf padding. The exact original identity is
\[
 X Z(v)-Z(Xv)=\bigl[D(X_o v_o)-X D(v_o)\bigr](X_n).
\]
The polynomial on the right vanishes at **each original
measured old row**, since each of its two terms has the
same literal value there. In particular it vanishes at
every new site in \(S\). Equivalently, in reflected
coordinates its degree-at-most-nine remainder is a
multiple of the old measured hull \(B\); no payment
of its top degree-nine term is needed. Thus for any
\(q\in W_9\cap E_S\), pairing with \(q\) gives
\[
                   Xq\in W_8.
\]
This argument does not assume a global degree-eight
clock transfer or replace either row of any shared
site with a virtual average.

## The four axes

Suppose \(V\subseteq W_9\cap E_S\) has dimension at
least three and coordinate support all of \(S\).
Then \(V+XV\subseteq W_8\cap E_S\). If \(\dim V=4\)
this already contains \(E_S\). Otherwise, if
\(XV\subseteq V\), every polynomial in the diagonal
clock operator also preserves \(V\). The Lagrange
projector of a shared label is just its physical
coordinate projection on \(E_S\); distinctness
makes all three denominators nonzero. Full support
then places each of the four independent coordinate
axes in \(V\), contrary to its dimension three.
Therefore \(V+XV\) has dimension four, and \(W_8\)
contains every shared coordinate axis. Every actual
profile through size eight matches its measured old
value **individually** at these four sites.

For example, an actual \(H\in W_{11}\cap E_S\) with
all four entries nonzero gives
\(H,XH,X^2H\in W_9\) by the already earned higher
clock transfers. This is a rank-three, full-support
plane; the last shared transfer gives the fourth
direction \(X^3H\in W_8\). Rank three *alone* is
insufficient: a three-axis coordinate subspace is
diagonal-invariant and misses the fourth site.

The symbolic replay verifies the factored clock
commutator, all four spectral projectors, and the
full four-height Vandermonde minor; it also checks
the three-axis exception. The general support
argument is the one above.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
