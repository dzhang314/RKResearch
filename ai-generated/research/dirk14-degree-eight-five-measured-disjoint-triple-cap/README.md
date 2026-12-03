# Disjoint five-label triple multiplicity cannot extend

This is the real five-measured degree-eight \(13+7\)
fold with all new labels disjoint from the old measured
hull, and numerical multiplicities \((3,1,1,1,1)\).
We exclude both a triple origin and a proper triple.
Only the original scalar and weighted adjoint identity
are needed, not a transport of all rooted profiles.

## Common five-label consequence of the actual rooted conditions

Let \(M=N^\top\) in physical reverse order, so \(M\)
is lower triangular; let \(w\) be the physical new
weights, \(\pi\) pool equal numerical labels, and
\(K=\ker\pi\), of dimension two. The degree-five old
hull is \(B\), and old output is supported at its five
distinct old labels including the physical old origin
\(X=1\). All new labels are disjoint from \(B\). Use
the actual \(BP_3\subset Z_9\) and original shifted
moment identities of the
[five-measured transfer](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md).
Define \(W_j=Z_j^\perp\) and
\[
 D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}
                  \qquad(0\le j\le4).
\]
Here clocks multiply coordinates; all weights may be
signed, zero individually, or zero in a numerical pool.

The true \(BP_4\) interpolation on five off labels gives
\(W_{10}\subseteq K\). The positive scalar test \(XB^2\)
guarantees a live proper new row. At the first such row
\(i\), \((D_2-XD_1)_i=w_iX_i^3/6\ne0\):
earlier weighted donors can only have clock zero and
self cancels. Thus \(W_{11}\ne0\), using
\(XW_{12}\subseteq W_{11}\). Equality
\(W_{11}=W_{10}\) would make that space invariant under
\(X,M\) and contain \(D_1,D_2\). The
[causal scalar quotient](../dirk14-degree-eight-three-distinct-repeat-cap/README.md#actual-vertical-flag-and-strict-rank-drops)
applies to this space inside \(K\): choose rightmost
pivots in original forward chronology within each
label, retain constants and clock equivariance, and
transport \(D_1,D_2\) to zero in the true scalar
system. The projected positive \(XB^2\) still gives
a live proper row, impossible by its first proper
primitive difference. This transport is only scalar.
Consequently \(W_{10}=K\), and \(D_0,\ldots,D_3\)
are vertical. The same quotient rules out
\(MK\subseteq K\). Since \(MK\subseteq W_9\),
the numerical space \(\pi MK\) annihilates
\(BP_3\); it is the nonzero one-dimensional cofactor
on the five distinct labels. Every nonzero member
has nonzero entry at every label, by four-column
Vandermonde interpolation and \(B\ne0\) there.

## Triple at zero

Only the origin can support \(K\). The first live proper
row \(i\) instead has \((D_2-XD_1)_i=w_iX_i^3/6\ne0\),
contradicting verticality. This argument neither pools
the first proper row with another physical coordinate
nor assumes a live physical origin.

## Proper triple and the compensating-charge support

Write \(s\ne0\) for the proper triple. There is a live
proper singleton \(y\): otherwise there are at most seven
numerical sites carrying global scalar output (old five,
\(s\), and possibly a new origin). If at most six carry
output, their hull square has positive integral and zero
output within degree thirteen. If seven do, one is the
old endpoint \(1\), so use \(1-X\) times the square
of the other six sites instead. Select \(y\) as the first
live proper singleton in physical reverse order.

At \(y\), \(D_0,\ldots,D_3\) are zero individually.
If no earlier live origin exists, the only potential
weighted donors have labels \(s,y\), and the input
\((T-s)^2(T-y)\) has nonzero primitive
\(-y^2[(y-2s)^2+2s^2]/12\). Thus a physical singleton
origin \(O\) is live and precedes \(y\). The degree-three
null input \(T(T-s)(T-y)\) then gives \(y=2s\),
though the contradiction needs only the nonzero
actual weighted \(s\)-tap at \(y\):
if that aggregate were zero, the \(D_2-yD_1\)
comparison would again give \(w_y y^3/6\ne0\).
At \(O\), earlier weighted proper donors have
only label \(s\), and \(D_1(O)=0\) tells us
the weighted aggregate into \(O\) from the three
\(s\) columns is zero.

Let \(u\) initially equal \(w\) on the three physical
\(s\) coordinates and zero elsewhere. If any physical
\(s\) copy is future of \(y\), add \(-\sum_i u_i\) to
that one coordinate. This new comparison input lies in
\(K\); the change affects neither \((Mu)_O\) nor
\((Mu)_y\) by literal reverse triangularity. This is
not a change to any tableau weight. If no such copy
is future of \(y\), all three \(s\) receivers precede
the first live proper singleton. The null input
\(T(T-s)\) at each of the three receivers kills all
earlier weighted donors, including any clock-zero
row and the \(s\) selves. Its primitive is \(-s^3/6\)
at \(s\), so the true pooled \(D_1,D_2\) give
zero \(s\) pool. In this case the unmodified
comparison input \(u\) already lies in \(K\).

In both cases \(Mu\) has zero entry at the singleton
origin and nonzero entry at the singleton \(y\).
This is impossible for \(\pi MK\). The proof allows
all triple-copy placements and any individually
dead or zero pooled coordinates, and does not
identify the three original stage profiles. The replay
checks the scalar identities and separately verifies the
compensating support at all 210 assignments of the triple
positions and an earlier singleton origin and later \(y\).

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
