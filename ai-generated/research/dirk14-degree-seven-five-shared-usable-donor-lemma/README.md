# Five proper overlaps: every first off row needs four usable shared donors

Keep the literal 12+8 two-print fold, five proper shared
measured labels, sole first origin and seven distinct
proper new labels of the [five-overlap flag](../dirk14-degree-seven-five-shared-first-off-timing/README.md).
This is a necessary statement for ordinary order 14 within
that scope, allowing all signs and zero individual weights.
It is not a construction and does not exclude the two
surviving one-exception patterns below.

Use \(Q\) for the original eight-site new hull and \(W_i\)
for the **whole numerical weight** at a shared site. Write
\(\gamma=\Gamma_6\) for the actual sixth printed residual
on the five shared coordinates, and let
\(L_i=W_iQ'(X_i)F_i\) with the actual unscaled old sixth
value \(F_i\). The original weighted cardinal relation is
\[
          w_i\gamma_i Q'(X_i)=b-\lambda^7 L_i.
\]
The two inherited \(L\)'s are zero; the first two
appended old \(L\)'s are nonzero and distinct by the
[actual second-old pivot](../dirk14-degree-seven-five-shared-fifth-free-cap/README.md).
The third appended \(L\) need not be constrained.
Thus no four shared sites can have equal \(L\).

## Raw visibility of the shared columns

Let \(K\) be the five proper shared axes. The actual flag
dimensions and residual equations give
\[
 W_8^0=K\cap\gamma^\perp,\qquad
 W_9^0=K\cap\gamma^\perp\cap(X\gamma)^\perp .
\]
For the second equality, the two conditions are independent:
if \(\gamma\) were supported at just one shared site, the
weighted cardinal identity would make the other four \(L\)'s
equal, an impossibility even with erasures. The clock
commutator gives the containment, and the dimension is
three on both sides. In particular if \(\gamma_i=0\),
the physical axis \(e_i\) belongs to \(W_9^0\), so
\(M e_i\in W_8^0\subset K\). Its **literal column** gives
no tap to any proper off row. If \(w_i=0\) instead, that
column's contribution to scalar inputs \(w p(X)\) is
zero irrespective of its actual marked tap.

The first proper off row is pure scalar through \(P_5\),
since \(D_j\) has no off component for \(0\le j\le5\).
Suppose it has nonzero weighted taps from at most three
shared sites. Add arbitrary other distinct proper sites
different from \(r\) to make a triple \(s_1,s_2,s_3\).
The polynomial
\[
      X(X-r)\prod_{i=1}^3(X-s_i)
\]
is zero at every scalar donor it can actually read,
including origin and self. Its integral from \(0\) to
\(r\) must be zero. But for all 120 such choices with
\(r\) one of the six Lobatto interior clocks, that
integral is nonzero. The replay checks this exact
universal split-prime unit, with no assumption on
the signs of the physical taps or weights. There
must be at least four previous shared sites with
both \(w_i\ne0\) and \(\gamma_i\ne0\), and with
nonzero literal scalar taps into the first off row.

## Which exceptional patterns are still possible

Call a shared site unusable if \(w_i\gamma_i=0\).
There is at most one. Both inherited pure sites are
usable: \(b=0\) would make them both unusable, and
\(b\ne0\) makes both factors live there. A unique
unusable share must therefore be an appended old label.

At any shared site with \(\gamma_i=0\), the four
original clock pads of \(H=D_2\) make \(H\) vanish
on the other four coordinates by Vandermonde, so
\(H\) is localized at this one site. It cannot also
have physical weight zero. Indeed \(D_1=0\), and
the first individually live proper row has raw
\(D_2=wX^3/6\ne0\), even with earlier erased weights.
If the unique nonusable site has zero residual but
live weight, it must be the first physical proper row.

The other exception is a genuine erased new share
with \(\gamma_i\ne0\). Then \(\gamma\) has full
shared support and the true \(H\) is diffuse, by
the four clock-pad Vandermonde formula. The erased
row cannot be first or second proper: with only origin
and at most one previous live proper scalar donor,
its \(D_0=D_1=0\) force both weighted taps zero, hence
\(H=0\) at that row. Its marked outgoing tap is not
discarded. It must also precede the first off row:
otherwise that off row would follow exactly four
live shared donors, and the exact third marked-read
test in the earlier timing leaf applies to those same
four live donors and full \(H\). That proof never
uses the weight at the as-yet unavailable fifth share.

When the erased row is the third proper, let
\(s,t,z\) be the first, second and erased proper
clocks, and \(\tau=t/s,\zeta=z/s\).
On the raw erased row the literal weighted scalar
donors are \(0,s,t\). The cubic hull shows
\(D_3(z)=(s+t)H_z\), with no contribution from a
possibly nonzero erased self. On the true second
row \(D_3/h_r\), after \(s=1\) normalization, is
\[
             1+\tau-\frac{\tau^3(2-\tau)}{12\,h_r(t)/s^3}.
\]
Its actual affine continuation to the helper gives the
undivided relation
\[
 \tau^3(2-\tau)(\zeta-1)
       =12(\tau-\tfrac12)(\zeta-\tau)\,h_r(t)/s^3.
\]
The \(\tau=\tfrac12\) alternative is impossible by
\(\zeta\ne1\); \(\tau=2\) would force the second height
zero. These statements use literal raw defects and
do not divide by the erased coordinate's weight.

## Exact replay

Pins the preceding proofs, checks every degree-five
scalar donor hull at the same complete split place, and
checks the early raw divided and undivided scalar identity.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
