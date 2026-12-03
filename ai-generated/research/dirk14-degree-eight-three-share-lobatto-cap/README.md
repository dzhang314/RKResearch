# No three-proper-share Lobatto chronology in the degree-eight fold

This closes the Lobatto possibility left by the
[three proper shares, one live proper off reduction](../dirk14-degree-eight-three-share-one-live-off-cap/README.md).
The scope is precisely seven distinct new numerical labels,
three proper measured overlaps, first reverse origin off the
six old measured sites, and the actual degree-eight fold and
rooted transfer described there. It is not a general stage
bound. The positive three-share local prefix remains an
exact partial construction with a different, all-live
scalar rule. This theorem does not infer exclusion from
that fixed scalar rule alone.

The earlier raw argument proved \(W_{10}\) equals a
two-dimensional space supported on the three shared
physical rows, and every proper off row's taps into
those shared slots annihilate it. It did not assume a
nonzero individual weight or whole pool at any particular
site. The positive degree-thirteen support tests then
forced exactly eight live **pooled** masses: both endpoints,
all six proper Lobatto labels, and just one live proper off
label among those six. The other two off proper rows
are retained physically, possibly before the first
live proper off. The present proof uses that unique
live proper off receiver and the real Lobatto labels,
not a chronological deletion.

## First-live source cases

Let \(y\) be the only live proper off label.
Its actual \(D_0,\ldots,D_4\) are zero, so it pays scalar
\(P_4\). With no earlier live proper source, its actual
first two raised primitive comparisons conflict.
With just one earlier proper live source \(a\),
the original tests \(T(T-a)(T-y)\) and \(T^2(T-a)(T-y)\)
give respectively \(y^3(2a-y)/12=0\) and
\(y^4(5a-3y)/60=0\), which conflict for proper distinct
clocks. With two effective earlier shared sources
\(a,b\), use the degree-four
\(T(T-a)(T-b)(T-y)\); its integral at \(y\) is
\[
                  -y^3 F(a,b;y)/60,\qquad
        F(a,b;y)=3y^2-5(a+b)y+10ab .
\]
It must vanish. All six proper labels are distinct
roots of the real monic shifted \(J_6\), and the
replay isolates each by outward signs and a live
derivative. It checks **all 120 ordered distinct triples**
with \(|F|>.0387\). There is no such two-source case.
This test also applies if a possible third shared
source has zero physical weight, no raw tap, or is
later than \(y\). Zero earlier off weights do not
supply a hidden scalar tap.

The original \(D_1,D_2\) lie in \(W_{11}\) and
are supported on the three shared coordinates.
They are not both zero: at the first live proper
row the actual \(D_2-XD_1\) is \(wX^3/6\).
If their span has rank two, the true \(X\)-shift
puts its image in \(W_{10}\), which is that same
two-dimensional span. Since the three shared
clocks are distinct, this is a coordinate plane:
the spectral projectors for diagonal \(X\) preserve
the span, so it is a sum of two coordinate axes.
The live proper off row would then have only one
available shared source.
Thus the original \(D_1,D_2\) span a single line
\(H\subset W_{11}\).
If \(H\) has exactly two nonzero coordinates,
\(H,XH\) already span the two coordinate axes in
\(W_{10}\), again impossible.
If \(H\) has just one nonzero coordinate, that
axis is killed by every proper off tap and gives
at most two effective sources, already excluded.
The only remaining case is a line with all three
coordinates live. In that case
\(W_{10}=\langle H,XH\rangle\).
To pay \(P_4\) all three distinct shared rows
must precede \(y\), have live individual new
weights, and supply actual taps.

## The original three-source residual and its exact census

Let \(s,t,u\) be the three shared labels in **reverse
physical chronology**. Now all the indicated weights
are live, so normalize the actual local rows by those
weights. At \(y\) its exact cardinal tap on \(s\) is
\[
     -\frac{y^3F(t,u;y)}
             {60s(s-t)(s-u)(s-y)}
\]
and similarly for the other two proper shares.
Because the true row at \(y\) annihilates \(H,XH\),
its three tap-weighted normalized heights are the
unique numerical cofactor on \(s,t,u\).
Thus the normalized line \(H/w\) has, up to one
nonzero scale, the explicitly guarded values
\[
  \widehat h_s=s(s-y)/F(t,u;y),\quad
  \widehat h_t=t(t-y)/F(s,u;y),\quad
  \widehat h_u=u(u-y)/F(s,t;y).
\]
The common factor \(-60/y^3\) is irrelevant.
No weight division was used until their liveness
was established.

Write the normalized \(D_1=\nu\widehat h\) on the
shares. The value at the first proper share makes
its actual self \(s/2+\nu\widehat h_s/s\);
the next defect \(D_2\) is therefore
\[
             \bigl(s\nu+s^3/(6\widehat h_s)\bigr)\widehat h .
\]
These are undivided formulae in \(\nu\), including
the genuine \(D_1=0,D_2\ne0\) case.
At the second share, the actual first two raised
scalar comparisons fix its two proper taps.
At the third, the same two comparisons and the
affine \(D_3/\widehat h\) condition (earned from
\(D_3\in W_{10}\)) fix its three proper taps.
Finally \(M H\in W_{10}\) requires
the actual marked ratio to agree with its affine
interpolant from the first two shares.

The final difference is affine in \(\nu\) and
its coefficient is **identically zero**:
the unit response at each shared proper row is
just a tap \(\widehat h_i/s\) into the first share.
It produces exactly the variations of the
first and second raised moments \(1,s\) and
of the third \(s^2\), and all relevant
Vandermonde squares are live. Thus the derivative
of the marked ratio is the same
\(\widehat h_s/s\) on each of the three rows.
It cancels from the affine comparison.
The residual may therefore be checked at
\(\nu=0\) **without imposing** the actual
\(D_1=0\) branch or taking a divided limit.

The replay performs that actual three-row calculation
on **all 360 ordered distinct quadruples**
\((s,t,u,y)\) of the six real isolated roots.
All the physical denominators, first off taps,
and earlier row pivots are live; the magnitude
of every original residual exceeds
\(2.19\cdot10^{-5}\).
So no chronology remains in this three-proper-share
case, including the two zero-weight off rows forced
by the earlier scalar reduction. Four proper shares,
a shared origin, a repeated numerical new label or
a changed old folded action is not covered here.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
