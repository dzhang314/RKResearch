# A scalar-attached six-row diffuse pair after an erased proper stage

This is a positive exact **partial** construction for the real
eight-old, twelve-new restored three-copy fold. The scalar rule
and six literal rows of the reverse transpose are supplied.
A genuinely erased earlier row remains causal and is read.
The two later co-site rows have individually live weights
and different actual normalized quadratic responses.
Neither the remaining six rows, full restore, nor ordinary
order fourteen is asserted. No real width bound changes.

## Literal scalar rule and physical ordering

Use the
[real eight-row decoder](../dirk13-two-free-copy-eight-bank/README.md)
with actual forward copy clocks \(0,1/3,2/3\), so
\(B(X)=(X-1)(X-2/3)(X-1/3)\) in the reflected coordinate.
This is the same independently rooted-replayed old bank as the
[distinct five-row inlet](../dirk14-three-copy-diffuse-erased-third-five/README.md).
In particular the exact degree-five decoder, literal primitive
identities and original size-seven \(BP_3\) rank are retained.
No old noncopy row has a weight.

Take \(s=1/10\), and in the normalized coordinate \(Y=X/s\)
use the new reverse order
\[
 0,\ 1,\ r,\ u,\ v,\ v,\quad
 1/(17s),\ldots, 5/(17s),\quad t/s,
 \qquad  r=(3-\sqrt5)/2,\quad u=1/2,\quad v=r+1 .
\]
There is one proper numerical repeated pair, at \(v\), and
one erased numerical site, \(u\). Build the monic hull \(F_{12}\)
of the twelve planned active numerical \(X\)-sites **without**
\(t\): the distinct \(0,s,sr,sv\), the five numbered tail
sites, and the three old copies. Set
\[
                     t=\frac{\int_0^1 X F_{12}(X)\,dX}
                              {\int_0^1 F_{12}(X)\,dX}.
\]
The denominator and all actual numerical separations are live
by exact arithmetic over \(\mathbb Q(\sqrt5)\). The hull of the
thirteen active numerical sites integrates to zero. The
cardinal-integral rule on them is therefore exact through
degree thirteen, not just twelve. Keep both physical v rows,
with half of the true v pool on each. All active masses,
including both actual pair weights and their pool, are nonzero.
The degree-fourteen scalar moment fails exactly.

## Actual diffuse flag and six rows

Let \(L\) be the proper new numerical hull, including the
erased label and with \(v\) included once. The true supported
shape is the affine **pooled** law
\[
        B(x)\sum_{i:X_i=x}G_i=\lambda(x)/L'(x)
\]
with \(G=0\) at zero. The affine \(\lambda\) is fixed by
\(G_1/w_1=1/6\) and
\(G_r/w_r=r^3(r-2)(u-1)/[6(r-u)(2r-1)]\).
All proper pools are live. The first physical \(v\)-row
has the earlier height
\[
 g_v=\frac{r^3(r-2)(r+1)^2(u-1)(5r^2-14r+5)}
             {6(r^2-4r+1)^4(u-v)};
\]
its actual \(G\) is \(w_v g_v\) there. The second physical
\(G\) is the remaining contribution to the required pool.
The second \(G/w\) is different from \(g_v\), and both
\(G\) entries of the pair are nonzero. The rule is not
implemented by copying a fitted row.

The first five literal raw rows are built from their
original six scalar powers and three marked actions with
the erased \(u\)-axis retained. No division by its weight
occurs. For the return at \(v\), let \(g_d\) be the true
second \(G/w\). Its four live numerical totals
\(a_0,a_1,a_r,a_v\) solve the actual scalar powers through
degree three, with \(a_v\) the **total over both v columns**.
The already calibrated affine/quadratic/cubic low outputs
are the earlier original ratios. The remaining two actual
taps are determined by \(G,YG\): first determine the
tap into the erased \(u\) times its raw \(G\); then split
the two physical v taps by their true nonzero \(g_d-g_v\).
The mark matrix has determinant a nonzero multiple
of \((v-u)(g_d-g_v)\). The original \(Y^4,Y^5,Y^2G\)
checks are made separately against the solved row.
All 54 actual raw comparisons pass, with a nonzero
erased-donor tap in each of the last two rows.

The two higher outputs \(s^{-1}M(wY^6)-wY^7/7\) and
\(s^{-1}M(Y^3G)\) have extensions to the target \(BP_3\)
annihilator, by interpolating the four *pooled* proper
numerators on the exact nodes and keeping the measured
individual v outputs fixed. This is not a proof of the
missing literal actions. The proposed preanchor rank is
eleven and the last physical restore pivot is nonzero.

All exact checks occur in the same real quadratic field
and therefore remain valid under its conjugate real embedding;
no sampling or positivity of individual scalar weights is used.

## Exact replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
