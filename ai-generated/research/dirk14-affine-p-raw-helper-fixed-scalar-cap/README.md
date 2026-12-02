# The fixed sextic raw-helper prefix cannot take its signed scalar tail

This is a **fixed-prefix and fixed-old-scale obstruction**, not
a width bound. The [positive literal six-live-plus-helper
prefix](../dirk14-affine-p-raw-helper-inlet/README.md)
remains valid. No choice of the nonzero real shape scale,
signed masses, or two remaining scalar abscissae attaches
that prefix to the stated fixed null-restore geometry.
The earlier shape \(r\), and other old scales/geometries,
are outside this obstruction.

## Actual sites and the necessary cofactor identity

Retain the two literal weighted old labels \(X=1,2/3\)
and the forced first-forward new label \(X=1/3\) of the
[old bank at scale \(1/3\)](../dirk14-eight-old-null-restore/README.md).
On the twelve new physical rows, take only the original
trapezoid and the \(z\) label repeated, and take the
one genuinely off-site raw zero-weight helper at \(X=\eta w\).
The original \(r,u\) labels stay singletons with live
individual weights and the fixed literal heights.
All new numerical sites apart from the specified copies
are distinct, and disjoint from old weighted sites.
Thus, after removing the helper, the eleven listed
distinct labels (including the two old sites) are
\[
 0,\eta,\eta r,\eta u,\eta z,\eta v,1,2/3,1/3,x_1,x_2 .
\]
A canceled pool at \(z\), or elsewhere on this list when
not explicitly forbidden, does not invalidate using
the full list for its polynomial tests.

Let \(B_2=(X-1)(X-2/3)\), let \(\Psi\) be the monic
hull of the ten numerical new sites including the
helper, and put
\[
  L(X)=B_2(X)\frac{\Psi(X)}{X-\eta w}=B(X)q(X),
  \qquad q(X)=(X-x_1)(X-x_2).
\]
Here the monic degree-nine \(B\) uses the nine known
labels. No division by an individual stage weight
has been made. The exact primitive and clock transfers
give \(H\perp B_2P_7\), as audited for the actual raw
prefix. On the sole first physical zero the actual
\(H\) is zero. Leading-coefficient interpolation on
the ten new labels therefore gives
\[
           B_2(X)H_{\mathrm{pool}}(X)
                    =\frac{aX}{\Psi'(X)}
\]
for some \(a\), independent of the new label.
In particular \(H_{\mathrm{pool}}(X_i)=b_i h_i\)
at the genuine singletons \(i=r,u\).

For exact ordinary order fourteen the signed scalar rule
integrates every polynomial through degree thirteen.
Its weighted cardinal read at either singleton yields
\[
  b_iL'(X_i)=\int_0^1 \frac{L(s)}{s-X_i}\,ds,
  \qquad X_i=\eta i .
\]
This uses degree ten, a genuine polynomial quotient,
and the fact that the helper weight is zero. It remains
correct for arbitrary signs, or a zero pooled weight at
any other label. Since
\(B_2(X_i)\Psi'(X_i)=(X_i-\eta w)L'(X_i)\),
the necessary equality of the two original \(H\) pool
ratios is
\[
 \frac{(r-w)h_r}{r} \int_0^1 \frac{B(s)q(s)}{s-\eta r}\,ds
 =
 \frac{(u-w)h_u}{u} \int_0^1 \frac{B(s)q(s)}{s-\eta u}\,ds.
\]
The only quotients here remove actual factors of \(B\);
the amplitude \(a\) cancels, and \(\eta\ne0,r u\ne0\)
are already guarded.

## Exact rank calculation

Since \(L\) kills every weighted numerical site, order
fourteen also forces \(\int_0^1 s^k B(s)q(s)\,ds=0\)
for \(k=0,1,2\). These tests have degrees eleven,
twelve, and thirteen. Regard these three equations
and the singleton equality as four homogeneous rows
acting on the three coefficients of \(q\). A monic \(q\)
is necessarily nonzero, so both of the following
three-row minors must vanish:

* the three scalar moment rows;
* the first two scalar rows and the actual singleton
  \(H\) equality.

The replay builds the polynomial coefficients over
the exact sextic field of the earlier real \(u\), with
\(\eta\) an indeterminate. It computes degrees \(15\)
and \(12\) respectively and exact monic gcd \(1\).
This computation excludes a common zero even if some
other pivot or row is singular, and for either sign
of \(\eta\). It does not assert a result for an extra
old overlap, a different number of numerical sites,
a non-singleton \(r\) or \(u\), or a moved early
\(r,u,z,v\) geometry.

## Replay

Requires Python 3 and SymPy. The replay pins and
reconstructs the preceding verified literal fixture.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
