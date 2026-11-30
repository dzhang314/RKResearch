# An exact ninth actual row in the shared-old-copy chart

This extends the [96-read prefix](../dirk14-eight-old-literal-copy-overlap-eight/README.md)
to **nine original causal reverse rows and 108 literal
scalar/marked reads**. The ninth is real, noncolliding,
and uses a live affine numerator. It does not extend the
separately fixed [eight-row scalar fixture](../dirk14-eight-old-literal-copy-overlap-scalar-eight/README.md).
Three later causal rows and a new scalar attachment remain.
No ordinary order-fourteen or stage-bound claim is made.

## A single genuine causal gate, not a projected fit

Retain the actual first eight reverse rows.
Let \(H_6(Y)\) be the monic hull of their six live
off-copy proper contacts. For each of the three top
ratios \(T_j(Y)\) from the eight-row packet, let
\(a_j=[Y^5]T_j\).
If the affine numerator is changed from \(U=1\) to
\(U=1+\mu Y\), the unique new degree-at-most-five
numerator with the old ratios on those six sites is
\[
                   (1+\mu Y)T_j(Y)-\mu a_j H_6(Y).
\]
It is exactly of degree at most five because the
two possible degree-six terms cancel. At a candidate
ninth clock \(t\) the new ratio is therefore
\(T_j(t)-a_jH_6(t)\mu/(1+\mu t)\).
This reparametrization leaves every prior original
physical row and every prior actual read intact.

Interpolate the low scalar degrees zero through five
on the first six physical nodes, using the standard
row targets \(\mathcal T(f)=
\lambda[Y^3]f+P(t)[Y^4]f+C(t)[Y^5]f\).
There are three remaining physical taps: \(k_6,k_7\)
at the seventh and eighth sites, and the new diagonal
\(d\). The local \(g\) read fixes \(h\) affine in
these taps by \(a_{\rm shared}=6h\), with a cubic
denominator \(D(t)\). The earlier six taps follow
their true cardinal formulas. Put
\[
                       \eta=H_6(t)\,h\,\frac{\mu}{1+\mu t}.
\]
Let \(E_j\) be the actual marked residual for \(Y^j h\),
\(j=0,1,2,3\), using its own true row target.
For each \(j>0\) the difference \(E_j-t^jE_0\) cancels
the only quadratic self term \(dt^jh\).
The resulting three comparisons and the actual degree-six
scalar read are **four affine equations** in
\((k_6,k_7,d,\eta)\). There is no division by a candidate
mark in forming them.

The replay computes the Cramer system exactly in the
original two-quadratic tower. The determinant after
clearing four row denominators is \(D(t)^3 C_*(t)\),
where \(\deg C_*=12\); all five exact quotients are checked.
The four polynomial Cramer identities are replayed
coefficientwise. With \(C_*\ne0\), the four coordinate
ratios are uniquely fixed. Substituting them in the
remaining **actual** \(E_0\) gives a degree-31 numerator.
The contact factors have exact multiplicities
\(5,0,3,3,3,3,3,3\) at the original eight chronologically
ordered sites. This leaves degree eight; division by
its exact degree-two derivative gcd gives the degree-six
squarefree core. A zero of this core is a zero of the
original numerator.

## Certified nonpolar original row

The exact sign bracket
\[
                          1.84499450916<t<1.84499450918
\]
selects a unique simple root of the core; the derivative
is strictly nonzero there. It is more than \(0.018\)
from every preceding normalized clock.
The actual \(D,C_*,h,H_6(t)\) are nonzero on the
selected tight real box, with
\(C_*<-9.24\cdot10^{-11}\).
Reconstruct
\[
                       \mu=\frac{\eta}{H_6(t)h-t\eta}.
\]
Its denominator and all nine \(1+\mu Y_i\) are
guarded. The actual values are near
\(h=0.180364613872\), \(\mu=0.00849120269574\).
Cramer's exact affine equations and \(E_0=0\) imply
each of the four literal marked equations, not just their
differences. The low interpolation is exact and the high
scalar equation was paid in the same Cramer solve.
The replay independently encloses all twelve original
reads at all nine physical rows using the literal taps.

The requisite new scalar problem at seven true
off-copy amplitudes is a degree-four density with two
further exact moment equations. The previously fixed
quintic attachment is not reused. The tenth causal
row also has a remaining true marked equation; no
tail conclusion is inferred from the current counts.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the frozen seven/eight causal packets and their
quadratic arithmetic predecessor. Coefficient identities
are exact; outward intervals certify the selected real
root, strict pivots and independent literal checks.
