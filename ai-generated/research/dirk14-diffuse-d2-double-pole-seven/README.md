# Seven actual diffuse-D2 rows at a nonmonomial double-pole scalar profile

This is a **literal seven-row reverse prefix**, distinct
from the [previous scalar-plus-six diffuse
family](../dirk14-diffuse-d2-all-live-six/README.md).
There are no repeats, no zero-weight helper, and no
local \(D_2\). Its prospective cofactor height ratio is
genuinely nonmonomial with a double off-site pole in
the reciprocal scalar-cardinal data. The test weights
here are local, not yet a full scalar rule or an
order-fourteen tableau.

## Exact real critical-point shape

Take the true dimensionless reverse clock order
\[
             0,\ 1,\ r=1/2,\ u,\ v=-2,\ z=3/2,\ y_7 .
\]
Use \(\zeta=-1\) and \(c(Y)=Y(Y-\zeta)^2\).
The selected \(u\in(.816,.817)\) is the real root of
\[
          4200u^3+12415u^2-7741u-4238 .
\]
The replay checks opposite strict endpoint signs and
derivative, and irreducibility modulo 17 (cubic and
no roots). On the first six physical labels \(y_i\)
set
\[
         y_7=\zeta+
               \left(\sum_{i=1}^6(\zeta-y_i)^{-1}\right)^{-1}.
\]
These are actual rational functions of the one exact
real \(u\), not approximate sites. All denominators
are live, the seven labels are distinct, and \(\zeta\)
is not a donor label. With \(\Phi_6\) the hull of
the six nonorigin labels, the exact identity
\((Y\Phi_6)'(\zeta)=0\) holds with simple critical
point. The ordering is chronological, not numerical.

The actual diffuse \(D_2\) numerator is
\(G_n=\beta(Y-2\zeta/5)\), with \(\beta\) fixed by
\(c(1)G_n(1)=1/6\). Normalize \(g=cG_n\).
The true \(H_n\) and \(P_3\) use the actual
two-dimensional span of \(G_n,YG_n\):
\(H_n(1)=0\) and its slope is fixed from the true
third row, while \(P_3=\ell(Y) G_n\) with affine
\(\ell\) fixed by the first two actual third reads.
At the fourth row the full \(P_3\) scalar solve and
the true \(g\) output agree; this is the original
cubic constraint at \(u\), not a freely prescribed
new stage profile. The number-field replay checks
this equality directly.

## The real leading coefficient structure

The primitive \(Jg\) is divisible by \(c\).
At the double root this follows from
\(\int_0^\zeta c(Y)(Y-2\zeta/5)\,dY=0\) and
\(g(\zeta)=0\), while the origin is automatic.
As \(\deg g=4\), the required genuine \(G\)-to-\(H\)
action then determines the entire quadratic scalar
\(P_4\) numerator by
\[
 [Y^4]g\,P_4
       = H_n+G_n/2 - Jg/c - [Y^2]g\,G_n-[Y^3]g\,P_3 .
\]
The coefficient pivot is live. This binds the
actual early fourth scalar output, not a surrogate
weighted action.

For any scalar \(q\), the primitive \(J(cq)\) divided
by \(c\) has polynomial part of degree at most
\(\deg q+1\) and residual
\[
 J(cq)(\zeta)\,k(Y),\qquad
       k(Y)=\frac{1}{\zeta(Y-\zeta)^2}
                     -\frac{1}{\zeta^2(Y-\zeta)} .
\]
This is just the exact Hermite remainder against
the root zero and the double root \(\zeta\):
\(J(cq)(0)=0\), value \(J(cq)(\zeta)\) at the
double root, and zero first derivative there.
At the six true nonorigin labels the leading
quintic of the interpolation of \(k\) is
\[
         \frac{\zeta\Phi_6'(\zeta)+\Phi_6(\zeta)}
                    {\zeta^2\Phi_6(\zeta)^2}=0 .
\]
For example this follows by differentiating the
exact interpolation formula for \(1/(Y-\zeta)\)
with respect to \(\zeta\). Its quartic coefficient
is the live \(-1/(\zeta\Phi_6(\zeta))\), also
checked directly by interpolation.

For the true \(YG\) incoming output, choose the
quartic coefficient of \(P_5\) to cancel this
one primitive quartic, after the original \(P_5\)
values at the first four proper receivers are
already fixed. That polynomial determines the
actual sixth scalar row. The incoming grade-ten
actions of \(G,H,P_3\) are now paid because these
are genuine linear combinations of \(G,YG\).
For all four degree-at-most-three cofactor numerator
inputs, the same critical-point identity removes
any quintic primitive in the output. Choosing the
degree-four \(P_6\) numerator interpolated at the
first five proper receivers determines the actual
seventh scalar row and gives incoming degree at
most four for all four such axes. No degree-five
top coefficient is inferred beyond the stated
original row conditions.

## Literal replay scope

The exact real cubic field replay reconstructs
all seven actual scalar Vandermonde rows. It uses
\(X=\eta Y\) with sample \(\eta=1/4\) and signed
test weights \(1,-2,3,-4,5,-6,7\) just to bind the
literal raw lower triangle. It checks all 49
original scalar \(D_0,\ldots,D_6\) comparisons,
true \(G\)-to-\(H\), all four original incoming
\(G,YG,H,D_3\) read vectors and the full set of
four genuine polynomial numerator incoming axes
at the next degree. There is no unsupported late
row or weight-zero division.
In particular no ordinary method or eighth
row is claimed.

Full scalar attachment imposes the distinct actual
condition \(I_{X_i}(X_i-\eta\zeta)^2=\text{constant}\)
on the six proper labels, where \(I_{X_i}\) is the
physical cardinal integral of the intended fourteen
weighted sites. It is not asserted for these local
sample weights.

Requires Python 3 and python-flint; no source imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
