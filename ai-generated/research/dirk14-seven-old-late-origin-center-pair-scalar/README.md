# Repeating the live center removes the first distinct-site support obstruction

This is a scalar and support ingredient, **not** a new verified tableau.
It changes the topology of the
[late-origin 7+13 example](../dirk14-seven-old-late-origin-order-eleven/README.md)
by adding two live stage masses at the same center \(c=1/2\).
Each may carry half the nonzero pooled center mass. The last row
is still the live repeated origin; the two first-forward helpers
are still at \(c=1/5,2/5\), with zero output mass. The new center
copies are both different positions from the old unweighted center.
The [distinct-site causal rank obstruction](../dirk14-seven-old-late-origin-untied-order12-cap/README.md)
does not automatically extend to this geometry.

## Exact scalar fixture

In the centered reverse variable \(U=2(1-c)-1\), the distinct sites
are the endpoints, the center, the pair \(U=\pm\sqrt{3/7}\), and
the six roots of \(P(U^2)\), where
\[
      P(Y)=Y^3-\frac{15}{13}Y^2+\frac{45}{143}Y-\frac{2993}{143000}.
\]
The simple squared roots are \(1/10\), a root in \((1/4,7/25)\),
and one in \((39/50,4/5)\), confirmed by exact endpoint signs
after the rational root is removed. They are strictly separated
from the first-pair square, the helper squares \(1/25,9/25\), and the
old proper square \(3/5\). The first three late clocks
(two helpers and either member of the first pair) have a checked
nonzero three-mode restore determinant.

In the forward chronology, place the first pair immediately
after the helpers, then the first center, then the six sites
of \(P(U^2)\), then the second center, then the new origin.
There are eleven distinct scalar sites and thirteen live physical
weights, splitting both the center and origin. The distinct-site
hull \(H(U)=U(U^2-1)(U^2-3/7)P(U^2)\) has degree eleven.
Its three required moments against \(1,U,U^2\) vanish, so the
scalar rule has precision at least thirteen under the normalized
integral \(I(f)=\tfrac12\int_{-1}^1 f(U)\,dU\). A divided-difference
numerator coprime to \(H\), together with simple roots, verifies
that every cardinal-integral weight is nonzero.

## The necessary causal support tests are compatible

The prospective local first adjoint \(d\) is still at the late
origin. Put \(h=N^\top d\). If \(h\) has an origin component and
opposite components on the two centers, its proper part vanishes
on every scalar polynomial test. It may be nonzero: the first
reverse proper contact now has \(X=1-c=1/2\), where \(D_0=0\) and
local \(D_1\) would force a nonzero \(h_{\rm late\ center}=-w_{\rm late\ center}/8\).
Take the early center coefficient opposite to that value.
This is a proposed raw carrier, not yet an adjoint realized by
later rows.

Assume the seven retained adjoint moments through degree six.
The first three proper clocks and both helpers have zero values
on the two \(Z_7\) support inputs
\[
     z_0=(1-U^2)U(U^2-3/7),\qquad z_1=Uz_0.
\]
Here the scalar samples at the helpers are overwritten by zero
using the two helper coordinate directions of \(Z_7\). If the
three restores are imposed, the exact shallow coefficient rows
(polynomial coefficients and two helper offsets) are unchanged
from the literal order-eleven fixture. Their evaluation is still
injective on the polynomial part at nine distinct proper clocks,
so the same literal rank-seven statement applies.

If the proposed \(h\) is available, it also forces zero output
on these inputs at the last origin. Thus the seven later
proper positions uniquely determine either \(Nz_j\) by the
seven scalar moments. Their center cardinal is
\(L_0(U)=P(U^2)/P(0)\). The two forced numerators
\(I((J L_0)z_j)\), \(Jf(U)=\int_{-1}^U f\), both vanish exactly:
\(z_1\) is even with zero integral; \(L_0\) is even; and for the
other input integration by parts uses
\[
        Jz_0=-(U^2-1)^2(U^2-1/7)/6
\]
and the exact second moment
\(I(P(U^2)(U^2-1)^2(U^2-1/7))=0\).
Consequently these two necessary \(h\) and \(Xh\) tests no longer
force the center carrier to vanish. They do not ensure the
remaining raw \(D_1\) localization, other adjoint tests, or any
full row completion.

## The next defect must be allowed to spread

Do not additionally impose a closed plane spanned by \(d,h\).
At the last noncenter proper reverse clock \(y\), the origin
tap is zero under the proposed sparse \(h\). Thus the only late
terms in this input column are its self and the later center
\(X=1/2\). The equations for \(D_0=0,D_1|_y=0\) force
\(w_{\rm late\ center}(1/2-y)N_{{\rm late\ center},y}=-w_y y^2/2\),
which is live. Hence \((N^\top h)_y\ne0\), so the next carrier
cannot stay in the sparse plane. Also \(D_2\) cannot stay in that
plane: zero \(D_2|_y\) would require an integral on \([0,y]\)
exact for the quadratic vanishing at its two existing columns
\(y,1/2\). Its integral is \(y^2(1/4-y/6)\), strictly nonzero
for \(0<y<1\). These observations constrain the next solve, not
the checked pair of support numerators.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
