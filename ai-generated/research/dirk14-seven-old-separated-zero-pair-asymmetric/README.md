# A genuine fourth scalar degree of freedom and independent actual cubic contact

This adds asymmetric physical node freedom to the
[exact three-radius scalar kernel](../dirk14-seven-old-separated-zero-pair-multiradius/README.md).
It proves a guarded local scalar deformation and a
nonzero first-three-paid derivative of the fourth actual
cubic contact. It does **not** claim a common zero of
all four equations, a fully compensated raw matrix, or
a new ordinary order.

## Exact scalar motion

Take \(B(U)=U^2-1\) and the monic ordinary proper
nine-node hull
\[
  Z_{\sigma}(U)=U(U^2-a)(U^2-b)(U^2-c_0)(U^2-\delta)
                         +\sigma E(U^2)
\]
with \(E(Y)=Y^2-2Y/3+1/21\).
The original full visible scalar hull is \(B Z_\sigma\).
The earlier exact formula for \(\delta\) still pays
the odd \(U\) moment of the undeformed hull.
The even perturbation contributes zero to that moment
by parity, while
\(\int B E= \int U^2 B E=0\) exactly for uniform
normalized measure on \([-1,1]\).
Thus all three original hull moments still hold.
The full eleven scalar cardinal sites, together with
the genuine cancelling co-site pair, retain degree
thirteen. The other even choices \(Y^3-5Y/11+10/231\)
and \(Y^4-140Y/429+5/143\) also satisfy both moment
equalities and give separate possible directions.

This direction is genuinely independent of varying
the reflected radii. Those adjustments change only
the odd hull coefficients. The even direction changes
the actual \(U^{15}\) quadrature defect by
\(-128\sigma/72765\), an exact nonzero slope.
Indeed its polynomial division by the monic degree-11
hull has quotient \(U^4+\) terms of degree at most two:
the \(U^{10}\) hull coefficient is zero. The other terms
are already paid by the three hull moments. Thus the
defect is \(\int U^4 B Z_{\sigma}\) and the stated sign
follows from the exact moment computation. Independent
even/odd variation is not the opposite-weight amplitude
gauge.

Around the certified symmetric cube, for
\(|\sigma|\le 10^{-18}\), exact rational isolators give
nine distinct simple real proper roots, one near each
original root and no extras. The local check uses
opposite signs at each interval's endpoints and a
nonzero derivative on the interval. All other true
scalar and primitive restore denominators stay nonzero.
In particular the original visible scalar weights are
live, the two zero helper clocks and old labels remain
separated from the moved sites as checked, and the
co-site label below stays strictly proper and distinct.
The small interval is a rigorously verified local
neighborhood, not intended to guarantee a distant
continuation step.

## Genuine nonsymmetric chronology

Keep the actual causal positions, with the first
two ordinary labels \(u_1,u_2\) and next label \(u_3\)
continued from the two first reflected arms and center.
Let \(P_6\) be the hull of the last six ordinary labels.
For \(L(U)=B(U)(U-u_1)(U-u_2)(U-u_3)\) let
\(J f(U)=\frac12\int_U^1 f(V)\,dV\).
The true six-tail compatibility is still affine in
the co-site label:
\[
                 u_*=\frac{\int P_6 J(UL)}{\int P_6 J(L)} .
\]
As in the second-radius proof, this comes from the
seven paid true reversed moments on a zero-prefixed
input and actual local \(D_1\), not a fitted label.
Here its denominator and the corresponding co-site
primitive pivot are live. The seven-output clock
hull \(P=(U-u_3)P_6\) gives the same two true
chronology functionals on arbitrary polynomials using
the unsymmetrized integrated cardinal numerators.
No assumption of evenness of the cardinal weights
is made away from \(\sigma=0\).

The quadratic marker is the common kernel of those
two actual unpadded functionals. Its physical
normalization uses the last ordinary contact. The
first three scalar equations for continuation are
both genuine clock-padded actions and the next last
ordinary contact as in the symmetric case, but
with the actual nonsymmetric clocks used in every
term. The fourth equation is the actual original
third-last cubic \(D_3\) contact of the separate
[multi-radius cubic obstruction](../dirk14-seven-old-separated-zero-pair-multiradius-d3-cap/README.md),
using the actual two last clocks and their cubic
ratios, not presumed opposites.

## Independent fourth effect

At \(\sigma=0\), implicit differentiation of each
simple nodal root gives
\(du_i=-d_{\rm parameters} Z_\sigma(u_i)/Z_\sigma'(u_i)\).
The source encloses these derivatives and the full
four-condition Jacobian with outward arithmetic,
and checks invertibility of the first three columns
for the first three conditions. The symmetric
predecessor pays those conditions exactly; this
also follows from the equivalence of the two contact
normalizations.

For \(+\sqrt b\) as the actual third-last ordinary
label and the negative final ordinary orientation,
the strict original cubic residual is positive
(approximately \(0.007529179\)). Along the local
branch preserving the first three conditions, its
derivative in \(\sigma\) lies strictly between 1.63
and 1.64. This is the Schur complement of the true
first-three Jacobian block and certifies an independent
fourth effect. The other orientations are also
differentiated. The displayed prospective linear
steps are **diagnostics**, not extrapolated signs,
uniform guard certificates or existence assertions.

## Replay

The executable predecessor is the certified three-radius
root (patch SHA-256
d876aae0525282fdc68d0ab1906537524e2f3fb73f7b319bc2658f04576a862c),
with its cofactor predecessors. Requires Python 3
and python-flint.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
