# The last two active clock labels are recovered by one quadratic

**Theorem.** In the entire surviving real width-nineteen ordinary
ERK12 aligned, late-surplus, full-spread, one-escape four/three
chart, **any eight of the ten distinct active scalar clock labels
determine the other two as an unordered pair**. More specifically,
there are five early off-double model clocks in 3--11. Given any
four of these, the fifth early clock and the actual physical
\(c_{12}\) are the two roots of a single explicit monic quadratic.
No assumption about equal clocks 6,7, backward defect stationarity,
or which of the distinct model clocks occurs first is needed.

Work in physical *forward* \(X=c\) coordinates. The doubled and
other proper fixed failures are \(\beta,\epsilon\). The polynomial
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\) has all five interior
Lobatto roots. Write \(\rho(X)=-\prod_r(X-r)\) over the other
three, and \(\omega_r>0\) for their fixed Lobatto weights.
Let \(H\) be the monic product over the ten distinct individually
active \(g\)-labels. The [Cauchy classification](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
gives
\[
                 B_{\rm ord}(X)-B_{\rm Lob}(X)
                            =\frac{\kappa}{\rho(X)H(X)},            \tag{1}
\]
with \(\kappa\ne0\); this is its formula (2) with complementary
cubics, constant coupling, and the harmless choice of normalization
absorbed in \(\kappa\). None of the three \(r\)'s is an active label.
At every such \(r\) the actual ordinary pool is zero, as proved
there, whether or not a silent physical site has this abscissa.
Taking the residue in (1) gives
\[
                       \omega_r\rho'(r)H(r)=-\kappa.               \tag{2}
\]
If \(J_8\) is the known eight-label hull, let \(L\) be the quadratic
or lower interpolating \(1/[\omega_r\rho'(r)J_8(r)]\) at the three
distinct \(r\)'s. The remaining monic quadratic \(H/J_8\) must
equal \(-\kappa L\) at all three points, hence identically. Thus
\(L\) has degree exactly two; normalize it to monic to recover
the other pair. In particular its real discriminant must be
strictly positive and neither recovered root can repeat any known
label. This is not reconstruction of the individual tableau rows.

## A version requiring only four early labels and no reverse-root choices

Let \(M_5(X)\) be the monic hull of all five early off-double
model clocks, and \(k=c_{12}\). Then, for a single nonzero constant
\(\Lambda\),
\[
       (X-k)M_5(X)\equiv
                    \Lambda X^2(X-\epsilon)^2\rho'(X)\pmod{\rho}. \tag{3}
\]
Consequently if \(J_4\) is the hull of four early model clocks,
the monic normalization of the degree-at-most-two interpolant
\[
       L_4(r)=\frac{r^2(r-\epsilon)^2\rho'(r)}{J_4(r)}
                           \qquad(\rho(r)=0)                       \tag{4}
\]
has roots \(k\) and the fifth early model clock. When one is
specified, the other is determined without a quadratic root choice.

To prove (3), use the actual [reverse inlet polynomial](../erk12-nineteen-late-surplus-four-three-real-inlet-census/README.md)
and the [rigid physical suffix](../erk12-nineteen-late-surplus-four-three-exceptional-rigid-suffix/README.md).
In \(v=(1-X)/t,\ t=(1-\beta)/2\), put \(p(v)=\rho(1-tv)\).
The half and next two off-double reverse model labels have
\(v\)-coordinates exactly the three distinct roots of
\(p(v)+p(1)v^2(v-2)\), and the doubled label is \(v=2\).
The other scored label is physical 12. Thus at any \(\rho(r)=0\)
the product of these five suffix-label factors is a common
nonzero constant times
\((1-r)^2(r-\beta)^2(r-k)\). No numerical ordering or field
adjoining of the two middle inlet roots is required.

For completeness, the exact fixed Lobatto weight formula is
\(\omega_r=1/[42r^2(1-r)^2D'(r)^2]\) at an interior root.
This follows by integrating its degree-six cardinal polynomial;
the accompanying rational calculation verifies the identity
modulo \(D\). Since \(D=-132(X-\beta)(X-\epsilon)\rho(X)\),
substitution in (2) cancels the full common \((1-r)^2(r-\beta)^2\)
and leaves precisely (3). All factors canceled are nonzero at
these complementary fixed roots.

This also gives a small polynomial condition before either
unknown clock is found. The actual reverse fifth score satisfies
\[
       E(v)=\frac{4p(v)-p(2)v(3v^2-15v+20)}{v-2}=0,\qquad
                                v=(1-k)/t .                        \tag{5}
\]
The division is exact from the original doubled read and \(k\ne
\beta\). The quadratic of (4) and \(E((1-X)/t)\) must therefore
have a common root, so their homogeneous quadratic resultant
vanishes. The test is still necessary if (5) drops degree; the
quadratic of (4) has nonzero leading coefficient. To clear
interpolation denominators use the proportional quadratic
\[
 \sum_{\rho(r)=0}
        r^2(r-\epsilon)^2\frac{\rho(X)}{X-r}
                           \prod_{\rho(r')=0,\ r'\ne r}J_4(r').
\]
For example, when two of the four early abscissae are unknown
this expression has degree at most two in each; (5) adds no
unknown forward amplitude, and its resultant adds at most four
in each abscissa. It is an independent necessary compatibility
test on actual clocks, not a sufficient order condition.

The proof is a reconstruction across the whole stated chart.
It does not by itself exclude a remaining chronology or tighten
the unrestricted real lower bound.
