# The last measured/marked collision fails in the fifteen-mark Lobatto chart

In the [twenty-stage order-thirteen construction](../dirk14-fifteen-marks-four-measured-real-order-thirteen/README.md), changing the scalar geometry as well as the late rows might have made order fourteen possible. This result excludes the following whole family, not all fifteen-mark tableaus or all twenty-stage methods.

Assume a single-defect, six-stage scaled Lobatto inlet, one hidden zero-weight stage, fifteen individually marked sites at distinct abscissae, and four nonzero-weight unmarked sites at the distinct abscissae \(0,s,m,1\). The last is the terminal stage. On the marked sites take \(f=P/Q\), with coprime real polynomials of degrees five and at most one; at the four measured sites \(P\ne0\). We assume the scalar chart
\[
     x(x-s)(x-m)(x-1)P(x)\perp \mathbb R[x]_{\le4}
\]
for integration on \([0,1]\), and the three actual inlet marks below. For the main exclusion assume the hypotheses of the [terminal obstruction](../dirk14-codimension-four-terminal-five-mark-obstruction/README.md): \(V_8=\bigcap_{j=0}^3\ker(\ell Y^j)\) and \(\ell V_{11}=0\), where \(Y=I-C\), \(\ell=\mathbf b^\top\!\operatorname{diag}(\mathbf f)\), and \(V_i\) is the span of physical Butcher weight vectors through tree size \(i\). The second hypothesis is earned on the parent cardinal chart as explained there; the first is an actual rank hypothesis. There is no order-fourteen real twenty-stage DIRK tableau under these assumptions.

## The four terminal clocks impose an algebraic constraint on the two free measured clocks

The cited obstruction forces the measured stage at \(m\) to be physical stage 15, immediately followed at 16 by a marked site at the same clock. In the normalized reverse variable \(z=(1-c)/(1-m)\), the terminal measured site is 0, and the four marked sites immediately before it have distinct clocks \(z_1,z_2,z_3,1\). Write \(H=\prod_i(z-z_i)\), including the fourth node 1; write \(P_b(z)=P(1-(1-m)z)\) and similarly for \(Q_b\). The terminal obstruction gives some nonzero \(\lambda\) such that
\[
 \sum_i\frac{z_i^j Q_b(z_i)}{P_b(z_i)H'(z_i)}=\frac{\lambda}{j+1},\qquad j=1,\ldots,5. \tag{1}
\]
These are necessary even if one rough abscissa is the terminal abscissa.

Put \(V(z)=\int_0^1 x[P_b(x)-P_b(z)]/(x-z)\,dx\). Apply (1) to the integrand, which has zero constant and degree at most five in \(x\). Cardinal interpolation of the term with \(P_b(x)\) gives
\[
          \lambda H(z)V(z)=-zQ_b(z)+P_b(z)D(z),\qquad \deg D\le3.             \tag{2}
\]
In particular \(V,P_b\) are coprime, since \(P_b(0)\ne0\) and \(P_b,Q_b\) are coprime. The residue class modulo \(P_b\) therefore determines \(\lambda H\), of degree four, uniquely. Since \(H(1)=0\), the nine coefficient columns of
\[
          (z-1)V\,\mathbb R[z]_{\le3},\quad zQ_b,\quad P_b\,\mathbb R[z]_{\le3}       \tag{3}
\]
are linearly dependent. Call their determinant \(G\). All these operations use the polynomial numerators, not divisions at the roots of \(P_b\).

## Recover the scalar curve without assuming a nonsingular quadrature matrix

Let \(J_i\) be the monic degree-\(i\) Jacobi orthogonal polynomial for \(x(1-x)\,dx\) on \([0,1]\). It is proportional to the derivative of the shifted Legendre polynomial of degree \(i+1\). Orthogonality gives
\[
           (x-s)(x-m)P(x)\in\operatorname{span}(J_5,J_6,J_7).
\]
If \(J_6(s)\ne0\), evaluation at the distinct \(s,m\) has rank two. Indeed the three-term recurrence expresses \(J_7=(x-a)J_6-bJ_5\) with \(b\ne0\); proportions of the two evaluation rows would determine the same clock, or force two adjacent orthogonal polynomials to vanish. Up to scale \(P\) is therefore the three-by-three alternant at \(x,s,m\), divided by \((x-s)(x-m)(s-m)\). Denote its leading coefficient in \(x\) by \(p_5(s,m)\); the chart requires this coefficient to be nonzero.

The first two marked clocks are the roots of \(x^2-sx+s^2/5\), and there the marks equal \(s^3(5x-2s)/900\). At the third marked clock \(x=s\), the mark is \(-s^4/180\). Thus with \(r=x/s\) and \(D_1(r)\) the remainder of \((5r-3)P(sr)\) modulo \(r^2-r+1/5\), the first two conditions give \(Q(sr)=900D_1(r)/s^4\); the third gives \(5D_1(1)+P(s)=0\). Call this last polynomial \(F(s,m)\), after clearing denominators. This derivation uses \((5r-2)(5r-3)=1\) on the two roots; it avoids adjoining \(\sqrt5\) in the integer elimination.

The replay forms \(F\) and (3) over the integers and removes the factor \((m-1)^{25}\) from the latter (denote the quotient still by \(G\)). Their bidegrees are \((10,5),(51,61)\). Up to nonzero constants,
\[
 \operatorname{Res}_m(F,G)=s^5J_6(s)^{45}V_{40}(s)^5U_{360}(s),\qquad
 \operatorname{Res}_m(F,p_5)=J_6(s)^5V_{40}(s).                               \tag{4}
\]
The subscripts are degrees; every displayed factor is irreducible over the rationals. The replay computes and factors these polynomials, rather than trusting saved decimal roots.

The factor \(s\) is excluded. At one embedding of \(V_{40}\), \(s=0.33309535\ldots\), all five roots of \(F(s,m)\) lie in disjoint sign-changing **real** intervals. Four exclude both \(G=0\) and \(p_5=0\). In that embedding the second resultant in (4) forces \(p_5=0\) at the remaining root (both leading degrees survive). Thus none can have \(F=G=0\) with \(p_5\ne0\). This rules out every embedding: any putative solution extends along a field embedding into the algebraic closure at the checked root.

When \(J_6(s)=0\), \(J_5(s)\ne0\) and \(J_7(s)=-bJ_5(s)\). A monic polynomial in the displayed span vanishing at \(s\) must then be \((x-r)J_6(x)\). If \(J_6(m)\ne0\), necessarily \(r=m\); the recovered \(P\propto J_6/(x-s)\) fails the third mark at each of the six possible \(s\). If also \(J_6(m)=0\), write \(K=J_6/[(x-s)(x-m)]\). The third-mark condition on \((x-r)K\) is linear in \(r\), with nonzero coefficient at all thirty ordered pairs. For every resulting curve (3) is nonsingular. Outward bounds for these finite cases are checked with no regular-family inversion.

## A sixth marked predecessor cannot be made causal on the remaining irreducible component

Suppose \(U_{360}(s)=0\). Neither leading coefficient in \(m\) in (4) can vanish on this component: its degree in \(s\) is at most 51. The first resultant vanishes to order one at \(U_{360}\). Over the discrete valuation ring obtained by localizing \(\mathbb Q[s]\) at that irreducible, the Sylvester matrix consequently has corank exactly one after reduction (Smith form). Thus \(F,G\) have a linear greatest common divisor in \(m\) over \(\mathbb Q[s]/U_{360}\): \(m\) belongs to the same number field as \(s\), and is uniquely determined. The monic \(H\) is also determined, by (2). We use one real embedding to certify a nonzero *algebraic number*, not to sample possible real parameters.

Let \(D_3=H/(x-1)\). At the representative below its three zeros are distinct and nonzero and \(f\) is finite and nonzero there. These algebraic nonvanishings hold in all embeddings. In reverse chronology the stages before physical stage 14 are the measured terminal clock zero, the three \(D_3\)-clocks, and the marked and unmarked copies at 1. Choose three scalar/marked input pairs
\[
         K=x(x-1)k,\qquad S=(x-1)v
\]
as follows: \((k,v)=(D_3,0)\), or \(v=1,x\) with \(k\) the quadratic interpolant of \(-f(x)v(x)/x\) on the three \(D_3\)-clocks. Every input \(K+fS\) then vanishes on all six preceding reverse stages (use mark zero on measured sites).

By the [complete adjoints](../dirk14-codimension-four-terminal-five-mark-obstruction/README.md), on nonzero-weight stages the normalized reverse action has target \(JK+f B\), where \(JK(x)=\int_0^x K(t)\,dt\) and \(\deg B\le3\): scalar degrees through five give the primitive up to a mark times a cubic, and marked degrees through two give a mark times a cubic. This is the physical transposed matrix conjugated by output weights and divided by \(1-m\), hence triangular in reverse chronology on this suffix. Its target must vanish at every preceding site. At measured 1 this gives \(JK(1)=0\); at marked 1 it then forces \(B(1)=0\). At the three remaining marked sites it fixes the unique quadratic interpolant \(b_2=B/(x-1)\) of \(-[JK/(x-1)]/f\).

At stage 14 the clock is fresh among the marked sites. Remove the nonzero common factor \((x-1)D_3/Q_b\) in each input and target pair, leaving polynomials
\[
    N=(xQ_b k+P_b v)/D_3,\qquad W=(Q_b JK/(x-1)+P_b b_2)/D_3 .
\]
Causality requires a single diagonal coefficient mapping all three \(N_i\) to \(W_i\) at that clock. In particular \(N_0W_1-N_1W_0\) and \(N_0W_2-N_2W_0\) must have a common zero. Their resultant is in \(\mathbb Q(s)\): every interpolation at the three interior roots is unique modulo the monic \(D_3\), so does not depend on an ordering or field extension. For a purely algebraic formula, take the quotient in each displayed division; any nonzero remainder would itself violate the necessary vanishing conditions.

For the representative \(s=0.9677851882\ldots,m=0.3697483725\ldots\), the two polynomials have degrees 6 and 7. Their resultant, with the normalization used in the replay, lies in \((2.92,2.94)\,10^{-31}\). Therefore the element is nonzero in every embedding, ruling out every scale on this last component.

**Certifying the representative.** Solve the orthogonality system for a monic quintic at \((s,m)\); its Jacobian for the five lower coefficients is nonsingular throughout the certified box. Interpolate \(Q\) at the first two marks. For four normalized clocks \(a,b,c,1\), put \(H=(x-a)(x-b)(x-c)(x-1)\). To enforce (1), first require \(\int_0^1xH(x)\,dx=0\), which is linear in \(c\). At each of the four nodes \(t\) let \(e_t=\int_0^1 xH(x)/(x-t)\,dx\). The interpolatory quadrature for \(x\,dx\) then integrates through degree four; matching its weights to (1) is equivalent to one common nonzero value of \(P_b(t)e_t/[tQ_b(t)]\) at the four nodes. This yields three equations, with the third inlet mark as the fourth. The exact derivative enclosure of the preconditioned four-variable fixed-point map on a radius \(10^{-180}\) box has row-sum norm below \(10^{-135}\); its center displacement is below \(10^{-340}\). All required divisions survive. The contraction gives a genuine simultaneous real zero, not merely moment intervals containing zero, and (4) identifies its component by exclusion of \(s,J_6,V_{40}\).

Run `python -B replay.py` with python-flint. This is a mathematical proof with integer resultants and outward interval verification, not a Lean-native result.
