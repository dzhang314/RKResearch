# Thirteen distinct abscissae are impossible in the neutral single-adjoint chart

**Theorem.** Let a real strictly explicit nineteen-stage order-twelve tableau be in the neutral aligned late-surplus full-spread chart, with one length-one adjoint escape and the second adjoint supported at a single numerical abscissa. It has **at most twelve distinct numerical abscissae**. There is no assumption about a donor having three, four, or any other number of recipient pools. The new conclusion is a full exclusion of thirteen numerical abscissae in this chart; it does not exclude all nineteen-stage tableaux. The unrestricted minimum for order twelve remains 19–20.

The [fourteen-abscissa theorem](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md) and its predecessors already gave a bound of thirteen. The [full multidirty exclusion](../erk12-late-surplus-one-adjoint-thirteen-all-multidirty-exclusion/README.md) and the [parallel inlet theorem](../erk12-late-surplus-one-adjoint-thirteen-parallel-inlet/README.md) leave one possible thirteen-abscissa structure. We will produce two incompatible necessary polynomial identities for its first positive fixed abscissa. The first makes its normalized value algebraic of degree at most eighteen over the field of the fixed nodes. The second is the ordinary terminal marker; it rejects every root, including candidates not lying in that field.

## A scalar polynomial that agrees with a fifth-grade defect on the original exterior stages

Write \(X\) for a polynomial variable, \(Z=C/s\), \(L=A/s\). By the parallel inlet theorem the five nonfixed clean abscissae are \(1,2,x,y,b\) in normalized units. There are two cubic classes at each of \(2,x\), and all other numerical fibres have rank one. The other nonfixed abscissa is purely dirty. Stages 10 and 11 are individually truthful, at the first two **different interior fixed** physical abscissae \(w,t\); their normalized values are \(Y=w/s,\ W=t/s\).

Keep the notation
\[
 B=X^2(X-2)^2/4,\quad Q=X(X-1)(X-2)(X-x),\quad
 J(X)=\int_0^X Q(t)\,dt,\quad D(X)=3X^2-15X+20 .
\]
For a polynomial \(V\), denote its integral up to \(Y\) by \(I_V(Y)\). The true fifth-grade defect \(\mathbf g=(Z-xI)(Z-2I)\mathbf v\) is constant on every numerical fibre and zero at the fixed, dirty and both changing labels. On \(1,y,b\) it takes the values specified by the [parallel cubic law and pair relation](../erk12-late-surplus-one-adjoint-thirteen-parallel-inlet/README.md#the-two-cubic-values-share-a-rational-law). Put \(A_\lambda(X)=X-x+\lambda(X-1)\). In particular
\[
 A_\lambda(z)g_z=(z-x)^2B(z)\quad (z=1,2,x,y,b),\qquad
 \lambda xD(x)(y-2)(b-2)+4(\lambda-x+2)(y-x)(b-x)=0 .            \tag{1}
\]
The facts \(x\ne0,2\), \(y,b\ne2,x\) and \(D(x)>0\) imply \(\lambda\ne0,x-2\). The case \(A_\lambda\) constant is not dropped.

Interpolate \(g_z\) on \(0,1,2,x,y,b\) by the unique polynomial \(G\) of degree at most five. Since \(g_0=g_2=g_x=0\) and \(g_1=(1-x)/4\),
\[
 G(X)=X(X-2)(X-x)q(X),\qquad q(X)=-1/4+(X-1)(aX+d).
\]
The polynomial
\[
 E_\lambda(X)=
 \frac{X(X-2)(X-x)/4-A_\lambda(X)q(X)}{X-1}
\]
has degree at most two; the numerator vanishes at 1. By (1) its evaluations at \(y,b\) are zero. Hence \(E_\lambda(X)\) is a constant multiple, possibly zero for now, of \((X-y)(X-b)\). Multiply the second equality of (1) by this constant, and use \(E_\lambda(2)=-(\lambda-x+2)q(2),\ E_\lambda(x)=-\lambda q(x)\). It follows without dividing by any interpolation determinant that
\[
                         xD(x)q(2)+4q(x)=0.                         \tag{2}
\]

In fact \(E_\lambda\) is not identically zero. Otherwise \(A_\lambda(X)G(X)=(X-x)^2B(X)\) identically. If \(A_\lambda\) is constant the degrees preclude this. If linear, its root is neither \(x\) nor 2, by \(\lambda\ne0,x-2\); the only other root of the right side is 0. Thus \(\lambda=-x\) and \(G=X(X-2)^2(X-x)^2/[4(1-x)]\). But \(I_G(Y)\ne0\) for every real \(Y\ne0\): after removal of the fixed nonzero factor the integrand is \(X\) times a nonzero square; its sign and the direction of integration reverse together for \(Y<0\). The next paragraph proves \(I_G(Y)=0\), excluding this exceptional interpolation identity.

## The two original fixed rows restrict the first scale

The actual input \(\mathbf G\) obtained by masking \(G\) off the dirty fibre and subtracting \(\mathbf g\) vanishes on **all** nonfixed stages and on the origin. It has scalar model \(G\) and agrees with \(G(z)\) on each fixed stage. The masking subtracts a scalar multiple of the actual quadratic defect supported at the one dirty abscissa. The input \(\mathbf J=L\mathbf Q\) from the parallel inlet theorem likewise vanishes on every nonfixed stage and the origin, and equals \(J(z)\) on fixed stages. Both inputs have grade at most five. At the first fixed stage no positive fixed source is available; at the second, only the first can contribute. Original truthfulness through grade six gives
\[
 I_J(Y)=I_G(Y)=0,\qquad J(Y)I_G(W)-G(Y)I_J(W)=0.                 \tag{3}
\]
The first equation for \(J\) has already given \(x=Y(Y-2)(2Y-5)/D(Y)\). The three necessary equations (2), \(I_G(Y)/Y^2=0\), and the second equation of (3) divided by \(W^2\) are linear in \(a,d,1\). Let \(C\) denote their coefficient matrix in exactly that order. With the stated formula substituted for \(x\), exact polynomial calculation gives
\[
                  \det C=\frac{Y^5(W-Y)^2}{28800D(Y)^5}H(Y,W).
\]
The replay constructs \(H\in\mathbb Z[Y,W]\) by exact division: it is primitive, has bidegree \((16,2)\), and its \(Y^{16}W^2\) coefficient is 288. The displayed prefactor never vanishes on the chart. For each of the twenty ordered pairs of different physical interior nodes \(w,t\), substitution \(W=(t/w)Y\) therefore gives a **nonzero degree-eighteen** polynomial whose leading coefficient is \(288(t/w)^2\). No root of all three equations is discarded at this step, even if the first two become dependent.

## An exterior terminal marker that does not depend on the remaining cubic parameter

In physical coordinates put \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\). The [original terminal marker](../erk12-nineteen-full-spread-neutral-head-census/README.md#1-work-on-original-clock-fibres-including-any-raw-origin) states \(F(\mathbf c)-\mathbf e_{19}\in F_6\). On nonfixed clean stages its entries are just \(F(sz)\). We prove the necessary polynomial membership
\[
 F(sX)\in\operatorname{span}\{J(X),\,XJ(X),\,G(X),\,XG(X),\,(X-x)^2B(X)\}.  \tag{4}
\]

On clean stages every sixth-grade defect is \(vR_3(z)+\chi D_1(z)\) with the indicated degree limits. For the marker the two different cubic values at 2, with equal \(\chi\), force \(R_3(2)=0\). Write \(u=(z-2)v,\ k=\chi+(z+7)u/4\); in terms of these the expression is \(kD_1(z)+uE_2(z)\). On the two early \(x\)-classes, \(k\) is constant because \(L\mathbf S=0\) there, while \(u\) changes. The marker is constant, so \(E_2(x)=0\). Thus its exterior reads are \(k D_1(z)+g E_1(z)\). On all nonfixed clean stages we have \(k=5(g-J(z))/4\): combine \(L\mathbf Q=(Z-xI)\mathbf S-L\mathbf S=0\), \(L\mathbf S=I_B(z)-4k/5\), and \(J=(X-x)B-I_B\). On those same stages \(g=G(z)\) by interpolation. These relations show that \(F(sX)\) equals a linear combination of \(J,XJ,G,XG\) on the five nonzero nonfixed clean labels, as well as at zero. Since each polynomial has degree at most six, the difference is a multiple of the monic nodal polynomial with these six roots. By (1), \((X-x)^2B-A_\lambda G\) is also such a multiple, and it is **nonzero** by the previously excluded \(E_\lambda\equiv0\). As \(A_\lambda G\) is already in the span of \(G,XG\), this proves (4). Thus an exact fixed-stage marker eliminates \(\lambda\) itself without any choice, numerical fit, or finiteness assumption for its earlier cubic amplitudes.

## Two independently good places exclude every characteristic-zero root

The five physical interior nodes are exactly the simple roots of \(F(X)/X\), with leading coefficient 132. Work in their splitting field. At each of the primes 1321 and \(10{,}000{,}019\), the five roots reduce to **five distinct nonzero elements** of the prime field. They are integral there because 132 is a unit. At any chosen place the labeling can be permuted, so the checker explicitly covers all twenty ordered residue pairs.

For each pair form the full quotient of \(\mathbb F_p[Y]\) by \(H(Y,(t/w)Y)\). The replay checks the leading coefficient and degree eighteen; it does **not** need this quotient to be a field or reduced. Within it verify that \(Y\), the reduced denominator factors of \(x(Y)\), the first-two-row Cramer determinant for \(a,d\) and all Cramer denominators are units, by polynomial extended gcd. Thus the unique rational functions for \(a,d\), computed by characteristic-zero Cramer identities, apply at every candidate. Finally form the six columns \(J,XJ,G,XG,(X-x)^2B,F((w/Y)X)\) in the coefficient basis \(X,\ldots,X^6\). Their determinant, which must vanish by (4), is a **unit in the full quotient**, for all twenty pairs at each prime. The division-free determinant calculation works over this potentially nonfield quotient.

For completeness, this proves an exclusion over characteristic zero, not a finite-field search for tableaus with integral coefficients. If a genuine real \(Y\) existed, the degree-eighteen equation would make it algebraic over the fixed-node field. Its unit leading coefficient makes \(Y\) integral over the local ring at either selected place. Extend that place to the field containing \(Y\). Its residue is a root of the full reduced polynomial. The gcd tests preclude every vanishing denominator, including the possibility that the first two equations used for Cramer were singular at that candidate. Hence (4) specializes to a zero determinant at that root, contradicting its computed inverse. No reduction of an unproved rational or integral arbitrary tableau entry (such as \(a_{21}\)) is involved. The prior chronology and multidirty results exhaust this chart at thirteen abscissae. Run the shared input verifier and the accompanying Python replay with SymPy and python-flint; this result is a written proof plus exact checks, not a new native Lean certificate.
