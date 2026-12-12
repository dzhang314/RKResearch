# A small finite locus for the joint old secant drop, with its literal-parameter residue removed

**Proposition.** Retain the paid real regular zero-affine \(F\) chart above \(47\) at a nonzero-scale affine place, including its actual earlier formulas. Assume \(t,r\) integral with \(t\) unit, \(\bar r\notin\{0,2\}\), and \(A=D_5(2t),\,a_{\rm old},\,\pi\) units, with integral \(m\) and monic \(Q,\mathcal T\). If the **old late-product secant** \(l\) has zero residue, the actual parameter residues \((\bar t,\bar r)\) belong to a small explicit two-polynomial locus with nonzero \(t\)-projection of degree at most \(35\). This includes the shared \(l,\beta\) residue failure in the [zero reduced square](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-linear-marker-complement-zero-square-guard/README.md) and [zero affine coefficient](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-vanishing-q-old-late-head-filter/README.md) filters when those calculations route to this failure. The case \(\bar r=1\) forces \(\bar t=32\) and is already excluded by its actual rational-affine proof. Other points of the small locus and other denominator/old label failures are not excluded here. Unrestricted ERK12 remains **19–20**. Source-only proof.

## 1. Reduce the two actual secants before eliminating any parameter

Use the [original harmonic and late formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#1-obtain-a-safe-head-formula-before-using-any-square), with \(A=D_5(2t), B=D_5(t), R=A-2B\), \(f(X)=X^2(2-X)\), and
\[
\begin{split}
   H_0(X)&=2+(3-40t)X+h_2X^2+h_3X^3,\\
   h_2&=-2(4752t^5-5280t^4+1800t^3-240t^2+1),\qquad h_3=-528t^5,\\
   K&=h_3+H_0(r)/f(r),\qquad
      a_{\rm old}=4K/A,\qquad \kappa=(K-h_3)/(3A).
\end{split}
\]
All denominators here are units under the stated branch. The genuine identity \(\pi l=a_{\rm old}r\beta\) with \(l=D_X-a_{\rm old}\zeta\) and \(\beta=\gamma/4-2\zeta\) pays \(\bar\beta=0\) when \(\bar l=0\); both are integral since \(\zeta=\gamma/8-\beta/2\), \(\gamma=20-8e+3j\) and \(Q=X^2-eX+j\) is integral. The exact old equality \(D-J_1(\zeta+\beta/X)\equiv0\bmod\mathcal T\) is the actual untapped secant, \(J_1=a_{\rm old}(X-r)\). Work in the integral monic quotient with \(X\) a unit there because \(\pi\) is. Reducing yields \(\bar D-\bar\zeta\,\bar J_1\) divisible by a monic quadratic, although it is affine. Thus in residue the identity is \(\bar D=\bar\zeta\,\bar J_1\), even if \(\bar{\mathcal T}\) is not squarefree. Consequently \(\bar D(\bar r)=0,\ \bar D_X=\bar a_{\rm old}\bar\gamma/8\), without dividing by any old clock difference or by \(\bar l\).

The actual formulas \(D(1)=-8R/A,\ D_X=(4K-4h_3-3A)/A\) give two residue equations (write unbarred symbols in the following polynomial expressions and reduce their coefficients upon evaluation):
\[
     (r-1)(4K-4h_3-3A)=8R,\qquad
                 (4r-2)K+4h_2+12h_3+3A-3/r=0 .
\]
For the second, \(D_X=a_{\rm old}\gamma/8\) gives \(K\gamma=8K-8h_3-6A\). Matching the true cubic \(K(X-r)Q=H_0-(K-h_3)f\) gives \(e=2-r-(h_2+2h_3)/K,\ j=-2/(Kr)\). Therefore \(K\gamma=(4+8r)K+8h_2+16h_3-6/r\), yielding the displayed relation. All inversions in this derivation of the residue equations are covered by \(A,a_{\rm old},r,f(r)\) units, not by a nonsingular late-product denominator.

## 2. A degree-at-most-35 nonzero projection

Substituting \(K=h_3+H_0(r)/f(r)\) and clearing the unit \(f(r)\) gives
\[
\begin{split}
 P_D(t,r)&=(r-1)(4 H_0(r)-3 A f(r))-8R f(r),\\
 P_L(t,r)&=(4r-2)(h_3 f(r)+H_0(r))
                    +(4h_2+12h_3+3A) f(r)-3 f(r)/r .
\end{split}
\]
The expression \(f(r)/r=r(2-r)\) is a polynomial. Both have \(t\)-degree at most five. The first has \(r\)-degree at most four; the second at most three because the cubic coefficients in \(h_3 f(r)+H_0(r)\) cancel identically. Thus the \(r\)-resultant over \(\mathbb F_{47}\) has \(t\)-degree at most \(3\cdot5+4\cdot5=35\).

It is nonzero. Evaluate these two low-degree polynomials at \(t=1/2\) as a purely symbolic residue witness (not an asserted physical point). Here \(A=1,\ B=0,\ h_2=31,\ h_3=-33/2\). The resulting residue polynomials, with both top \(r\)-degrees preserved, are
\[
 P_D=31r^4+r^3+33r^2+29r+39,\qquad
 P_L=16r^3+32r^2+36r+43 .
\]
In the Euclidean algorithm the monic cubic is \(r^3+2r^2+14r+35\), its monic quadratic remainder is \(r^2+11r+4\), and the next remainder is \(15r+24\). At its root \(r=36\) the quadratic is \(4\ne0\). Thus the specialized resultant is nonzero. The residue locus in question therefore has at most 35 possible \(t\) values in the algebraic closure, irrespective of how many are attainable and without a full \(F,M\) resultant. No particular \(t\) root of this small projection is taken to lift.

## 3. The branch \(\bar r=1\) passes to the already exact exclusion

At \(r=1\) the first secant equation forces \(R=A-2B=0\). Since \(f(1)=1\), substituting \(K=5-40t+h_2+2h_3\) into the second gives \(7-80t+6h_2+16h_3+3A=0\). After dividing by the unit \(8\), the second is the quintic
\[
                  -6600t^5+5940t^4-1800t^3+180t^2+5t-1=0 .
\]
The first has \(A-2B=3960t^5-4620t^4+1800t^3-240t^2+1\). Their reduced monic forms are
\[
  t^5+38t^4+9t^3+27t^2+4,\qquad
  t^5+32t^4+43t^3+38t^2+35t+40 .
\]
Take their difference, then successive monic Euclidean remainders:
\[
  t^4+10t^3+6t^2+2t+41,\qquad
  t^3+9t^2+37t+25,\qquad t^2+25t+9 .
\]
The next remainder is \(5t+28\), of root \(32\); the quadratic vanishes at \(32\). Their gcd is therefore \(t-32\) in every residue extension. Hence the whole \(r=1\) residue branch of this joint secant drop is \((\bar t,\bar r)=(32,1)\), excluded by the [original double-pole proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-double-pole-thirty-two-one-complete/README.md) under the same true paid \(F\) guards, including at extending or ramified places. No claim is made about the other \(r\) values of this small locus or failures of its stated residue-unit assumptions.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
