# A short clock-only crosscheck of the seven-adic collision Hermite read

**Exact scope.** Use the original real rank tuple and active-pair chart of the pinned [late-origin collision Hermite theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-collision-hermite/README.md). In particular an actual extra retained origin follows the fourth proper retained clock and precedes the first physical pole, and the fourth and pole have the same residue at an extending place above seven. Double clocks so their common residue is 1. Let \(W(x)=(x-r)(x-e)(x-t)\) be the cubic of the three earlier proper residue labels in this doubled scaling. Define \(w_0,w_1,w_2\) by
\[
                      W(1+y)=w_0+w_1 y+w_2 y^2+y^3 .
\]
Then its coefficients satisfy the exact necessary relation
\[
                         3w_0 w_2-w_0w_1-2w_0^2-2w_1^2=0 .
\tag{1}
\]
This is equivalent to that source's Hermite test **after imposing its grade-five interpolation at the fourth**, not a claim of another independent test or an exclusion.

## 1. Remove the finite part without any primitive division

All the following polynomial calculations are over the residue field of characteristic seven, not necessarily \(\mathbb F_7\) itself. The pinned source gives distinct first-three residue labels different from 1, so \(w_0=W(1)\ne0\). Write \(A=J[(x-1)xW]\), obtained by the integral primitive coefficients with denominators \(1,\ldots,6\), and put \(a=A(1)\), possibly zero. In the monic quotient by \(W\), let \(I,N\) be the quadratic remainders of \(-[A(x)/x]/(x-1)^3\) and \(-x^6/(x-1)^3\). The division by \(x\) in \(A/x\) is formal polynomial division; \(x-1\) is a unit in this quotient. These are the grade-five and \(7\)-multiplied grade-six interpolation data in the pinned source, with \(\overline{7J[xp_2]}=x^7\) in doubled coordinates. Let \(Z\) be the residue of the integral actual collision ratio. The grade-five fit gives \(I(1)=-Za\). The two polynomials at the collision test are \(R=xI\), \(S=x(N+\gamma W)\) with \(\gamma W(1)=-Z-N(1)\). The Hermite equation is \(a S'(1)-R'(1)=0\).

Let \(U_*=I-aN\). Substituting \(I(1)=-Za\) and \(N(1)+\gamma W(1)=-Z\) into the derivative equation gives \(U_*'(1)=a\gamma W'(1)\), and \(a\gamma W(1)=U_*(1)\). Thus the derivative equation is equivalent to
\[
                       (U_*'W-U_*W')(1)=0 .
\tag{2}
\]
Only the unit \(W(1)\) is used for the equivalence, so it also holds when \(a=0\) or \(Z=0\).

## 2. Exact quotient and Taylor calculation in characteristic seven

The polynomial \(A(x)-a x^7\) vanishes at \(x=0\) and has a double zero at \(x=1\). Indeed \(A(0)=0,\ A'(1)=0\), and \((x^7)'=0\) in characteristic seven. As \(x\) and \(x-1\) are coprime we have the polynomial
\[
                  H(x)=\frac{A(x)-a x^7}{x(x-1)^2}
\]
of degree at most four. By the definition of \(U_*\), it is represented modulo \(W\) by \(-H(x)/(x-1)\). Expand at \(x=1+y\). The exact primitive derivative is \(y(1+y)W(1+y)\) and \(x^7=1+y^7\). The first three coefficients of \(H\) are therefore
\[
         H(1+y)=\frac{w_0}{2}
          +\left(\frac{w_1}{3}-\frac{w_0}{6}\right)y
          +\left(\frac{w_2}{4}-\frac{w_1}{12}+\frac{w_0}{6}\right)y^2
          +O(y^3).
\]
Here division by \(1+y\) in the expansion is legitimate in the formal Taylor ring, with unit constant term; the displayed \(H\) itself was already an exact polynomial. Using \((x-1)^{-1}\equiv-(W-W(1))/[(x-1)W(1)]\pmod W\), the following polynomial represents \(U_*\) in the quotient:
\[
          -\frac{H(x)-H(1)}{x-1}
                           +\frac{W(x)-W(1)}{2(x-1)} .
\]
Both quotients on this line are exact polynomial quotients. Adding a multiple of \(W\) to a representative changes \(U_*'W-U_*W'\) at 1 only by \(W(1)^2\) times the derivative of the added multiplier. Here the representative has degree at most three and \(U_*\) at most two, so their difference is only a **constant** multiple of \(W\). Thus it has no effect on (2). The representative has value \((w_1+w_0)/6\) and derivative \(w_2/4+w_1/12-w_0/6\) at 1. Substitution in (2) and multiplication by the unit 12 gives (1). The check uses no new residue search or stage-bound inference.
