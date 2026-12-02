# The dormant living origin is impossible at visible length three

**Scope.** Work over the reals with an original strictly explicit eighteen-stage Runge–Kutta tableau of ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case, true head length three, and \(\ell_1=0\), \(b_1\ne0\) at the original first physical stage. There is no quartic-rank or total zero-weight hypothesis. This is a written exclusion with exact rational replay.

## 1. The original dormant moments

By the [rank-independent length-three reduction](../erk12-cyclic-visible-rank-three-common-head/README.md), the original dormant living sites are exactly four, with distinct clocks \(0,x,z,y\) in that strict physical order. In particular \(x,z,y\ne0\), with no numerical ordering imposed. There is a nonzero head polynomial \(R\) of degree at most three with

$$
 \int_0^1 X(X-x)(X-z)(X-y)R(X)X^k\,dX=0\quad(k=0,\ldots,4).
 \tag{1}
$$

If \(\deg R\le1\), we can use the degree-at-most-four polynomial \(f=(X-x)(X-z)(X-y)R\) as the test in (1), contradicting the positive integral of \(Xf(X)^2\) on \((0,1)\). Thus \(n=\deg R\) is two or three, and we divide by its nonzero leading coefficient to make \(R\) monic.

The same reduction gives two genuine forward marks at the first nonorigin dormant site and two backward marks at the last:

$$
 \int_0^x XR(X)\,dX=\int_0^x X^2R(X)\,dX=0,\qquad
 \int_y^1 R(X)\,dX=\int_y^1 XR(X)\,dX=0.
 \tag{2}
$$

The two crossed primitive identities for the intermediate dormant site are not used in this exclusion. Equations (2) already pay the needed forward and backward primitives at the original physical sites, regardless of their numerical clocks.

The forward equations in (2), after \(X=xY\) and division by nonzero powers of \(x\), are orthogonality to \(1,Y\) with weight \(Y\) on \([0,1]\). This substitution is valid for either sign of \(x\). Direct integration shows that they force \(R=J_{2,x}\) in degree two and \(R=J_{3,x}+uJ_{2,x}\) in degree three for some scalar \(u\), where

$$
 J_{2,x}(X)\coloneqq X^2-\frac65xX+\frac3{10}x^2,\qquad
 J_{3,x}(X)\coloneqq X^3-\frac{12}{7}xX^2+\frac67x^2X-\frac4{35}x^3 .
 \tag{3}
$$

Indeed both displayed polynomials satisfy the two forward equations. After subtracting the claimed monic expression, any remaining difference is of degree at most one and also orthogonal to both terms in the scaled variable. Its square against the positive weight \(Y\) has zero integral, so that difference is zero.

## 2. Eliminate the intermediate clock without division

Define

$$
 P(X)\coloneqq X(X-x)(X-y)R(X),\qquad
 m_k\coloneqq\int_0^1 X^kP(X)\,dX\quad(k=0,\ldots,5).
 \tag{4}
$$

Then (1) says \(m_{k+1}=z m_k\) for \(k=0,\ldots,4\). In particular the two rows \((m_0,\ldots,m_4)\) and \((m_1,\ldots,m_5)\) have every minor of order two equal to zero. Use the following polynomial consequences:

$$
 V_j\coloneqq m_0m_{j+1}-m_1m_j\quad(j=1,2,3,4),\qquad
 W\coloneqq m_1m_3-m_2^2 .
 \tag{5}
$$

All are zero by those exact original moments. No division by \(m_0\) or \(m_1\) is made, even if both vanish; that possibility is retained by the additional minor \(W\).

For \(y=1\) the backward equations are tautological, and we specialize (4)–(5) directly at that endpoint. For \(y\ne1\) they can be divided by \(1-y\) to give two polynomials \(B_0,B_1\), where \(r_j\) denotes the coefficient of \(X^j\) in \(R\):

$$
 B_k\coloneqq \sum_{j=0}^{n}\frac{r_j}{j+k+1}
                  (1+y+\cdots+y^{j+k})=0
 \qquad(k=0,1).
 \tag{6}
$$

In degree two these are polynomials in \(x,y\); in degree three they are affine in \(u\), while the minors (5) are quadratic or lower in \(u\).

## 3. Four exact polynomial eliminations

The [standalone replay](check.py) uses only exact rational polynomial arithmetic. It takes the following resultants or gcds; multiplying by nonzero rational content does not change any common zero.

- **Degree two, \(y=1\).** The two univariate polynomials \(V_1,V_2\) at \(y=1\), both of degree six in \(x\), have gcd one in \(\mathbb Q[x]\).
- **Degree two, \(y\ne1\).** The two polynomials \(\operatorname{Res}_y(B_0,B_1)\) and \(\operatorname{Res}_y(B_0,V_1)\), of degrees six and sixteen in \(x\), have gcd one.
- **Degree three, \(y=1\).** The resultants in \(u\) of \(V_1\) with \(V_2,V_3,W\), at \(y=1\), all have degree twenty-four in \(x\). Their successive gcd degrees are \(24,6,0\), so the three have gcd one. The use of \(W\) keeps this exact even on the possible locus \(m_0=m_1=0\), rather than silently dividing it away.
- **Degree three, \(y\ne1\).** Let \(F=\operatorname{Res}_u(B_0,B_1)/(y-1)^2\). This is exact polynomial division, checked in the replay. Since \(y\ne1\), an actual common root still gives \(F(x,y)=0\). Form the three inner resultants in \(u\) of \((V_1,B_0),(V_1,B_1),(V_2,B_0)\). The resultants in \(y\) of \(F\) with those three polynomials have degrees \(56,60,56\) in \(x\), with successive exact gcd degrees \(56,44,0\).

Each use of a resultant is valid even if specialization reduces a degree. For two polynomials with a common finite root at the actual value of the eliminated variable, the fixed-degree Sylvester matrix specializes to a matrix whose shifted polynomial rows all vanish under evaluation at that root. The evaluation column is nonzero because it contains the constant monomial \(1\). Hence the determinant vanishes even if a leading coefficient specializes to zero or one polynomial specializes to zero identically. This applies to both the inner and outer resultants for the last case.

These exact gcd checks contradict the simultaneous equations in every case, so this dormant living origin cannot occur. The proof does not exclude other head lengths or the wholly raw sextic alternative.
