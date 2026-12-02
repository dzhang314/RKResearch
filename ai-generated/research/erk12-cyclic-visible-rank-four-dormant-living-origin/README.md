# The dormant living origin is impossible at visible length four

**Scope.** Let a real original strictly explicit eighteen-stage tableau have ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case with measured head length four, and \(b_1\ne0,\ \ell_1=0\) at the original physical origin. No quartic-rank or total raw-count assumption is made. This is a written exclusion with exact rational replay.

## 1. Original physical clocks and their paid moments

The [actual length-four geometry](../erk12-cyclic-visible-rank-four-common-head/README.md) supplies the monic hull \(D\) of \(d=4\) or \(5\) distinct original dormant living clocks, including the physical origin of clock zero. Let \(x\) be the clock of the first nonorigin dormant stage and \(y\) the clock of the last dormant stage, using strict physical order. These are distinct and nonzero, and no numerical order is imposed. It also supplies a nonzero scalar head polynomial \(R\) of degree at most three with

$$
 \int_0^1 R(X)D(X)f(X)\,dX=0\quad(\deg f\le8-d),
 \qquad
 \int_0^x X^k R(X)\,dX=0\ (k=1,2),\quad
 \int_y^1 X^k R(X)\,dX=0\ (k=0,1).
 \tag{1}
$$

Both forward and backward marks are genuine rooted-space equalities on the original sites. The first pair at \(x\ne0\) rules out \(\deg R\le1\) by rescaling \(X=xY\) and testing the square of \(R(xY)\) with weight \(Y\) on \([0,1]\). Thus \(R\) can be taken monic of degree two or three by dividing its nonzero leading coefficient. The same two forward marks give

$$
 R=J_{2,x}\quad(n=2),\qquad
 R=J_{3,x}+uJ_{2,x}\quad(n=3),
 \tag{2}
$$

with the polynomials of the [length-three scalar exclusion](../erk12-cyclic-visible-rank-three-dormant-living-origin/README.md):

$$
 J_{2,x}(X)\coloneqq X^2-\frac65xX+\frac3{10}x^2,\qquad
 J_{3,x}(X)\coloneqq X^3-\frac{12}{7}xX^2+\frac67x^2X-\frac4{35}x^3.
 \tag{3}
$$

The normalization is valid for either sign of \(x\), and can be verified by direct integration followed by the positive degree-one weighted square test.

If \(d=4\), write \(D=X(X-x)(X-z)(X-y)\) in actual dormant physical order. Then the five scalar moments and four endpoint primitives in (1) are exactly the scalar system in the cited length-three exclusion. Its rational resultant proof uses only these identities, not the tableau's head length or quartic rank. It excludes this \(d=4\) case.

## 2. Five original dormant clocks, with \(y\ne1\)

For \(d=5\), write \(D=X(X-x)(X-z_1)(X-z_2)(X-y)\), where \(z_1,z_2\) are the two intermediate dormant clocks in physical order. The four ordinary moments in (1) say that the numbers

$$
 m_k\coloneqq\int_0^1 X^k X(X-x)(X-y)R(X)\,dX
 \quad(k=0,\ldots,5)
 \tag{4}
$$

satisfy \(m_{k+2}-(z_1+z_2)m_{k+1}+z_1z_2m_k=0\) for \(k=0,\ldots,3\). Hence the matrix with rows \((m_k,m_{k+1},m_{k+2})\) has rank at most two; every maximal minor vanishes. In particular let \(V_0,V_1\) be the determinants using the zero-based row sets \(012,013\), respectively. This implication does not divide by any moment or any minor.

If \(y\ne1\), divide the two backward marks by \(1-y\) to obtain polynomials \(B_0,B_1\), with the coefficient formula

$$
 B_k\coloneqq\sum_{j=0}^{n}\frac{r_j(1+y+\cdots+y^{j+k})}{j+k+1},
 \qquad r_j=[X^j]R,\qquad k=0,1 .
 \tag{5}
$$

Both \(B_0,B_1\) vanish. The [exact rational replay](check.py) verifies the following.

- In degree two, \(\operatorname{Res}_y(B_0,B_1)\) and \(\operatorname{Res}_y(B_0,V_0)\) have degrees \(6,24\) in \(x\) and gcd one in \(\mathbb Q[x]\).
- In degree three, \(\operatorname{Res}_u(B_0,B_1)\) is divisible exactly as polynomials by \((y-1)^2\); denote the quotient by \(F\). Since \(y\ne1\), a common root of the two backward equations still satisfies \(F(x,y)=0\). Take the three inner resultants in \(u\) of \((V_0,B_0),(V_0,B_1),(V_1,B_0)\), then their resultants in \(y\) with \(F\). These three polynomials have degrees \(84,90,84\) in \(x\), with successive gcd degrees \(84,66,0\).

Every successive resultant is necessary even at a degree drop: a common finite root of the specialized shifted polynomials supplies the nonzero monomial evaluation column in the fixed-degree Sylvester matrix, including when a specialized polynomial is identically zero. Thus a possible \(x\) would be a common zero of polynomials whose exact rational gcd is one. This rules out \(y\ne1\).

## 3. Five original dormant clocks, with \(y=1\)

At \(y=1\) the backward marks are tautological. Instead, use the actual numerical origin axis \(\mathbf e_1\in E_6\): every row in the whole sixth annihilator has its coefficient zero there because \(\ell_1=0\). The [genuine scalar-plus-pure decomposition](../../lean/RKCert/ReviewedNative/GradedSeparation.lean) gives a scalar polynomial \(P\) of degree at most six with \(\mathbf e_1-P(\mathbf c)\in F_6\). All pure vectors vanish at the origin, so \(P(0)=1\). At each other dormant physical site the pure sextic also vanishes, because the site is off core and its head is zero. Therefore \(P(x)=P(z_1)=P(z_2)=P(1)=0\). These are distinct abscissae by the actual whole-fibre theorem.

For each \(k=1,\ldots,5\), the model error can be paired with the actual scalar mark \(C^k\) and the output row, since the total grade is at most \(6+5=11\). This gives

$$
 \int_0^1 X^kP(X)\,dX
 =\mathbf b^{\mathsf T}C^k\mathbf e_1
 =b_1c_1^k=0 .
 \tag{6}
$$

Thus \(P=(X-1)T\), where \(T\ne0\) has degree at most five and is orthogonal to every polynomial of degree at most four with respect to the positive interior weight \(X(1-X)\). If its degree were at most four, its positive square integral would contradict this. It is therefore a nonzero multiple of the shifted Jacobi polynomial \(T_5\) below. Uniqueness up to scale follows by matching leading coefficients and squaring the difference. Write

$$
 \begin{aligned}
 T_4(X)&\coloneqq42X^4-84X^3+56X^2-14X+1,\\
 T_5(X)&\coloneqq132X^5-330X^4+300X^3-120X^2+20X-1.
 \end{aligned}
 \tag{7}
$$

The exact replay verifies their weighted orthogonality through degrees three and four, respectively, proves they are coprime over \(\mathbb Q\), and brackets five distinct real roots of \(T_5\) in \((0,1)\), including exactly \(1/2\). Hence \(x,z_1,z_2\) are three distinct roots of \(T_5\).

Now put \(V(X)=R(X)(X-x)(X-z_1)(X-z_2)\), of degree at most six. With \(y=1\), the four scalar moments in (1) say that \(V\) is orthogonal through degree three for weight \(X(1-X)\). Divide by \(T_5\), writing \(V=H T_5+G\) with \(\deg H\le1\) and \(\deg G\le4\). The weighted orthogonality of \(T_5\) makes \(H T_5\) orthogonal through degree three. Therefore \(G\) is a multiple of \(T_4\), by matching the leading degree-four coefficient and testing the square of the degree-at-most-three difference. This handles a degree drop of \(G\) as well. Since \(G(x)=0\) and the consecutive \(T_4,T_5\) have no common root, \(G=0\).

Cancelling the three shared linear factors gives \(R\) as the monic hull of the two complementary roots of \(T_5\), multiplied by a nonzero affine polynomial after absorbing a nonzero scale. Call that monic hull \(L\). The two forward marks in (1) force the affine coefficients into the kernel of the matrix with entries \(M_1,M_2;M_2,M_3\), where \(M_k=\int_0^x X^k L(X)\,dX\). Its determinant \(M_1M_3-M_2^2\) is nonzero by the exact rational replay: all 50 pairs of a two-root hull and a target root of \(T_5\) are enclosed away from zero, including all 30 actual target-outside-hull cases. The absolute lower bound in each enclosure exceeds \(10^{-15}\). This is incompatible with a nonzero affine factor and closes the endpoint \(y=1\).

The \(d=4\) and \(d=5\) cases exhaust the dormant living length-four origin. No conclusion about the wholly raw cyclic alternative is made here.
