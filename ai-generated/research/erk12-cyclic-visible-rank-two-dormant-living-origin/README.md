# A dormant living origin is impossible in the visible length-two chart

**Scope.** Let a real strictly explicit eighteen-stage Runge–Kutta tableau have ordinary order twelve and pure sextic rank six. In the non-eigen, clock-noninvariant cyclic visible-stable case with length-two head, its original origin cannot have zero first residual but nonzero ordinary weight. No total zero-weight count is assumed. The proof uses actual ordinary tree pairings and a small exact rational obstruction; it is not an end-to-end Lean certificate.

## 1. The three original dormant sites

Write \(E_j,F_j\) for the genuine numerical and pure rooted grade-\(j\) spaces, \(\mathbf b\) for the weights, \(\mathbf c,C\) for the abscissae and their diagonal matrix, and \(\boldsymbol\ell^{\mathsf T}\) for the first residual. A site is active if \(\ell_i\ne0\) and dormant living if \(\ell_i=0\) and \(b_i\ne0\). Use one-based physical stage indices. The [actual head geometry and its profile](../erk12-cyclic-visible-rank-two-active-origin/README.md) give

$$
 F_j=U+\mathbf w\,\mathcal P_{j-4}(\mathbf c) \quad (j=4,5,6),\qquad
 b_iw_i=\ell_iP_0(c_i),\qquad
 w_i=R(c_i)\text{ if }\ell_i\ne0,
 \tag{1}
$$

where \(P_0\ne0\) has degree at most three, \(R\) has degree at most four, and \(U\) is the literal coordinate space of exactly three simultaneously raw and residual-null nonorigin sites. At least twelve original sites are active, with distinct clocks. In particular \(R\ne0\), for otherwise \(P_0\) would vanish on those twelve clocks by (1).

Assume now \(\ell_1=0\) and \(b_1\ne0\). The three quiet core sites leave at most three dormant living sites, including the strict origin with \(c_1=0\). Define their distinct-clock hull and its degree:

$$
 D(X)\coloneqq\prod_{a\in\{c_i:\,\ell_i=0,\ b_i\ne0\}}(X-a),\qquad
 d\coloneqq\deg D\le3.
 \tag{2}
$$

For every polynomial \(f\) of degree at most \(7-d\), ordinary scalar exactness and the eleven vanishing scalar residual moments give

$$
 \int_0^1 R(X)D(X)f(X)\,dX
 =\sum_i b_iR(c_i)D(c_i)f(c_i)
 =\sum_i \ell_iP_0(c_i)D(c_i)f(c_i)=0 .
 \tag{3}
$$

The first equality pays degree at most eleven and the last degree at most ten. The middle equality follows from (1) on active sites. At all other sites both sides vanish, either because the ordinary weight is zero or because the clock is a root of \(D\). It applies to individual original coordinates even if arbitrary dormant or active clocks could repeat.

If \(d\le1\), take \(f=RD\); the square of the nonzero real polynomial \(RD\) has positive integral. If \(d=2\), either \(\deg(RD)\le5\), when the same test works, or \(RD\) has degree six, orthogonal to every polynomial of degree at most five. A nonzero multiple of the shifted Legendre polynomial \(L_6\) with the same leading coefficient has the same orthogonality; the square of the difference would have zero integral, so the two polynomials coincide. But \(D(0)=0\) whereas \(L_6(0)=1\). Hence \(d=3\), and the at most three dormant living sites are exactly three original physical sites with three distinct clocks. Let \(i_x\) and \(i_y\) be their two nonorigin stages in physical order \(1<i_x<i_y\). Write \(x\coloneqq c_{i_x}\), \(y\coloneqq c_{i_y}\). They are distinct and nonzero; no numerical order of \(0,x,y\) is assumed. We have \(D=X(X-x)(X-y)\). If \(\deg R\le2\), we may take \(f=RD/X\) in (3) and contradict the positive integral of \(X f(X)^2\), whose integrand is positive on an open subinterval of \((0,1)\). Therefore \(\deg R\in\{3,4\}\).

## 2. A forward and a backward primitive on original coordinates

Construct a genuine grade-four vector supported only on the three dormant sites. Subtract from \(R(\mathbf c)-\mathbf w\) the core vector \(\mathbf u\in U\) agreeing with it on all the literal core sites, which is possible because all their literal axes are in \(U\). Set

$$
 \mathbf s\coloneqq R(\mathbf c)-\mathbf w-\mathbf u.
 \tag{4}
$$

By (1), \(\mathbf s\) is zero on both active sites and core sites, so its support is contained in the three dormant living sites. Moreover \(\mathbf s-R(\mathbf c)\in F_4\), so \(R\) is a scalar polynomial model of this actual vector. This construction uses no quotient of stage coordinates.

Let \(J\) be the ordinary primitive vanishing at zero. The actual grade-four comparison in (4) gives \(C\mathbf s-\mathbf c\odot R(\mathbf c)\in F_5\), since multiplication by \(\mathbf c\) raises grade by one. Advancing by \(A\) raises it once more. The [primitive defect](../../lean/RKCert/ReviewedNative/GradedPrimitives.lean) for \(XR\), of degree at most five, yields

$$
 AC\mathbf s-(J(XR))(\mathbf c)\in F_6 .
 \tag{5}
$$

At \(i_x\), both \(U\) and the head vanish, so every vector in \(F_6\) has zero value there. Because stage \(i_x\) is the first nonorigin dormant living site physically, strict triangularity in \(AC\mathbf s\) permits only the earlier physical origin among the possible support sites. Its input is zero because \(c_1=0\). Thus

$$
 \int_0^x X R(X)\,dX=0.
 \tag{6}
$$

For the backward equation, the [true sixth adjoint band](../erk12-cyclic-native-flags/ERK12WidthEighteenCyclicFlag.lean) is the entire annihilator of \(E_6\), and its coefficients have the form \(\ell_iP(c_i)\) for polynomials of degree at most four. At the single actual coordinate \(i_y\) all these coefficients are zero since \(\ell_{i_y}=0\). By double annihilator, \(\mathbf e_{i_y}\in E_6\). This is the actual whole-band characterization, not a pooled clock argument; it does not require any other physical stage with the same clock to be residual-null. The [scalar-plus-pure decomposition](../../lean/RKCert/ReviewedNative/GradedSeparation.lean) thus supplies a polynomial \(P\) of degree at most six with \(\mathbf e_{i_y}-P(\mathbf c)\in F_6\). Let the backward primitive vanish at one:

$$
 (J_{\leftarrow}R)(X)\coloneqq\int_X^1 R(Y)\,dY.
 \tag{7}
$$

The extension \(A\mathbf e_{i_y}\) has model \(J(P)\) with genuine pure error of grade at most seven. The coordinatewise product with \(\mathbf s\) therefore has model \(R J(P)\) with pure error of grade at most \(4+7=11\). Similarly \(\mathbf e_{i_y}\odot(J_{\leftarrow}R)(\mathbf c)\) has model \(P J_{\leftarrow}R\) with pure error of grade at most \(6+5=11\). These bounds follow by the rooted-sum product rule (pure times numerical of grades \(m,n\) is pure of grade \(m+n\)) and the actual primitive defect theorem. Order twelve annihilates the two pure errors and pays both scalar integrals. Interchanging the ordinary integral over \(0\le Y\le X\le1\) gives

$$
 \begin{aligned}
 \mathbf b^{\mathsf T}\bigl(\mathbf s\odot A\mathbf e_{i_y}\bigr)
 &=\int_0^1 R(X)J(P)(X)\,dX\\
 &=\int_0^1 P(X)(J_{\leftarrow}R)(X)\,dX\\
 &=\mathbf b^{\mathsf T}\bigl(\mathbf e_{i_y}\odot(J_{\leftarrow}R)(\mathbf c)\bigr)
  = b_{i_y}\int_y^1 R(X)\,dX .
 \end{aligned}
 \tag{8}
$$

There is no assumption that \(y\) is in \([0,1]\): the Fubini calculation uses only \([0,1]\) and both primitives are polynomials, evaluated afterward at \(y\). The leftmost expression vanishes by strict triangularity: every possible support site of \(\mathbf s\) is physically at or before \(i_y\), the last dormant site, and column \(i_y\) is zero there. As \(b_{i_y}\ne0\), we have

$$
 \int_y^1 R(X)\,dX=0.
 \tag{9}
$$

## 3. The rational obstruction to the five moments and two primitives

Write \(n\coloneqq\deg R\in\{3,4\}\). Equations (3), (6), and (9) are homogeneous linear equations in the \(n+1\) coefficients of \(R\). The five scalar rows, with zero-based indices \(k=0,\ldots,4\), have the following entries at column \(j=0,\ldots,n\); row 5 is the forward primitive divided by \(x^2\ne0\):

$$
 M_{k j}\coloneqq\frac1{k+j+4}
              -\frac{x+y}{k+j+3}+\frac{xy}{k+j+2},
 \qquad M_{5 j}\coloneqq \frac{x^j}{j+2}.
 \tag{10}
$$

If \(y=1\), the backward equation is tautological; specialize (10) at \(y=1\) and use only the first six rows. If \(y\ne1\), divide (9) by \(1-y\ne0\) and append row 6:

$$
 M_{6 j}\coloneqq\frac{1+y+\cdots+y^j}{j+1}.
 \tag{11}
$$

Since \(R\ne0\), all maximal minors of the applicable matrix vanish. The [rational replay](check.py) clears only nonzero rational content and checks:

- For \(y=1\), two of these maximal minors have gcd one in \(\mathbb Q[x]\), in both degrees.
- For \(y\ne1\), take \(A_0\) to be the minor in rows \(0,\ldots,n\). In degree three, the three other row sets are \(0125,0126,0135\); in degree four, they are \(01235,01236,01245\). The three resultants in \(y\) with \(A_0\) have gcd one in \(\mathbb Q[x]\), in both degrees.

In the second case, a common finite root at the actual \(y\) makes the fixed-degree Sylvester determinant vanish after specializing \(x\) to its actual value, even if a polynomial drops degree there. Indeed evaluation at that \(y\) annihilates every shifted polynomial spanning the Sylvester row space, and the evaluation column begins with \(1\), so the specialized matrix is singular. This includes cases where one specialized polynomial is identically zero. Thus the actual \(x\) would be a common root of three polynomials whose exact rational gcd is one. The endpoint check also gives no possible \(x\). This contradicts the existence of \(R\), finishing the written dormant living origin exclusion.
