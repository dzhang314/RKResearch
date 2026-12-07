# Adaptive correction support at grades five and six

Status: independently peer-audited exact supplement to the sharp root-divisor correction-support theorem. The latter characterizes adaptive output support by signed atomic weighted moments and proves the complementary-grade catalecticant lower bound. Here the bound is sharp for **every target with nonzero bush correction** in grades five and six, over a real closed field, not only for generic targets. The number counted remains nonzero correction weights; inactive predecessor stages are allowed. All lower weights, unselected same-grade weights, and the full scalar stability function are preserved via the preceding atomic-realization theorem.

## 1. Grade six: exact answer

In the weighted moment formulation let \(x=X_\bullet\) (weight one), \(y=X_{[\bullet]}\) (weight two), and \(z_1,z_2\) be the two child variables of weight three. Write the following prescribed degree-five moments:
\[
 \begin{gathered}
 a=L(x^5)\ne0,\qquad b=L(x^3y),\qquad c=L(xy^2),\\
 d_j=L(x^2z_j),\qquad e_j=L(yz_j)\quad(j=1,2).
 \end{gathered}
\]
The other top moments are \(f_u=L(xX_u)\) for the four child types of weight four, and \(g_u=L(X_u)\) for the nine child types of weight five. The chain child of weight five has \(g_u=0\); the rest are arbitrary (including zeros). All moments of weighted degree below five must be zero. Put
\[
       M=\begin{pmatrix}a&b&d_1&d_2\\b&c&e_1&e_2\end{pmatrix},
             \qquad r=\operatorname{rank}M\in\{1,2\}.
\tag{1}
\]
Then the precise minimum adaptive output support is
\[
                             4+2r .
\tag{2}
\]
In particular it is generically eight, rather than the fixed universal support of thirty-six.

The lower bound is the complementary-grade moment rank sum: the blocks of weighted degrees \(0,1,4,5\) have rank one because of the nonzero bush moment; the block between degrees two and three is exactly \(M\), and the reflected block is its transpose. Thus (2) is necessary even when all stage coefficients are allowed to depend on the target.

### Rank one: six atoms suffice

Rank one and \(a\ne0\) mean \(c=b^2/a\) and \(e_j=(b/a)d_j\). Choose \(x_i=i,\ 0\le i\le5\), and weights
\[
 w_i=\frac{a(-1)^{5-i}}{5!}\binom5i .
\]
Their ordinary power moments satisfy \(L(x^j)=0\) for \(j<5\) and \(L(x^5)=a\). At the atoms set
\[
       y=(b/a)x^2,\qquad z_j=(d_j/a)x^3,\qquad
       X_u=(f_u/a)x^4\ (|u|=4),\qquad
       X_u=(g_u/a)x^5\ (|u|=5).
\]
Every weighted monomial is a constant times the corresponding power of \(x\). All lower moments vanish and the rank-one relations give exactly the prescribed top moments. All six weights are nonzero.

### Rank two: eight atoms suffice

Take the eight distinct rational nodes \(\xi_i\in\{-4,-3,-2,-1,1,2,3,4\}\); throughout the proof \(x_i=\xi_i\). Let
\[
 P(X)=\prod_{j=1}^4(X^2-j^2),\qquad
 w_i=\frac{N(\xi_i)}{P'(\xi_i)}
\tag{3}
\]
for a quadratic polynomial \(N\) of leading coefficient \(a\) and nonzero values at the nodes. The elementary Lagrange leading-coefficient identity says
\[
 \sum_i \frac{Q(\xi_i)}{P'(\xi_i)}
   = [X^7]Q(X)\quad(\deg Q\le7).
\tag{4}
\]
Indeed \(Q\) equals its degree-seven Lagrange interpolation polynomial, whose basis polynomial at \(\xi_i\) has highest coefficient \(1/P'(\xi_i)\). Consequently the weights (3) have power moments zero through degree four and fifth moment \(a\).

The main step is to choose \(y\) with the three lower linear moments \(L(y)=L(xy)=L(x^2y)=0\), the lower quadratic moment \(L(y^2)=0\), the two prescribed top moments \(L(x^3y)=b,\ L(xy^2)=c\), and with its atom coordinates independent of \(\mathbf1,\mathbf x,\mathbf x^{\odot2}\). Once this holds, the remaining child variables are assigned by linear equations.

Put \(\Delta=c-b^2/a\). First suppose \(\Delta\ne0\), and choose \(N(X)=a(X^2+1)\). There are two simple candidates for an auxiliary node vector:
\[
                         R_0(\xi)=\frac1{N(\xi)},\qquad
                         R_1(\xi)=\frac{\xi}{N(\xi)} .
\]
For either \(R\), identity (4) implies \(L(x^jR)=0\) for \(0\le j\le5\) since \(N R\) is a polynomial of degree at most one. Because \(P\) and \(N\) are even and \(P'\) is odd, pairing the opposite nodes gives \(L(R_0^2)=L(R_1^2)=0\). The two next quadratic moments have opposite nonzero signs:
\[
      L(x R_0^2)= -\frac1{1700a},\qquad
      L(x R_1^2)= \frac1{1700a}.
\tag{5}
\]
For completeness \(P(X)\equiv1700\pmod{X^2+1}\) by multiplying the four values \(-1-j^2\). The polynomial \(X(P(X)-1700)/(X^2+1)\) is monic of degree seven. Evaluating it at the eight nodes in (4) proves the first identity in (5). The second follows from \(X^3/(X^2+1)=X-X/(X^2+1)\) and (4).

Select the candidate \(R\) for which \(L(xR^2)\) has the sign of \(\Delta\), and choose
\[
                    y=\frac ba x^2+
                        \sqrt{\frac{\Delta}{L(xR^2)}}\ R .
\tag{6}
\]
All identities required for \(y\) now follow by expansion: the mixed moments of \(R\) with powers of \(x\) vanish, \(L(R^2)=0\), and the sole additional quadratic top contribution is \(\Delta\). The square root is available in a real closed field.

If \(\Delta=0\), we still need \(y\) independent of the powers below degree three. In this case use \(N(X)=aX^2\), which is nonzero at the eight nodes, and put
\[
                             y=\frac ba x^2+\frac1x .
\tag{7}
\]
For \(R=1/x\), (4) gives \(L(x^jR)=0\) for \(0\le j\le5\) and \(L(R^2)=L(xR^2)=0\), since multiplying by \(N\) leaves polynomials of degrees \(j+1,0,1\) respectively. Thus (7) has the desired moments, including the possibly singular leading two-by-two target block.

In both cases \(R\) is not the restriction of a polynomial of degree at most two to the eight distinct nodes. Otherwise multiplying that polynomial by the respective denominator (\(N\), or \(X\)) would give a polynomial identity, since the degree is at most four and there are eight roots of the difference. The numerator is nonzero and has smaller degree than its denominator, a contradiction. Therefore \(\mathbf1,\mathbf x,\mathbf x^{\odot2},\mathbf y\) are independent. All eight weights (3) are nonzero.

For each weight-three child variable \(z_j\) there are precisely four constraints:
\[
           L(z_j)=L(xz_j)=0,\qquad
           L(x^2z_j)=d_j,\quad L(yz_j)=e_j .
\tag{8}
\]
The four coefficient rows in (8) are the independent vectors just established, multiplied coordinatewise by the nonzero weights (3). Hence the linear map onto these four moments is surjective and there is a solution over the coefficient field (real closed for (6), rational if the given data are rational in (7)). No further product of two weight-three variables is paid, since its weight is already six.

For a child variable of weight four use \(X_u=(f_u/a)x^4\), and for one of weight five use \(X_u=(g_u/a)x^5\). These pay all their lower and top moments by (4). This exhausts weighted monomials of degree at most five: apart from the pure \(x\) powers, the \(y\) moments, and (8), a higher-weight variable can occur only linearly, with at most one \(x\) factor for weight four and none for weight five. Thus (3), (6) or (7), and (8) give the desired signed atomic moment functional. The preceding atomic-realization theorem supplies an explicit RK correction matrix using these eight nonzero weights and inactive predecessor stages, killing all longer chains as well. Common-diagonal shifts are covered by the same earlier construction.

This proves (2) over any real closed field. The rank-one and \(\Delta=0\) constructions work over characteristic-zero fields whenever their data do, without any square-root requirement. No sharp assertion is made here when the bush target \(a\) is zero.

## 2. The previously excluded grade-five singular block

At grade five, retain the earlier notation \(a=L(x^4)\ne0,\ b=L(x^2y),\ c=L(y^2)\). If \(ac-b^2=0\), the complementary-grade ranks sum to five, not six. Take five nodes \(x=i,\ 0\le i\le4\), fourth-difference weights \(a(-1)^{4-i}\binom4i/4!\), and \(y=(b/a)x^2\). Weight-three child variables have the form \(X_u=(L(xX_u)/a)x^3\) and weight-four child variables \(X_u=(L(X_u)/a)x^4\). Every moment is then as required, because \(c=b^2/a\). Thus when the bush target is nonzero the adaptive grade-five answer is exactly \(4+\operatorname{rank}\begin{pmatrix}a&b\\b&c\end{pmatrix}\), i.e. five in the singular case and six otherwise over a real closed field. The nonsingular case is the previously proved one.

## 3. Exact replay

Run `node verify-grade6.js` in this supplement directory. The script verifies the SHA256 of the already sealed parent `../verify.js`, reuses its exact rational and quadratic-algebra routines, integer profile inverse, and actual RK stage recursion, and prints the included expected JSON receipt. Twelve grade-six cases passed all 492 raw and longer-chain coordinates: six cases with nonzero Δ covering both signs and both signs of a, three rank-two singular-Δ cases, and three rank-one cases. The eight-node cases passed 198 auxiliary exact checks, including the power moments, orthogonality, both signs of (5), and nonzero weights; their four-row solve minors are recorded. Three singular grade-five cases passed all 63 coordinates. Square roots are represented in the exact formal quadratic algebra with positive rational radicand, so no numerical solver or approximate equality is needed.
