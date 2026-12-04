# A true-origin six-contrast monochromatic fit is impossible

**Theorem.** The real 25-stage order-sixteen [monochromatic high-label chart](../erk16-many-seed-monochrome-fifteen-effective-fit/README.md) cannot have six effective contrast labels with \(Q(1)\ne0\). Together with the [five-label exclusion](../erk16-many-seed-monochrome-five-quartic/README.md) and [six-label endpoint-root exclusion](../erk16-many-seed-monochrome-six-root-one/README.md), this closes the original monochromatic high-label gate. It does not close the small-label gates.

## 1. The original origin supplies a known hull root

By the [actual mask and quartic proof](../erk16-many-seed-monochrome-exact-quartic/README.md), \(Q\) is exactly quartic. At six numerical contrasts, the original census is saturated: there are fifteen singleton seed sites, \(h+|M|=3\) other designated sites, six physical contrasts at distinct clocks and the terminal. The literal origin is not one of the blind nonendpoint sites. If it were a seed, its genuine \(Q_0\)-lift would force \(Q(1)=0\), and if it were in \(M\), the extra clock would be \(\eta=1\), again forcing \(Q(1)=0\). Thus under the stated guard the literal origin is a true contrast at \(1\), and all other true contrast clocks differ from \(1\).

Let \(u\) be the first nonorigin contrast clock, \(a\) the latest contrast clock, and \(b\) the latest distinct clock preceding \(a\). They are three distinct nonzero roots of the monic hull \(Z'_5\) of the five nonorigin contrasts. In particular \(a,b,u\) count original physical sites, and \(Q(b)\ne0\) because \(b\)'s site has nonzero effective contrast \(y_i b_iQ(y_i)\). Put \(d=1-u\ne0\). The [original scalar and mask payments](../erk16-many-seed-monochrome-exact-quartic/README.md) give
\[
\begin{aligned}
 I_{0,a}(YQ)&=I_{0,a}(Y^2Q)=I_{0,b}\bigl(Y(Y-a)Q\bigr)=0,\\
 I_{u,1}\bigl((1-Y)Q\bigr)&=I_{u,1}\bigl(Y(1-Y)Q\bigr)=0,\\
 I_{0,1}\bigl(Y(1-Y)Z'_5 Q\, Y^j\bigr)&=0\qquad(0\le j\le4).
\end{aligned}
\tag{1}
\]
The last line inserts the literal origin's factor into the actual six-label hull: the multiplier \((Y-1)Z'_5Y^j\) has degree at most ten. The right stop at \(b\) uses only the mask \(Y-a\). No higher right port or second distinct forward clock is used.

## 2. Carry the first four stops into a Jacobi matrix

Use the two right moments to write the monic \(Q=M+\alpha U+\beta V\), with \(M,U,V\) exactly as in the [five-label packet](../erk16-many-seed-monochrome-five-quartic/README.md#1-scalar-conditions-earned-at-original-stages). The reflected left two moments give the same two linear equations on \(\alpha,\beta\). Use their determinant \(k\) and Cramer numerators \(\alpha^*,\beta^*\) from that packet. If \(k\ne0\), set \(Q^*=kM+\alpha^*U+\beta^*V\), so \(Q^*=kQ\) at a possible tableau.

For the weight \(Y(1-Y)\) on \([0,1]\) the last line of (1) is equivalent to \(Z'_5Q\) belonging to the span of \(J_5,\ldots,J_9\). This span is the kernel of the five low moments in degree at most nine: the rational Gram matrix for degrees at most four is positive definite, so it has rank five in characteristic zero. Divide those five monic Jacobi polynomials by
\[
                     H\coloneqq (Y-a)(Y-u)Q^*.
\tag{2}
\]
Keep the six pseudo-remainder coefficients for each. Since \(Z'_5Q\) is actually divisible by \(H\), the resulting six-by-five matrix has a nonzero kernel. Its six maximal minors vanish. Their common factor divides a power of \(k\) by exact division; stripping that common factor leaves six polynomials \(D_0,\ldots,D_5\), each of bidegree \((28,28)\) in \(a,d\). Indices are lexicographic on the five selected rows, beginning at zero.

**Use the actual second reverse stop.** In the same six-by-five matrix, select the four rows of indices \(2,3,4,5\). Their signed maximal minors, one for each omitted column, are the coefficients of a polynomial \(S\) in the Jacobi span. If these four rows have rank four, their kernel is a line and \(S\) is proportional to the actual \(Z'_5Q\); if their rank is smaller than four, all coefficients of \(S\) vanish. Either way \(H\mid S\) at the specialization and \(S(b)=0\). Pseudo-division of \(S\) by \(H\) therefore yields a cubic-or-lower quotient \(P\) with \(P(b)=0\): the remainder is zero and \(H(b)\ne0\) by the three distinct actual clocks and \(Q(b)\ne0\). The divided factors used to build \(S\) and \(P\) are all divisors of powers of \(k\), hence nonzero here.

The earned mask at \(b\) gives a second cubic
\[
         R(Y)\coloneqq I_{0,Y}\bigl(X(X-a)Q^*(X)\bigr)/
                                     \bigl(Y^2(Y-a)^2\bigr),\qquad R(b)=0 .
\tag{3}
\]
The displayed division is exact symbolically: \(Q^*\) already satisfies both right equations identically, and the primitive derivative vanishes at \(a\) and at zero. The removed factors are nonzero at \(b\). Thus \(B=\operatorname{Res}_Y(P,R)\), after removing only divisors of powers of \(k\), vanishes at \(a,d\).

## 3. One exact projection and a degree-preserving coprimality proof

Project \(D_3,D_4\) by their exact fixed-degree \(d\)-resultant \(T\), of degree \(1078\) in \(a\). At a possible solution both \(T(a)=0\) and the rational resultants
\[
             T_0(a)\coloneqq\operatorname{Res}_d(D_4,D_5),\qquad
             T_1(a)\coloneqq\operatorname{Res}_d(D_0,B)
\tag{4}
\]
vanish. A leading coefficient may drop at a particular \(a\) without affecting the common-root implication for these fixed-degree determinants.

Let \(S_6\) be the sextic in the five-label packet and let \(G\) be the monic normalization of \((a-1)^{64}(8a-5)^{16}S_6(a)^{16}\). Exact division gives \(G\mid T\); monic normalization of \(T/G\) has degree \(902\) and all its coefficients are \(103\)-integral.

We do not need to expand the other two large rational Sylvester determinants. Every input coefficient of (4) is \(103\)-integral, and all \(d\)-degrees of their inputs survive reduction. Their reductions are consequently the exact nominal determinants in characteristic \(103\), of degrees \(1060,5292\) in \(a\). Their joint gcd with the degree-preserved reduction of the monic \(T/G\) is one. Were an original common solution to have \((T/G)(a)=0\), the monic minimal polynomial of \(a\) over the rationals would divide all three. A monic factor of the \(103\)-integral monic \(T/G\) is \(103\)-integral by Gauss's lemma over the local ring, and division into each of the other \(103\)-integral polynomials preserves integral coefficients because that factor is monic. Its reduction is still nonconstant and would divide all three reductions, a contradiction. Therefore a possible \(a\) must satisfy \(G(a)=0\). This use of \(103\) proves a characteristic-zero obstruction without assuming any good reduction of an original method.

For each \(a=1,\ a=5/8,\ S_6(a)=0\), the first two stripped minors have the same exact \(d\)-factor as in the five-label packet: \((d-1)^8,\ (d-5/8)^4,\ (d-\Delta(a))^4\), respectively. The exact divisions are again by monic polynomials in \(d\) in the specified coefficient fields. Their quotient degrees \(20,24,24\) survive at the same \(103\)-images \(a=1,65,19\), and the two quotient polynomials are coprime at each image. With the degree-preserved Sylvester determinant this proves coprimality in each original coefficient field. Thus the only possible \(d\) values are \(1,5/8,\Delta(a)\), respectively, and each makes \(k=0\) exactly. The nonzero chart has no solution.

## 4. The singular chart

At \(k=0\), compatibility forces both Cramer numerators to vanish, independently of the Jacobi computation. The complete singular projection and \(d\)-fibres from the five-label packet apply verbatim up through those two linear constraints: \(a=1\) would require \(d=0\) or \(1\), contrary to \(u\ne1,0\). Each of the other two candidate clock families leaves one affine line for \(\alpha,\beta\). Work over its exact rational or degree-six field, now using the five beta-Jacobi columns of this packet and the monic divisor \((Y-a)(Y-u)Q\). The first two five-by-five minors on each affine line have exact gcd one. This is a new rank check for the six-contrast hull, not the four-column test from the five-contrast packet.

The standalone `python -B replay.py` check uses python-flint 0.9.0. It runs one large exact projection, both degree-preserving reduced projections, the three guarded generic fibres and both singular affine fibres. No end-to-end native Lean theorem is claimed.
