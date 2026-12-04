# A finite proper-pair reduction for the both-endpoint moving grid

Use the final paired invisible fourth-grade ERK16 width-25 chart of the [fixed-grid exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fixed-grid-exclusion/README.md), with both-endpoint moving live rule. There are six live true seed sites in three physical pairs, nine physically singleton silent \(G\)-sites with actual \(\mathbf g\), and ten distinct live nonseed labels including the literal endpoints. The ghost model is \(g_i=R(c_i)\) on \(G\), \(\deg R\le4,\ R\ne0\). This fills all 25 positions. Let \(a,b,c\) be the first three physical proper live nonseed clocks (nonzero and nonunit). **Claim.** The actual ordered pair \((a,b)\) belongs to an explicit finite complex algebraic set of at most 28,188 points, and determines the entire numerical live grid. This is a finite reduction, not an exclusion of the residual chart.

## 1. Two homogeneous minors from the first three real physical receivers

Write \(L=L_8\) for shifted Legendre degree eight, \(F=L'_8\), \(\beta(x)=xF(x)\). On the nine nonzero live nonseed sites, pure grade-seven reads vanish individually by scalar moments through eight; grade-eight reads equal the nonzero barycentric row times a constant, and grade-nine reads equal that row times an affine polynomial of the clocks. In each case the ordinary moment claims use zero origin read and actual cancellation of the true seed pairs (their profiles agree through \(E_{11}\)). The literal terminal pure cardinal supplies the grade-eight row ratios \(\beta(x)\) at proper sites: it reads \(-b_t xF(x)\) there, and this cannot vanish on all eight proper labels. Consequently every actual proper label has \(F(x)\ne0\).

For a mask \(J\) with factor \(X\), use the actual input \(J(C)(R(\mathbf c)-\mathbf g)\), clearing the \(Q\)-entries by the actual \(F_4\) quadratic indicators. It vanishes on all \(G\) and at the literal origin. At a physical proper live receiver it has zero advance when its preceding proper live clock values have been included as mask factors. The resulting stopped integral \(I_J(x)=\int_0^x J(X)R(X)dX\) is a read of the same true pure column at those stopped sites, of grade at most \(\deg J+5\).

The first three equations use masks \(X,X^2\) at \(a\) and \(X(X-a)\) at \(b\), giving zero. The next two come from mask \(X(X-a)(X-b)\) stopped at \(a,b,c\), giving equal \(I_J/\beta\) by the grade-eight read law. The sixth uses mask \(X(X-a)(X-b)(X-c)\) stopped at the same three, giving affine \(I_J/\beta\) by the grade-nine law. Clear their \(\beta\) denominators. Define \(B_0(a,b,c)\) and \(B_1(a,b,c)\) to be the determinants on the coefficients of degree-at-most-four \(R\), with rows 1–5 and rows 1–4,6 respectively. At an actual triple both vanish since \(R\ne0\). The exact rational minor calculation verifies the following polynomial divisions:
\[
 D_0=\frac{B_0}{a^8b^3c(a-b)^3(a-c)(b-c)F(a)},\qquad
 D_1=\frac{B_1}{a^8b^4c(a-b)^4(a-c)(b-c)} .
 \tag{1}
\]
Every removed factor is nonzero at actual moving proper labels. Their degrees in \(c\) are five and six; their maximum sums of exponents in \(a,b\) are 17 and 31, respectively.

## 2. The remaining grid polynomial is fixed by \(a,b\)

The degree-eight proper nodal polynomial is orthogonal for \(X(1-X)dX\) through degree five, by the exact degree-fifteen scalar rule with endpoints. This three-dimensional polynomial space is spanned by \(L,F,XF\), by integration by parts against the Legendre polynomial, and these three members are independent. Independence follows from coprimality of \(L,F\) and their degrees. Since no actual proper label has \(F=0\), the grid polynomial is proportional to \(L+(u+vX)F\) with coefficient of \(L\) nonzero. Its two actual roots \(a,b\) determine \(u,v\) uniquely: the coefficient matrix has determinant \((b-a)F(a)F(b)\ne0\). In scale-free form the other six proper labels have polynomial
\[
 H(a,b,X)=
 \frac{(b-a)F(a)F(b)L(X)
  -\big((b-X)L(a)F(b)+(X-a)L(b)F(a)\big)F(X)}
 {(b-a)(X-a)(X-b)} .
 \tag{2}
\]
All three displayed divisions are exact over the rational polynomial ring. The scalar leading coefficient in \(X\) is \(F(a)F(b)\) times the leading coefficient of \(L+(u+vX)F\), so is nonzero on every actual pair, as that proper nodal polynomial has degree eight. Thus \(H\) has six distinct actual roots, including \(c\); neither \(a\) nor \(b\) is a root of the remaining polynomial on the physical chart.

Take \(E_i(a,b)=\operatorname{Res}_c(D_i(a,b,c),H(a,b,c))\). If the tableau exists, the actual pair is a common zero. We will show the stronger coprimality of the exact bivariate polynomials \(E_0\) and \(E_1/(F(a)^6F(b)^6)\).

## 3. Sharp characteristic-zero degree bounds and safe division

For total degree, let \(a=tA,b=tB\) tend to infinity with fixed generic distinct nonzero slopes \(A,B\). The function \(-L(X)/F(X)\) has expansion \(-X/8+1/16+O(X^{-1})\) at infinity: this follows from the leading term of the even shifted polynomial in \(X-1/2\) and its derivative. The two interpolation equations give \(v=-1/8+O(t^{-2})\) and \(u=1/16+O(t^{-1})\). Consequently the normalized degree-eight grid polynomial tends to
\[
                              L(X)-(X-1/2)F(X)/8.
\]
It has precisely degree six: the degree-eight term and degree-seven term cancel, and the nonzero coefficient of \((X-1/2)^6\) in \(L\) is multiplied by \(1-6/8\). It is still orthogonal for \(X(1-X)dX\) through degree five, as the limit of the preceding space. It is thus proportional to the ordinary degree-six orthogonal polynomial for this positive weight, whose roots are simple. The six roots of \(H(tA,tB,\cdot)\) stay bounded near those roots; the two already prescribed roots \(a,b\) diverge. The leading coefficient of \(H\) grows at most as \(t^{12}\): it is \(F(a)F(b)\) times the leading coefficient of the normalized grid, which is \(O(t^{-2})\) because \(1+8v=O(t^{-2})\). The root-product formula for the resultants and the joint \((a,b)\)-degrees of \(D_i\) now give
\[
                       \deg E_0\le12\cdot5+6\cdot17=162,\qquad
                       \deg E_1\le12\cdot6+6\cdot31=258.
\]
The generic scaling suffices for polynomial total-degree bounds. The modular replay attains both bounds, so the total degrees are preserved.

The factor \(F(a)^6F(b)^6\) actually divides \(E_1\) in characteristic zero. At a simple root of \(F(a)\), hold \(b\) generic, finite and distinct from \(a\), with \(F(b)\ne0\). Expression (2) specializes, up to a nonzero scalar, to \(F(X)/(X-a)\), with six distinct simple roots. They vary analytically nearby and at each such root \(c\) both \(\beta(a)\) and \(\beta(c)\) vanish. The affine row of \(B_1\) is
\[
 (b-a)\beta(a)\beta(b)I_{J_4}(c)
 -(c-a)\beta(a)\beta(c)I_{J_4}(b)
 +(c-b)\beta(b)\beta(c)I_{J_4}(a),
\]
so every term has at least a first-order zero. The divisor removed in \(D_1\) is nonzero on these six branches (all critical roots are nonzero and distinct, and \(b\) was generic). Hence the resultant has order at least six along each \(F(a)\)-root. The symmetric \(F(b)\)-argument uses \(\beta(b),\beta(c)\) instead and gives the other sixth power. No other factor is removed from either resultant. The leading coefficients of \(F\) are 103-units, so this exact division is permitted also in the ring localized at 103; the reduced quotient has the expected total degree \(258-84=174\).

## 4. Modular coprimality and Bézout

The replay computes the determinant divisions (1) over the rationals, checks the stated degrees, and computes the two inner resultants after reduction at 103; the eliminated-variable degrees five, six and six are preserved. It verifies \(E_0\) has total degree 162, \(E_1\) total degree 258, and the exact modular quotient after division by \(F(a)^6F(b)^6\) has degree 174 and gcd one with \(E_0\). The two total degrees and the quotient degree are therefore preserved from characteristic zero. Any common nonconstant factor of the two characteristic-zero polynomials could be made 103-primitive and then would preserve its positive total degree under reduction (degrees add in a product, and the product degrees are preserved). This contradicts the modular gcd. Hence the two polynomials are coprime in characteristic zero, also over the algebraic closure.

Thus their common affine zero set is finite, with at most \(162\cdot174=28{,}188\) complex points by Bézout (counting distinct points is bounded by counting with multiplicity and ignoring points at infinity). Every actual ordered first pair belongs to it, and the original proper grid is uniquely determined by such a pair when its necessary nonzero conditions hold. This is a finite algebraic parameter reduction, not a list of admissible real methods or a proof of nonexistence.
