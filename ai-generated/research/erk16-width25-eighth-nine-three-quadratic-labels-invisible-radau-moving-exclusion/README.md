# The silent-origin moving live grid is impossible in the paired invisible ERK16 chart

**Theorem.** Let a real strictly explicit 25-stage tableau satisfy ordinary rooted order sixteen. Use rooted grade equal to size minus one. Assume \(f_8=9\), zero first reflected seed, \(\dim L_6=7\), and three numerical labels on the actual reverse quadratic seed. Suppose \(\mathbf b\odot\mathbf q\ne0\) and \(\mathbf b\odot F_4=U\), the three-fibre signed reverse seed span, with \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), \(\mathbf c=A\mathbf1\). In the paired moving-grid remainder of the [fixed-grid theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fixed-grid-exclusion/README.md), there cannot be nine distinct nonzero live nonseed labels and a silent literal origin. The alternative with ten distinct live nonseed labels including both endpoints is not addressed here.

There are six live true seed sites in three pairs, nine singleton \(G\)-sites supporting the actual silent \(\mathbf g\), and nine distinct live nonseed labels, all nonzero. The only additional physical site is the silent literal origin. The live rule includes the literal terminal at unit and has eight other labels, called proper here (nonzero and nonunit, not necessarily interior). Its ordinary pooled quadrature is exact through degree fifteen because the paired seed contributions cancel at each clock. The actual \(\mathbf g\) agrees on \(G\) with a nonzero polynomial \(R\) of degree at most four, by the original nine-label weighted Vandermonde argument. It is disjoint from the physical forward quadratic fibres, whose literal indicators are in \(F_4\). All original true seed pairs agree through \(E_{11}\).

## 1. The actual slope at three proper live receivers

Let \(a,b,c\) be the first three proper live nonseed clocks in physical order and \(C=\operatorname{diag}(\mathbf c)\). Denote the monic nodal polynomial on the nine nonzero live nonseed labels by \(\Pi_9\). For a pure grade-seven column, the ordinary live moments through degree eight vanish: the true seed pair contributions cancel. Vandermonde gives a zero read at every such live site. For a pure grade-eight column the moments vanish through degree seven; thus its actual nonseed live row is a scalar multiple of \(1/(b_i\Pi_9'(c_i))\). The row is unique up to scale by interpolation on nine distinct sites. For a grade-nine pure column the analogous nullspace through degree six is that row multiplied by an affine polynomial in the clocks.

The genuine terminal cardinal pure part is \(\mathbf f_t=\mathbf e_t-b_t XL_8'(\mathbf c)\), with the scalar polynomial understood as \(x\mapsto xL_8'(x)\), and \(L_8\) the shifted Legendre polynomial. At proper nonseed nodes its read cannot be zero everywhere, since \(b_t\ne0\) and the eight proper nonzero nodes cannot all be roots of \(L_8'\) of degree seven. Hence the grade-eight row is nonzero there and every proper live label satisfies \(L_8'(x)\ne0\). The barycentric ratios on those proper sites equal the ratios of \(\beta(x)=xL_8'(x)\).

For a scalar polynomial \(J\) with factor \(X\), use the original input \(J(C)(R(\mathbf c)-\mathbf g)\), clearing its values on the physical forward quadratic fibres by their literal pure indicators. This kills the origin, \(G\) and the true seed sites; prior proper live sites are killed if their clocks are roots of \(J\). Its stopped integral at a physical receiver is the read of a genuine pure column of grade at most \(\deg J+5\), from the paid forward primitive and the actual advances of the corrections. Put \(I_J(x)=\int_0^x J(X)R(X)\,dX\).

At \(a\) use \(X,X^2\), and at \(b\) use \(X(X-a)\); all three stopped integrals vanish by the grade-seven bound. At all three proper sites use \(J_3=X(X-a)(X-b)\); the three integrals divided by \(\beta\) agree by the grade-eight row. These give five rows of homogeneous scalar moments on the coefficients of \(R\). A sixth row comes from \(J_4=X(X-a)(X-b)(X-c)\), again stopped at all three; the grade-nine result gives that the three ratios \(I_{J_4}(x)/\beta(x)\) are affine on \(a,b,c\).

Clear the nonzero \(\beta\) denominators. Let the first three rows in order be the three zero stops, then the two grade-eight comparisons with \(a\), and finally the grade-nine collinearity row. Let \(B_0(a,b,c)\) be the determinant of rows 1 to 5, and \(B_1\) the determinant of rows 1 to 4 and 6. All necessary row equations concern original physical receivers. Since \(R\ne0\), both determinants vanish at an actual ordered triple.

## 2. The moving grid and exact determinant factors

By the scalar rule through degree fifteen, the proper nodal polynomial \(T_8\) of degree eight is orthogonal for \( (1-X)dX\) to degree at most six: the full nonseed nodal polynomial is \((X-1)T_8(X)\). Write \(F=J_7\), \(G=J_8\) for shifted Jacobi polynomials of respective degrees seven and eight for weight \(1-X\). Then \(T_8\) is proportional to \(G+\theta F\). Adjacent orthogonal polynomials have no common root; the exact prime check also gives this directly for \(F,G\). Thus \(F(a)\ne0\) for an actual \(a\). In particular the entire proper grid is a uniquely determined polynomial from \(a\), namely a scalar multiple of \(F(a)G(X)-G(a)F(X)\).

The arithmetic replay computes the two determinants over the rationals in the independent variables \(a,b,c\), clearing only known nonzero factors. Define
\[
 D_0=\frac{B_0}{a^8 b^3 c(a-b)^3(a-c)(b-c)L'_8(a)},\qquad
 D_1=\frac{B_1}{a^8 b^4 c(a-b)^4(a-c)(b-c)} .
\]
These are exact polynomial divisions, not numerical simplifications. Their respective individual degrees in \(a,b,c\) are \((12,9,5)\) and \((19,16,6)\); the maximum sums of the \(b,c\)-exponents are 13 and 21. No removed factor vanishes at an actual triple: the clocks are distinct, nonzero and nonunit, and the first section gave \(L'_8(a)\ne0\).

For independent variables \(a,b,c\), put
\[
 \begin{aligned}
 Q_a(X)&=\frac{F(a)G(X)-G(a)F(X)}{X-a},\\
 T(a,b,c)&=\frac{Q_a(c)-Q_a(b)}{c-b},\\
 E_i(a,b)&=\operatorname{Res}_c(D_i(a,b,c),T(a,b,c)),\\
 O_i(a)&=\operatorname{Res}_b(E_i(a,b),Q_a(b)),\qquad i=0,1 .
 \end{aligned}
 \tag{3}
\]
The displayed divisions in \(Q_a,T\) are exact polynomial identities. If \(b\) is an actual proper site different from \(a\), it is a root of \(Q_a\); at that value \(T\) has precisely the six other proper labels \(c\ne a,b\) as roots. Therefore a real actual triple forces \(O_0(a)=O_1(a)=0\).

## 3. Degree control and the exact common nuisance factors

We give the characteristic-zero degree and multiplicity arguments so that the prime computation does not lose roots at infinity or rely on spurious bad reductions. Write \(m_i=\deg_c D_i\) and \(n_i=\deg_b E_i\). For fixed generic \(a\), the leading coefficient of \(T\) as a polynomial in \(c\) is a nonzero constant times \(F(a)\). As \(b\) tends to infinity its six roots are \(O(b)\): after dividing by \(b^6\) and scaling \(c=bz\), the polynomial tends to a nonzero multiple of \((z^7-1)/(z-1)\), of full degree. Thus the degree bound for \(E_i\) in \(b\) is six times the maximum joint \(b,c\) degree of \(D_i\), giving \(n_i\le78,126\). The modular replay gives exactly these degrees, with the \(c\)-degrees and the elimination degrees of \(T,Q_a\) preserved. Thus \(n_i=78,126\) in characteristic zero, \(m_i=5,6\).

For generic \(a\) the iterated resultant formula gives, up to a nonzero constant sign or scale,
\[
          O_i(a)=F(a)^{\,n_i+7m_i}
                 \prod_{(b,c)}D_i(a,b,c) ,
 \tag{4}
\]
where the product is over the 42 ordered distinct roots of \(Q_a\). As \(a\) tends to infinity, \(G(a)/F(a)\) grows linearly. The family \(G(X)-[G(a)/F(a)]F(X)\), after division by its large parameter, tends on bounded \(X\) to the degree-seven \(F(X)\), whose roots are simple. Seven roots remain bounded near these distinct roots, and the eighth is precisely the prescribed divergent root \(a\). Hence all \(b,c\) in (4) remain bounded. With the exact individual \(a\)-degrees \(12,19\), (4) gives
\[
               \deg O_i\le 7(n_i+7m_i)+42\deg_a D_i
                            \in\{1295,1974\}.
\]
Both bounds are attained modulo 103 as checked below, so these too are exact degrees and are preserved.

We next verify the common factors in characteristic zero.

* At a simple root \(a_0\) of \(F\), \(G(a_0)\ne0\). The parameter \(G(a)/F(a)\) has a simple pole. Seven roots of the full grid polynomial stay bounded near the distinct roots of \(F\), including the prescribed root \(a\) near \(a_0\). There is exactly one other root tending to infinity, with a simple pole: this follows by reversing the polynomial at infinity, where the constant term vanishes to order one and the coefficient of reciprocal coordinate is nonzero at \(a_0\). The six finite roots of \(Q_a\) and its one diverging root remain distinct nearby. In (4), exactly six ordered pairs have the divergent root as \(b\), and six as \(c\). Their total pole order is bounded by \(6(\deg_b D_i+\deg_c D_i)\). Thus each \(F\)-root is a zero of \(O_i\) of order at least \(n_i+7m_i-6(\deg_bD_i+\deg_cD_i)\), respectively 29 and 36. In particular \(F^{29}\) divides both.
* At a root \(a_0\) of \(L_8'\), \(F(a_0)\ne0\) (checked by the preserved-degree modular gcd). The proper nodal polynomial is a multiple of \(XL'_8\) at that parameter: it is in the span of \(F,G\) by the orthogonality of \(L'_8\) for weight \(X(1-X)\), and the root \(a_0\) determines the parameter. Its eight roots (zero plus seven interior roots) are simple. The six other nonzero proper roots are locally analytic and distinct; take their 30 ordered pairs \(b,c\). On these pairs all three factors \(\beta(a),\beta(b),\beta(c)\) vanish to at least first order. The two rank-one rows in \(B_0\) each vanish to first order, and the only removed zero divisor at this specialization is the simple \(L'_8(a)\), so \(D_0\) vanishes to at least first order on each such pair. For \(B_1\), the rank-one row vanishes to first order and the affine row, with its two \(\beta\)-factors in every term, to second order; its removed divisor is nonzero there. Thus \(O_0\) has order at least 30 and \(O_1\) order at least 90 at each such root. In particular \((L'_8)^{30}\) divides both.

These arguments concern local analytic roots of simple polynomials, allowing complex \(a\) as auxiliary parameter. The only admissibility requirements on an actual tableau are the distinct proper clocks and \(F(a)L'_8(a)\ne0\) verified above; no numerical ordering is assumed.

## 4. Exact saturated modular computation

The replay performs the two minor divisions over the rationals and checks their stated degrees. It then reduces at prime 103, computes the two nested resultants in (3), checks the total degrees 1295 and 1974 and the intermediate \(b\)-degrees 78 and 126, and gives the **monic modular gcd exactly**
\[
                            \operatorname{monic}\bigl(F^{29}(L'_8)^{30}\bigr)
                           \qquad(\text{degree }413).
\]
All coefficients used in the rational polynomials have 103-unit denominators. Their elimination degrees are preserved; in particular \(T,Q_a\) have respective degrees six and seven in the eliminated variables. The two exact outer degree bounds just proved are sharp at the reduction. Thus the nested characteristic-zero resultants have the stated reductions. Leading coefficients of \(F,L_8'\) are 103-units, so one can divide the known characteristic-zero nuisance factor \(F^{29}(L_8')^{30}\) over the coefficient ring localized at 103. The two resulting degrees are preserved and the reduced gcd is one. Their characteristic-zero resultant is therefore nonzero. Equivalently the exact common factors of \(O_0,O_1\) have precisely the above nuisance multiplicities (up to scale), with no other common root.

An actual proper receiver \(a\) is not a root of either nuisance factor, and (3) would force it to be a common root of \(O_0,O_1\), a contradiction. This excludes the silent-origin one-parameter moving live grid. The both-endpoint moving grid is separate.
