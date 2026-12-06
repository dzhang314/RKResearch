# Bounded-abscissa obstruction to chain-only conditioning

Status: mathematical proof and exact rational-function replay, independently peer audited. This is a separate strengthening of the minimal three- and four-stage conditioning counterexamples. Their unbounded abscissae are not necessary once there is one additional stage.

**Theorem.** There is a one-parameter family of exact order-four, five-stage explicit Runge–Kutta methods with all abscissae in \([0,1]\), positive output weights, and at most two nonzero earlier-stage coefficients in each row. All have the same stability polynomial as classical RK4. Their actual relative chain condition numbers converge to the theoretical minima, as do their absolute chain monomial factors, but the condition number of a paid nonlinear tree tends to infinity. Each tableau is a minimal realization of its entire B-series.

Five is the least possible stage count for this phenomenon at order four with abscissae in \([0,1]\), even if only the actual signed chain condition numbers are required to approach their minima. No such paid-tree divergence is possible at orders one through three with bounded abscissae and bounded signed paid chain condition numbers, regardless of the stage count.

## 1. A five-stage construction

Let \(m>24\). Put
\[
 A\coloneqq
 \begin{pmatrix}
 0&0&0&0&0\\
 \tfrac12&0&0&0&0\\
 \tfrac6m&\tfrac12-\tfrac6m&0&0&0\\
 0&-\dfrac{12}{m-12}&\dfrac{m}{m-12}&0&0\\
 \tfrac12-2m^2&2m^2&0&0&0
 \end{pmatrix},
 \qquad
 \mathbf b\coloneqq
 \begin{pmatrix}
 \tfrac16\\[1pt]\tfrac13-m^{-3}\\[1pt]\tfrac13\\[1pt]\tfrac16\\[1pt]m^{-3}
 \end{pmatrix}.
\tag{1}
\]
The last row has a large cancellation, yet the abscissae are
\[
 \mathbf c=(0,\tfrac12,\tfrac12,1,\tfrac12)^\top.
\tag{2}
\]
All output weights are positive, and each row has at most two earlier nonzeros. The output weights at abscissa \(1/2\) sum to \(2/3\), so the quadrature conditions through degree three follow from Simpson's rule.

The remaining four conditions are just as direct. We have
\[
 A\mathbf c=(0,0,\tfrac14-\tfrac3m,\tfrac12,m^2)^\top.
\tag{3}
\]
The weighted contribution of stages three and five to this vector sums to \(1/12\); stage four contributes \(1/12\) as well. Hence
\[
 \mathbf b^\top\! A\mathbf c=\frac16,\qquad
 \mathbf b^\top\! CA\mathbf c=\frac18 .
\]
Every nonzero column used in \(A\) has abscissa either zero or \(1/2\), so \(A\mathbf c^{\odot2}=\tfrac12 A\mathbf c\). It follows that
\[
 \mathbf b^\top\! A\mathbf c^{\odot2}=\frac1{12}.
\]
Finally the only nonzero chain with three edges goes through stages \(4,3,2,1\); its elementary weight is
\[
 \mathbf b^\top\! A^2\mathbf c
   =\frac16\frac{m}{m-12}
                   \left(\frac14-\frac3m\right)=\frac1{24}.
\]
These and the four quadrature equations give all eight conditions through order four. There is no chain with four edges, so the next chain condition fails. This also proves that the stability polynomial equals the fourth-degree truncated exponential for every \(m\).

The tableau has no indistinguishable or unobservable stage. Indeed the two Butcher weight vectors \(\mathbf c\) and \(A\mathbf c\) distinguish all five stages, since the three values of \(A\mathbf c\) at abscissa \(1/2\) are distinct. The vector space spanned by all Butcher weight vectors is a unital algebra under entrywise multiplication (rooted sum of trees). Polynomial interpolation in these two vectors therefore supplies all five coordinate indicators. Explicitly, \((2c-1)(c-1)\) and \(c(2c-1)\) give the first and fourth indicators; \(4c(1-c)\) multiplied by the three Lagrange polynomials in \(A\mathbf c\) gives the remaining three.

Represent the indicators as formal linear combinations of trees. The elementary weights obtained by taking rooted sums of two of these combinations give the diagonal pairing matrix \(\operatorname{diag}(\mathbf b)\), of rank five. For any tableau with the same full B-series, the same matrix factors through its stage space and hence has rank no greater than its stage count. Thus (1) is a minimal realization of its own complete B-series.

## 2. The chain norms converge while a nonlinear derivative diverges

For the \(n\)-vertex chain and a tree \(t\), respectively, let
\[
 \begin{split}
 f_n&\coloneqq\mathbf b^\top\! A^{n-1}\mathbf1,\\
 \kappa_n&\coloneqq n!\left(\sum_i|b_i\partial_{b_i}f_n|
                       +\sum_{i>j}|a_{ij}\partial_{a_{ij}}f_n|\right),\\
 \chi_n&\coloneqq n!|\mathbf b|^\top |A|^{n-1}\mathbf1,\\
 \kappa_t&\coloneqq t!\left(\sum_i|b_i\partial_{b_i}w_t|
                       +\sum_{i>j}|a_{ij}\partial_{a_{ij}}w_t|\right),
           \qquad w_t=\mathbf b^\top\Phi_t(A).
 \end{split}
\tag{4}
\]
Absolute values of matrices and vectors are entrywise. The chain expressions are necessarily at least \(n\) and one, respectively, when the chain has its exact elementary weight. These lower bounds follow from Euler homogeneity and the triangle inequality.

For (1), the exact chain excesses are
\[
 \begin{array}{c|c|c}
 n&\kappa_n-n&\chi_n-1\\ \hline
 1&0&0\\
 2&\dfrac8{m-12}+\dfrac8m-\dfrac2{m^3}
       &\dfrac8{m-12}+\dfrac8m-\dfrac2{m^3}\\[4pt]
 3&\dfrac{12}{m-12}&\dfrac{12}{m-12}\\[4pt]
 4&0&0
 \end{array}
\tag{5}
\]
Here is the sign calculation. For \(n=2\) the output derivatives \(b_ic_i\) are nonnegative; the only negative stage derivatives \(b_i a_{ij}\) occur at \(a_{42},a_{51}\). Their negative mass multiplied by four gives the second row of (5), also the absolute chain excess. For \(n=3\) every output derivative is nonnegative by (3). The relative stage derivative is
\[
          a_{ij}(b_i c_j+(\mathbf b^\top\! A)_i).
\]
The potentially negative coefficient of the positive \(a_{21}\) is in fact positive, because
\((\mathbf b^\top\! A)_2=\tfrac16(2-m/(m-12))>0\).
The coefficient of \(a_{51}\) is zero. The only negative relative derivative is \(b_4 a_{42}/2\), giving excess \(|a_{42}|\). There is also just one negative path monomial, of value \(b_4 a_{42}/2\), at this grade. At grade four the sole path monomial is positive; grade one has positive output weights.

Now consider the tree with elementary weight
\[
                    w_t=\mathbf b^\top C A\mathbf c ,
                     \qquad t!=8 .
\tag{6}
\]
It is the rooted tree with one leaf and a two-vertex chain attached to its root. The dependence of this weight on the final row coefficient \(a_{52}\) includes two effects: the derivative of \(c_5\) and the derivative of \((A\mathbf c)_5\). As the fifth stage has no successors, there are no other contributions. The single normalized relative derivative is
\[
 \begin{split}
 8a_{52}\partial_{a_{52}}w_t
   &=8b_5a_{52}\big((A\mathbf c)_5+c_5c_2\big)\\
   &=16m+\frac4m .
 \end{split}
\tag{7}
\]
Thus \(\kappa_t\ge16m+4/m\), while (5) tends to zero. The large cancellation in the fifth row keeps \(c_5\) bounded but not its derivative with respect to a relative perturbation of \(a_{52}\). The same row has large \(A\mathbf c\), and their product multiplies these two effects. Single-path chain sums do not register the resulting quadratic amplification.

This separates the nonlinear conditioning from linear stability and chain conditioning even in the bounded-abscissa, positive-output, row-sparse setting. The coefficients of \(A\), not the abscissae, become unbounded. There is no assertion here about a specific realized floating-point error.

## 3. Minimal possible order and stage count for the bounded-clock example

First suppose an explicit tableau of order at most three has \(|c_i|\le B\). The only possible paid nonchain tree is the three-vertex bush, whose condition number is bounded by
\[
 \begin{split}
 3\sum_i |b_i|\left(c_i^2+
             2|c_i|\sum_j|a_{ij}|\right)
 &\le 3B^2\kappa_1+3B\kappa_2.
 \end{split}
\tag{8}
\]
Here \(\kappa_1=\sum|b_i|\) and
\(\kappa_2=2\big(\sum|b_ic_i|+\sum|b_i a_{ij}|\big)\).
Consequently order four is the first possible paid nonlinear obstruction with bounded clocks and bounded chain condition numbers.

Now consider any sequence of exact order-four, four-stage explicit tableaux with \(0\le c_i\le B\), and \(\kappa_n\to n\) for \(1\le n\le4\). We show that all tableau coefficients are bounded along the sequence; hence all elementary-weight relative derivatives of any fixed tree are bounded.

The chain with three edges gives
\[
     b_4a_{43}a_{32}x=\frac1{24},\qquad x=c_2=a_{21}>0.
\tag{9}
\]
All relative derivatives of order-three \(f_3\) sum to \(3f_3=1/2\) by homogeneity. Their negative mass therefore tends to zero as \(\kappa_3\to3\). In particular the relative derivative with respect to \(a_{31}\) is
\[
          a_{31}b_4a_{43}=\frac{a_{31}}{24a_{32}x}.
\tag{10}
\]
If \(a_{32}\) were unbounded on a subsequence, then
\(a_{31}/a_{32}=(c_3-a_{32})/a_{32}\to-1\), since \(c_3\) is bounded. But (10) would then be eventually at most \(-1/(48B)\), a contradiction. Thus the entire third row is bounded.

Equation (9) now bounds \(|b_4a_{43}|\) away from zero because \(a_{32}\) and \(x\) are bounded. The negative mass of the \(f_2\) derivatives tends to zero as \(\kappa_2\to2\). In particular \(b_4a_{43}\) must eventually be positive and bounded below; any negative terms \(b_4a_{4j}\) tend to zero. Hence
\[
                     b_4 c_4=\sum_{j<4}b_4a_{4j}
\]
is bounded below by a strictly positive constant. Since \(0\le c_4\le B\), \(b_4\) is bounded below by a positive constant. The bound on \(\kappa_2\) bounds every \(|b_4a_{4j}|\), so every coefficient in the fourth row is bounded. The first two rows are bounded directly, and the output weights are bounded by \(\kappa_1\).

All fixed-tree relative derivatives are polynomial functions of the tableau coefficients. They cannot diverge on a bounded family. No exact order-four explicit method has fewer than four stages by the chain condition. Therefore the five-stage examples (1) give the least stage count for the claimed bounded-clock obstruction, even requiring only the signed chain condition numbers to approach their minima rather than both signed and absolute measures.

## 4. A general minimum-chain compactness obstruction

There is also a simple all-stage statement if the absolute chain monomial factors are included. It uses only chain equations, without other order conditions.

Let \((A,\mathbf b)\) be a sequence of \(s\)-stage explicit tableaux satisfying
\(\mathbf b^\top\! A^{n-1}\mathbf1=1/n!\) for \(1\le n\le s\), with \(\max_i|c_i|\) bounded and \(\chi_n\to1\) for all these grades. Then the tableau coefficients are bounded.

To prove this, the unique maximal chain gives
\(b_s\prod_{i=2}^s a_{i,i-1}=1/s!\).
Set
\[
           P_i\coloneqq\prod_{j=2}^i a_{j,j-1},\qquad
           \xi_i\coloneqq\frac{1}{s!P_i},
\tag{11}
\]
with \(P_1=1\); all these factors are nonzero. For each \(i\ge2\), the products \(\xi_i a_{ij}\), \(j<i\), are path monomials in the chain of grade \(n=s-i+2\), obtained by taking every adjacent edge from stage \(s\) to \(i\) and then the edge to \(j\). The sum of negative magnitudes of **all** path monomials in that grade is
\[
                        \frac{\chi_n-1}{2n!}\longrightarrow0.
\tag{12}
\]
Inductively suppose \(|P_{i-1}|\) is bounded above. Its adjacent product
\(\xi_i a_{i,i-1}=1/(s!P_{i-1})\) is then bounded away from zero in magnitude. By (12) it is eventually positive, bounded below by a positive constant. Subtracting the vanishing negative mass from the sum of the row-\(i\) path monomials shows that \(\xi_i c_i\) is bounded below by a positive constant as well. The boundedness of \(c_i\) implies that \(|\xi_i|\) is bounded below, so \(|P_i|\) is bounded above. Since each \(|\xi_i a_{ij}|\) is bounded by \(\chi_n/n!\), all entries of row \(i\) are bounded. This completes the induction from \(P_1=1\). The output weights are bounded by \(\chi_1\).

This general result explains why the unbounded-clock examples at minimum stage count do not immediately transfer to bounded clocks. The hypothesis is that the chain fills the whole stage count; extra stages, as in (1), remove the unique-path constraint for every stage.
