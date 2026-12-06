# Quasi-Gaussian mixtures and sharper positive-output sparse bounds

This supplements the [rational positive-mixture construction](../rk-positive-sparse-mixtures). The following estimates use the first omitted moments of sparse local quadratures, rather than full exact-flow stage profiles.

**Results.**
* For every \(k\ge2\), ERK, varying-diagonal DIRK and strict SDIRK with at most \(k\) strict predecessors per row and all coefficients nonnegative attain every exact ordinary order \(p\le2k+3\) over every real closed field. The coefficients may be chosen real algebraic.
* For \(k=2\) the order-seven constructions may be chosen rational, so this lower result holds over every ordered field in all three classes.
* For \(k=2\), an ERK with \(b_i\ge0\) and nonnegative abscissae has order at most seven. Thus the ceiling with all coefficients nonnegative is exactly seven, over every ordered field.
* For every \(k\ge3\), an ERK with \(b_i\ge0\) has order at most \(4k-2\) over an ordered field, with no sign restriction on its internal coefficients or abscissae. This improves the general upper \(4k\).

The general positive ceilings are not thereby settled. No assertion concerning sharpness for common-diagonal or varying-diagonal \(k=2\) above order seven is made.

## 1. The orthogonal-polynomial identities

Use \(I(f)=\int_0^1 f(X)\,dX\) as the algebraic moment functional, and write \(Y=X-\tfrac12\). Let \(G_j(Y)\) denote the monic orthogonal polynomials for the centered uniform moments, and
\[
     h_j\coloneqq I(G_j^2),\qquad \beta_j\coloneqq h_j/h_{j-1}
                  \quad(j\ge1).
\tag{1}
\]
The positive rational Gram matrices establish their orthogonality over any ordered field.

The symmetry \(Y\mapsto-Y\) and monicity give the recurrence
\[
              YG_j=G_{j+1}+\beta_jG_{j-1}\quad(j\ge1).
\tag{2}
\]
Indeed lower terms of degree at most \(j-2\) vanish by orthogonality, the \(G_j\) coefficient vanishes by parity, and the \(G_{j-1}\) coefficient follows from \(I(YG_jG_{j-1})=h_j\). The degree-zero case is \(YG_0=G_1\).

For the uniform moments the exact norms are
\[
 h_j=\frac1{(2j+1)\binom{2j}{j}^2},\qquad
 \beta_j=\frac{j^2}{4(4j^2-1)} .
\tag{3}
\]
For completeness, the unnormalized shifted Rodrigues polynomial is
\[
 L_j(X)=\frac1{j!}\frac{d^j}{dX^j}\bigl[X^j(X-1)^j\bigr].
\]
It has leading coefficient \(\binom{2j}{j}\), and integration by parts \(j\) times proves orthogonality to lower degrees. The same integration by parts gives
\[
 I(L_j^2)=\binom{2j}{j} I(X^j(1-X)^j)=1/(2j+1).
\]
The last beta integral is the rational factorial identity, so this is an algebraic proof over the prime field. Dividing by the leading coefficient and translating to \(Y\) gives (3). In particular \(\beta_j\) is strictly decreasing for \(j\ge1\).

## 2. A positive mixture of \(k\)-node quasi-Gaussian rules

On the real interval \((-1/2,1/2)\), consider the monic node polynomial
\[
                  P_\alpha(Y)\coloneqq G_k(Y)+\alpha G_{k-1}(Y).
\tag{4}
\]
The \(G_j\) have simple interlacing roots in the interior. This follows from positive orthogonality and the three-term recurrence (2): the signs of \(G_{j+1}\) alternate at consecutive roots of \(G_j\), and the leading-coefficient signs give the two outer roots. Also
\(G_j(1/2)=\binom{2j}{j}^{-1}\) by the Rodrigues formula (only the endpoint derivative term survives), and by parity \(G_j(-1/2)=(-1)^jG_j(1/2)\).

For
\[
 |\alpha|<a_{\max}\coloneqq
     \frac{G_k(1/2)}{G_{k-1}(1/2)}
     =\frac{k}{2(2k-1)},
\tag{5}
\]
\(P_\alpha\) has \(k\) distinct interior roots: at every zero of \(G_{k-1}\) its value is \(G_k\), giving alternating signs; (5) preserves the endpoint signs of \(G_k\), so the two outer sign changes also occur inside the interval. Counting the \(k\) roots proves simplicity. The Lagrange rule \(Q_\alpha\) on these nodes is exact through degree \(2k-2\): divide any such polynomial by \(P_\alpha\), and the quotient has degree at most \(k-2\), to which \(P_\alpha\) is orthogonal. The weights are strictly positive, since each is \(I(\ell_i^2)>0\) by the paid square degree.

On these nodes \(G_k=-\alpha G_{k-1}\). Therefore
\[
              Q_\alpha(G_k^2)=\alpha^2 h_{k-1}.
\tag{6}
\]
A symmetric mixture in \(\alpha\) of such rules matches the odd centered moments automatically; the rules for \(\alpha\) and \(-\alpha\) are reflections. To match the degree-\(2k\) moment as well, it suffices by (6) and the already exact lower even moments to require
\[
                         \mathbb E\alpha^2=\beta_k.
\tag{7}
\]
This is possible with strictly positive mixture weights. Indeed
\(\sqrt{\beta_k}=k/(2\sqrt{4k^2-1})<a_{\max}\). Choose two fixed positive rational numbers \(a_1<a_2<a_{\max}\) with \(a_1^2<\beta_k<a_2^2\), and put positive symmetric weights on the four distinct values \(\pm a_1,\pm a_2\), matching (7). The resulting average quadrature is exact through degree \(2k+1\), and each rule is exact through degree \(2k-2\).

These rules are algebraic. Their nodes are roots of rational polynomials, and their positive weights are rational functions of those roots.

## 3. A small common diagonal

The same four-value argument works after perturbing the moment functional for a prescribed common positive diagonal. Put
\[
                   I_\lambda=I-\lambda\,\operatorname{ev}_{X=1},
                     \qquad \lambda\ge0 .
\tag{8}
\]
For sufficiently small real \(\lambda\), its finite Gram matrices through degree \(k\) are still positive definite and the monic orthogonal polynomials and norms vary continuously and rationally in the scalar moments. For each of the four fixed values of \(\alpha\) in §2, the node polynomial \(G_k^\lambda+\alpha G_{k-1}^\lambda\) retains distinct interior roots and positive Lagrange weights. All these finitely many node sets are uniformly bounded away from zero. Orthogonality and polynomial division again give exactness through degree \(2k-2\).

We explain explicitly why their positive mixture can be made exact through \(2k+1\). Use either the raw or centered variable \(Z\) and write the monic node polynomial as
\(P_\alpha(Z)=Z^k+\sum_{j<k}p_j(\alpha)Z^j\), where each \(p_j\) is affine in \(\alpha\) and \(p_{k-1}\) has coefficient one on \(\alpha\). Denote the omitted errors by \(e_n(\alpha)=Q_\alpha(Z^n)-I_\lambda(Z^n)\). The node equation gives
\[
 e_n(\alpha)=
 -I_\lambda(Z^{n-k}P_\alpha)
 -\sum_{j<k}p_j(\alpha)e_{n-k+j}(\alpha).
\tag{9}
\]
Since the errors through \(2k-2\) vanish, at \(n=2k-1,2k,2k+1\) these are polynomials in \(\alpha\) of degrees one, two, three, with leading coefficients respectively \(-h_{k-1}^\lambda,h_{k-1}^\lambda,-h_{k-1}^\lambda\). The first identity is \(e_{2k-1}=-\alpha h_{k-1}^\lambda\); the later leading terms follow from the single coefficient \(p_{k-1}\) in (9). Thus requiring the three averaged errors to vanish determines the first three moments of the mixture variable \(\alpha\) by a triangular linear system. All its coefficients, and hence the required moments, vary continuously with \(\lambda\). At zero those moments are \(0,\beta_k,0\), as established above.

Solve for weights on the same four distinct \(\alpha\) values using the Vandermonde system for these three moments and mass one. They equal the strictly positive symmetric weights at zero and remain positive for sufficiently small \(\lambda\). Consequently \(I_\lambda\) is the exact average through degree \(2k+1\) of such \(k\)-node positive rules, all sharing its low moments through \(2k-2\). For algebraic \(\lambda\) every number here is real algebraic.

## 4. Turn the local mixtures into RK methods

The weighted-moment and predecessor-mixture induction from the preceding construction applies verbatim, with a larger locally exact degree. Give \(U_j\) weight \(j+1\). Since every local rule is exact through degree \(2k-2\), a monomial of weighted degree at most \(2k+2\) has at most one factor from the higher indices \(j\ge2k-1\) (two such factors have weight at least \(4k>2k+2\), for \(k\ge2\)). Thus the local mixture preserves every weighted moment polynomial needed through grade \(2k+2\).

Use these local rules at every positive-budget node of the recursive positive stage-profile construction. In the explicit case use §2, and in the strict common-diagonal case use §3 with \(\lambda=\gamma/x\) where \(x\) is the target clock. The uniform positive lower bound on the local interior nodes allows one sufficiently small common positive algebraic (even rational) \(\gamma\) at every finite recursion depth for all output roots, exactly as in the preceding theorem. Inductively average independent predecessor profiles, combining repeated factors in each slot by rooted sum; the self recursion for the common diagonal has the same grade bound. All row coefficients and mixture weights are nonnegative, and each row has at most \(k\) strict predecessors.

This constructs positive averages of exact-flow profiles through any grade \(g\le2k+2\). Choose the output quadrature exact to degree \(p-1\) but not \(p\) from the preceding theorem, and concatenate the finite component blocks with the product output weights. Their root clocks are the prescribed output nodes at positive budgets, so the next bush fails. All coefficients are real algebraic, hence transfer to every real closed field. This proves the first lower result for exact orders \(p\le2k+3\).

### Rational specialization for two strict predecessors

For \(k=2\) the quasi-Gaussian mixture can instead be parameterized by rational nodes, including under the small perturbation. Normalize the strict functional \(I_\lambda\) to mass one by dividing by \(1-\lambda\), let its mean and variance be \(\mu,v\), and let \(m_3,m_4,m_5\) be its higher moments centered at \(\mu\). These are rational functions of \(\lambda\), with \(v>0\) for sufficiently small \(\lambda\).

Every centered two-node rule with nodes \(u<0<w\), product \(uw=-v\), and weights chosen for mean zero has variance \(v\). Writing \(s=u+w\), its subsequent centered moments, by the node recurrence, are
\[
                  vs,\qquad vs^2+v^2,\qquad vs^3+2v^2s .
\tag{10}
\]
Therefore a mixture of such rules is exact for the normalized strict moments through degree five precisely when
\[
 \mathbb E s=m_3/v,\quad
 \mathbb E s^2=(m_4-v^2)/v,\quad
 \mathbb E s^3=(m_5-2v^2\mathbb E s)/v .
\tag{11}
\]
At \(\lambda=0\), \(\mu=1/2,\ v=1/12\), and the three required moments of \(s\) are \(0,1/15,0\).

Take the four fixed negative offsets
\[
                   u=-1/5,\ -5/12,\ -7/40,\ -10/21.
\tag{12}
\]
For each put \(w=-v/u\) and use the actual nodes \(\mu+u,\mu+w\). At zero, the sums \(s\) are \(\pm13/60,\pm253/840\); their squared values bracket \(1/15\), and all actual nodes are strictly interior. Positive symmetric weights on these four values satisfy (11). For sufficiently small \(\lambda\ge0\), the nodes stay interior and the \(s\) remain distinct. Solve the Vandermonde system of their powers zero through three for the mixture weights in (11). By continuity they stay strictly positive. Every quantity is rational when \(\lambda\) is rational. Multiplying the two-node weights by \(1-\lambda\) recovers the strict quadratures for \(I_\lambda\).

For \(k=2\), \(g\le6\), these rules give the same weighted-moment guarantee used above. The earlier rational predecessor induction through grade five can also be used for the lower budgets. With rational output quadratures and rational sufficiently small common \(\gamma>0\), every recursive coefficient is rational. This proves the order-seven lower result over every ordered field for all three classes.

## 5. An obstruction to positive mixtures, and its consequence for actual ERK

There is a useful complementary identity. For any normalized \(k\)-node quadrature exact through degree \(2k-2\), with arbitrary real or ordered-field nodes, its monic node polynomial is \(G_k+\alpha G_{k-1}\). Indeed its product with any polynomial of degree at most \(k-2\) has zero quadrature value and paid degree, so the lower orthogonal coefficients vanish. If there were fewer than \(k\) distinct nodes, their node polynomial's square would have degree at most \(2k-2\), contradicting positive uniform norm. Thus there are exactly \(k\) distinct nodes.

For \(k\ge2\), on those nodes (2) also gives
\[
 G_{k+1}=(\alpha^2-\beta_k)G_{k-1}
                            -\alpha\beta_{k-1}G_{k-2}.
\tag{13}
\]
The square and cross moments on the right are already exact within degree \(2k-2\). Hence
\[
 Q(G_{k+1}^2)
 =h_{k-1}(\alpha^2-\beta_k)^2
                     +\alpha^2\beta_{k-1}^2 h_{k-2}.
\tag{14}
\]
Suppose a positive average of such local rules matched the uniform moments through degree \(2k+2\). Equation (6) gives
\(\mathbb E\alpha^2=h_k/h_{k-1}=\beta_k\). Averaging (14) and using the norm ratios then gives
\[
 \mathbb E(\alpha^2-\beta_k)^2
                      =\beta_k(\beta_{k+1}-\beta_{k-1})<0,
\tag{15}
\]
by the strict decrease in (3). This contradicts positivity. In particular, the specific quasi-Gaussian local construction cannot simply be extended by matching one more high moment.

More importantly, (15) is sometimes forced by the actual RK order conditions, so it is a genuine order obstruction rather than only a limitation of the construction.

Let \((A,\mathbf b)\) be an ERK over an ordered field, with \(b_i\ge0\) and at most \(k\) nonzero entries per row. If \(p\ge4k-1\), the paid square of the primitive stage defects
\(\mathbf q_d=dA\mathbf c^{\odot(d-1)}-\mathbf c^{\odot d}\) gives
\[
     (\mathbf q_d)_i=0\qquad
          (b_i>0,\ 1\le d\le 2k-1).
\tag{16}
\]
Thus for every nonzero clock on the output support the normalized row quadrature, with nodes \(c_j/c_i\) and weights \(a_{ij}/c_i\), is exact through degree \(2k-2\). This normalization requires no sign condition on either \(A\) or its clocks.

For \(k\ge3\), choose the even integer \(L=2k+4\). It is at most \(p-1\) under \(p\ge4k-1\). The order conditions give, for \(0\le j\le2k+2\),
\[
  \sum_{i:c_i\ne0} b_i c_i^L Q_i(X^j)
     =\mathbf b^T\! C^{L-j-1}A\mathbf c^{\odot j}
     =\frac1{(L+1)(j+1)}.
\tag{17}
\]
The exponent of \(C\) is positive, so zero-clock rows do not contribute. Each scalar coefficient \(b_i c_i^L\) is nonnegative by evenness, and their sum is \(1/(L+1)>0\). Normalizing these coefficients therefore gives exactly a positive average of the local rules that matches uniform moments through degree \(2k+2\). Equations (13)–(15) exclude this. Thus \(p\le4k-2\) for \(k\ge3\), without internal signs or nonnegative-clock assumptions.

For \(k=2\), suppose \(p\ge8\) and all abscissae are nonnegative. The same argument uses \(L=7\), with the nonnegative aggregate masses \(b_i c_i^7\). The only extra issue is the zero exponent of \(C\) in (17) at \(j=6\). At an output-supported zero-clock row, (16) and the row sum give the first three row moments zero; there are at most two distinct predecessor clocks, so grouping their coefficients and applying the invertible Vandermonde matrix gives all grouped weights zero. Every higher row moment vanishes there as well. Thus (17) still holds for all \(j\le6\), and (15) gives the contradiction. It follows that \(p\le7\), which is sharp by the rational positive order-seven construction of §4.

For \(k=2\) a particularly elementary version of (15) uses the two-node centered recurrence in (10): matching through degree six would force \(\mathbb E s^4=1/315\) while \(\mathbb E s^2=1/15\), contradicting \(\mathbb E(s^2-1/15)^2\ge0\). The orthogonal-polynomial proof above extends that obstruction to every \(k\ge2\).

## Exact replay

The standalone `verify.js` checks the shifted Legendre norms through degree thirteen, the recurrence and decreasing norm ratios through degree twelve, 252 exact averaged moments of the quasi-Gaussian mixtures for \(k=2,\ldots,8\) and three rational perturbations, 84 exact Sturm root counts on the corresponding rational node polynomials, and 28 exact instances of the norm-square identity (14). It also checks 120 weighted-moment identities of the rational two-node mixtures through grade six, including the perturbed cases, and a positive rational degree-six output quadrature with next-bush residual \(397/22400000\ne0\).

These local algebra checks and the audited predecessor-profile mixture induction establish the stated constructions; the replay does not enumerate all the potentially very large concatenated order-seven tableaux.
