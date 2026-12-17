# Unrestricted strict SDIRK10: the second row at five abscissae

**Theorem.** Let a real strict SDIRK tableau have ordinary rooted order at least ten and exactly five distinct physical abscissae. There is no stage-count, head, or decoder hypothesis. Its second row cannot lie on a singleton abscissa.

* If \(b_2\ne0\), at least three physical rows on the second row's abscissa carry nonzero output weights, including row two.
* If \(b_2=0\), at least one other physical row on that same abscissa carries a nonzero output weight; no causal assumption about the weight-zero row is made.

These width-free corollaries do not exclude the repeated-second-row case or change the unrestricted strict SDIRK10 interval **15–17**.

## The scalar nodes and exact pair obstruction

At most four distinct physical abscissae is impossible: the square of their nonzero nodal polynomial would have degree at most eight, zero quadrature, and strictly positive integral. With exactly five nodes, the monic nodal polynomial is orthogonal to \(1,X,\ldots,X^4\) for Lebesgue integration on \([0,1]\), by scalar precision nine. This monic orthogonal polynomial is unique by the positive definite degree-four Gram matrix. It equals \(P/252\), where
\[
 P(X)=252X^5-630X^4+560X^3-210X^2+30X-1
     =\frac1{5!}\frac{d^5}{dX^5}\bigl(X^5(X-1)^5\bigr).
\]
The orthogonality follows by five integrations by parts. The pooled weight at each node \(a\) is \(\int_0^1 \ell_a(X)^2\,dX>0\) for its degree-four Lagrange polynomial \(\ell_a\). This is positivity of pooled weights, not of individual stage weights.

No two roots \(x,z\) of \(P\), even if equal, have \(z=yx\) with \(y^2-4y+2=0\). Here is a one-prime exact certificate. The integer polynomial
\[
             N(X)=\prod_{y^2-4y+2=0}P(yX)
\]
is the norm of \(P(yX)\) in the quadratic coefficient algebra. Modulo 5, \(P(X)=2X^5-1\) and \(y^5=4-y\) in the algebra with \(y^2-4y+2=0\). Hence modulo both 5 and \(P(X)\), \(P(yX)=y^5-1=3-y\), and its norm is \((3-y_+)(3-y_-)=9-12+2=-1\). Thus the reduced \(P,N\) are coprime. The degrees of \(P,N\) are five and ten. Their leading coefficients are \(252\) and \(252^2\,2^5\), reducing modulo 5 to 2 and \(2^2\,2^5=3\pmod 5\), respectively. Both full degrees therefore survive; their padded integer Sylvester determinant is nonzero. This is an exact obstruction to any common root over characteristic zero, with no real isolations.

## The actual second read and zero individual weights

Let \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c),\ \mathbf g=A\mathbf c-C\mathbf c/2\) be the literal clock and quadratic stage defect, and let \(\gamma\ne0\) be the common diagonal. The actual first row has \(c_1=\gamma\). The strict entry in row two is \(c_2-\gamma\), so
\[
 g_2=2\gamma c_2-\gamma^2-c_2^2/2.
\]
If \(g_2=0\), then \(y=c_2/\gamma\) solves \(y^2-4y+2=0\), contradicted by the pair certificate at \(x=c_1,\ z=c_2\). Thus \(g_2\ne0\), including when clocks repeat.

The order equations for clock marks of \(\mathbf g\) and \(\mathbf g^{\odot2}\) through mark degree four give zero weighted sums against all these marks: the actual rooted profile combinations have zero polynomial model, and their grades including the marks are at most six and eight respectively. Equivalently, use the five-node degree-four cardinal polynomials as marks to get
\[
       \sum_{i:c_i=a} b_i g_i=0,\qquad
       \sum_{i:c_i=a} b_i g_i^2=0
\]
in every clock group. If \(b_2\ne0\) and just one weight in its group is nonzero, the first sum contradicts \(g_2\ne0\). If exactly two are nonzero, subtract the first sum times the other defect from the second. This forces the two defects equal, so the first sum would be the positive pooled mass times \(g_2\ne0\), again impossible. If \(b_2=0\) the positive pool requires another active row on that clock. Thus in all cases row two shares its abscissa with other rows. No stage of zero individual weight has been deleted or assumed causally unused.
