# The second and third stages of strict SDIRK10 at five abscissae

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

## The third stage

**Theorem.** A real strict SDIRK tableau of ordinary rooted order at least ten with exactly five distinct physical abscissae cannot have a singleton abscissa in its third physical row. There is no stage-count or structural head hypothesis, and individual zero weights anywhere else are allowed. This is separate from all width-fifteen saturation arguments and does not change the unrestricted **15–17** stage interval.

By the width-free Gauss scalar argument the five abscissae are the roots of the shifted Legendre quintic and their pooled masses are positive. For a singleton row its own weight is thus positive. The degree-four Lagrange marks at the five abscissae show that every actual zero-model rooted combination of grade at most five vanishes at such a row: pair against the cardinal mark, using the ordinary tests through grade nine, and divide by that row's positive weight. In particular the true degree-two and degree-three defects below vanish at a singleton third row. No weight in either of the two earlier rows is divided out.

Normalize the actual common diagonal \(\gamma\ne0\) by \(L=A/\gamma\), put \(\mathbf x=\mathbf c/\gamma=L\mathbf1,\ X=\operatorname{diag}(\mathbf x)\), and let \(g=L\mathbf x-\mathbf x^2/2,\ h=Lg\) be the normalized quadratic defect and its primitive. Define the model-zero commutator \(M=XL-LX-L^2\), so \(M\mathbf1=-2g\). Its actual grade-three combination
\[
       [L,M]\mathbf1=2LX^2\mathbf1-L^3\mathbf1-XL^2\mathbf1
\]
has formal model \(2J(X^2)-J^3(1)-XJ^2(1)=0\). These are the primitive of the quadratic bush, the three-letter chain, and a clock-marked primitive chain, all legitimate ordinary rooted columns at grade three. The strict zero-model values at a singleton third row therefore include \(g_3=h_3=([L,M]\mathbf1)_3=0\).

If \(c_1=c_2=\gamma\), the sum of the two actual strict taps in row three is \(c_3-\gamma\); both read the same clock \(\gamma\) in its first primitive. Hence the physical quadratic defect there is \(2\gamma c_3-\gamma^2-c_3^2/2\), independent of either earlier output weight. Vanishing would force \(c_3/\gamma=2\pm\sqrt2\), the already excluded ordered Gauss pair.

Otherwise set \(u=x_2-1\ne0,\ w=x_3-1,\ t=L_{32}\), and \(\kappa(U)=1+2U-U^2\). The actual third row has strict taps \(w-t,t\), and
\[
 2g_2=\kappa(u),\qquad 2g_3=\kappa(w)+2tu,\qquad
 2h_3=2g_3+w+t\bigl(\kappa(u)-1\bigr).
\]
The diagonals of \(L,M\) are constant \(1,-1\). Direct multiplication in the first three rows gives \(([L,M]\mathbf1)_3=tu(2u-w)\): the only contributing entry is \(31\), equal to \(L_{32}M_{21}-M_{32}L_{21}\). If \(t=0\), the singleton zeros give \(w=0\), so the third clock would equal the first clock. Thus \(t\ne0\) and \(w=2u\), or \(c_3=2c_2-\gamma\).

Under the affine change \(c\mapsto 2c-1\), the centered Gauss quintic has roots \(\{-v,-u_0,0,u_0,v\}\), with \(0<u_0<v<2u_0\) and squares \((35\mp2\sqrt{70})/63\). An arithmetic progression of three distinct members has midpoint zero: a positive midpoint would have to be \(u_0\), upper endpoint \(v\), and lower endpoint \(2u_0-v\in(0,u_0)\), impossible; reflect for a negative midpoint. Hence \(c_2=1/2,\ c_3=1-\gamma\), with \(\gamma\) noncentral. Either nonzero centered abscissa has degree four over \(\mathbb Q\): its square lies in \(\mathbb Q(\sqrt{70})\), whose norm of that square is \(5/21\), not a rational square. It cannot itself lie in the quadratic field. Therefore \(u=(1/2)/\gamma-1\) also has degree four.

Finally \(g_3=h_3=0\) with \(w=2u\) give \(\kappa(2u)+2tu=0\) and \(2u+t(\kappa(u)-1)=0\). Eliminating \(t\) gives
\[
 \kappa(2u)\bigl(\kappa(u)-1\bigr)-4u^2
   =u(4u^3-12u^2+3u+2)=0,
\]
impossible for nonzero degree-four \(u\). Thus the third clock must repeat. The argument is algebraic, with no new replay or claimed stage bound.
