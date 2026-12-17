# Strict SDIRK10 at five distinct abscissae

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

## Five physical Gauss clocks cannot occur at 15 stages

**Result.** A real strict SDIRK tableau of ordinary rooted order at least ten and width fifteen cannot have exactly five distinct physical abscissae. There are no hypotheses on the weights, signs, vanishing quadratic defects, chronology by numerical clock, or a chosen head. This is a forward-only obstruction from the first five actual rows, not an unrestricted width-fifteen exclusion. The real unrestricted interval remains **15–17**.

### The exact forward rank prerequisites

Normalize the common nonzero diagonal by \(L=A/\gamma,\ x=c/\gamma=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I\). Define \(M=XL-LX-L^2\), \(g=Lx-x^2/2,\ h=Lg,\ d=Lx^2-x^3/3,\ G=\operatorname{diag}g\). Let \(E_j\) be the **full rooted** span of stage profiles of grade at most \(j\) (tree size at most \(j+1\)), and \(F_j\) its subspace of vectors admitting a zero model. Through grade four the scalar Hilbert marks make the polynomial model unique. All powers and products denote literal stage reads.

For clarity, the known 15-stage rank recurrence uses \(ME_{j-2},GE_{j-2}\subset F_j\) (the latter rooted product includes \(g^2\)) and invertible lower triangular \(M\), with diagonal \(-1\). The Hilbert scalar marks separate \(\min(j+1,10-j)\) pure columns from \(F_j\). Both parity lower recursions attain the actual width fifteen, with ranks \(1,2,4,6,9,11,13,14,15,15\). Consequently \(F_3=M E_1\) has dimension two and \(F_4\) dimension four. The forward argument only needs \(\dim E_3=6,\ \dim E_4=9\) and the nonexistence of a duplicated physical row as used below; no reverse basis is used. The low rank identities give the same \(E_2,F_3,F_4\) from the stated dimensions. Identical word profiles are impossible at width fifteen because \(E_8\) spans all coordinates (or merge exact duplicate strict rows and contradict the elementary 15-stage floor).

### The known first four rows, paid without a defect-count assumption

Scalar precision nine forces the five physical nodes to be the shifted Gauss nodes. Write the first three normalized clocks as \(1,y,z\). The second cannot equal the first, since its sole strict tap would be zero and these rows duplicate all profiles. Let \(u=y-1\), \(t=L_{32}\), \(\kappa=1+2u-u^2\). On the first two rows \(F_3=ME_1\) has injective restriction by triangularity and distinct clocks. The grade-three commutator \([L,M]\mathbf1\) has zero first two reads and hence vanishes everywhere. The first-two reads of \(g,Ng\) are independent, so \((X-I)g=\kappa Ng\). Row three now gives \(tu(2y-1-z)=0\); if \(t=0\), then \(z\ne1,y\) by nonduplication, \(g_3=g_2\), and \(z=4-y\). Otherwise \(z=2y-1\), and the actual h read gives
\[
 t=\frac{2u(3u-2)}{H(u)},\qquad H(u)=-2+u+4u^2-u^3 .
\]
There is no Gauss triple with the first-sum relation \(c_2+c_3=4\gamma\), by exact brackets \((.046,.047),(.230,.231),1/2\) and reflected brackets. The only distinct Gauss arithmetic progressions have midpoint \(1/2\): the centered nodes are \(0,\pm a,\pm b\) with \(0<a<b<2a\). Thus \(y=1/(2\gamma),z=2y-1\), with \(\gamma\) noncentral; the residue verifies \(\kappa,H(u)\ne0\).

The same actual identities give \(h=H_1(X)g,\ d=D_1(X)g\), where
\[
 H_1(X)=1+(X-1)/\kappa,\qquad D_1(X)=2(X+H_1(X))/3 .
\]
Here \(d\) follows from \([L,M]\mathbf1=0\) and \(Mx=Xg-\frac32d-h\). The quadratic interpolant \(U(X)\) of the first three actual \(g\)-values is
\[
 U(X)=2X-1-X^2/2+\frac{3u-2}{H(u)}(X-1)(X-y).
\]
Write \(U_1,U_2\) for its linear/quadratic coefficients, \(\mu=J-I\) for the model strict primitive, and \(B(X)=H_1(X)-1-U_1-U_2D_1(X)\). At the **actual fourth row** of clock \(v\),
\[
                         B(v)g_4=(\mu U)(v). \tag{1}
\]
Indeed the first three reads of \(g\) equal \(U\); the fourth diagonal adds \(g_4-U(v)\) when converting \(L U\) to \(L g\). The two defects in \(L U\) are \(U_1g+U_2d\).

The residue certifies \(\mu U\ne0\) at every candidate clock. If \(v\) equals a previous clock, (1) therefore forces its \(g\)-value to equal the earlier one. The difference of those two row evaluations kills \(E_3\), since \(E_3\) is pure cubics plus \(\operatorname{span}(g,Xg)\). Its product with \(N\) is supported in the first three coordinates and annihilates \(1,x,x^2\); their three distinct prefix clocks make that product zero. Thus the difference is a common eigenrow for \(X,L\), vanishing on \(\mathbf1\); equivalently the two strict rows coincide and have the same clock. This is a forbidden duplicate. Hence \(v\) is one of the two unused Gauss labels, and (1) uniquely determines \(g_4\).

The actual fourth strict row is then solved from the three prefix reads \(N1=v-1,\ Nx=v^2/2-v+g_4,\ Nx^2=v^3/3-v^2+D_1(v)g_4\); the three-clock Vandermonde is invertible. This determines the entire first-four \(L\) block. The residue checks all four \(g_i\) nonzero and the actual four-by-four evaluation matrix \(V=(1,x_i,x_i^2,g_i)_{i=1}^4\) invertible for all eight prefix frames. Hence \(G E_2\) has dimension four and equals \(F_4\).

### The fifth actual row, including repeated clocks

Let \(w=x_5,\ a=g_5\). Its four strict taps, as a row \(\ell\), are uniquely determined, **affine in \(a\)**, by
\[
 \ell V=\big(w-1,\ w^2/2-w+a,\ w^3/3-w^2+D_1(w)a,\ (H_1(w)-1)a\big).
\]
This uses genuine \(N1,Nx,Nx^2,Ng\) reads, not a fitted decoder. The two grade-four word defects
\[
              e=Lx^3-x^4/4,\qquad f=L(Xg)
\]
both belong to \(F_4=G E_2\). They have forms \(e=G E(x,g),\ f=G F(x,g)\), with each factor a linear combination of \(1,x,x^2,g\). Their coefficients are determined by the true first-four \(e_i/g_i,f_i/g_i\) using \(V\). Write \(x_{\rm pre}, g_{\rm pre}\) for the actual first-four coordinate columns. Consequently the following **two polynomials in the same \(a\)** must vanish:
\[
 \begin{split}
  w^3-w^4/4+\ell x_{\rm pre}^3-aE(w,a)&=0,\\
  wa+\ell(X_{\rm pre}g_{\rm pre})-aF(w,a)&=0.
 \end{split}
\]
Both have degree at most two. No condition \(a\ne0\) is imposed.

If \(w=x_i\) for one of the four prefix stages, substituting \(a=g_i\) copies that stage's strict row (padded to four entries), because its four reads solve the same invertible system. Its two defect reads also copy the prefix, so **both polynomials have the exact monic factor \(a-g_i\)** before reduction. But this input is an actual duplicate, hence forbidden. Remove that factor once from each, retaining all admissible roots. An unused fifth clock has no deflation. The declared resultant pads are therefore \((1,1)\) on a repeated clock, \((2,2)\) otherwise.

### Exact residue and scope

The short standalone replay uses the prime 211 only as a coefficient place. The quintic has full degree five and five distinct nonzero residues \(55,82,106,130,157\), central root \(106=1/2\). At a place above 211 in the Gauss splitting field, every actual clock reduces to these roots; distinctness is retained because the integral monic quintic has unit discriminant there. Thus the four possible noncentral diagonals, two unused fourth clocks per diagonal, and five fifth clocks per frame are exhausted by the literal residue loop. No condition is inferred from a coincident reduction. All denominators (clock scale, \(H,\kappa,B(v)\), the first-four \(g_i\), prefix Vandermonde and \(V\)) are units on the retained cases. The two quadratic leaders are nonzero in each residue, including after monic linear deflation, so the declared pads attain their degrees. The exact deflation is also checked in the residue. All forty padded Sylvester determinants are nonzero. This implies the characteristic-zero resultants are nonzero and rules out any common actual fifth defect, with no assumption that this defect is integral at the place.

Run `python -B sdirk10-five-gauss-width15.py` in this directory. The exact audit retains all eight forward prefix frames and all 40 fifth-stage determinants. This is a written proof with exact arithmetic checks, not a Lean theorem.
