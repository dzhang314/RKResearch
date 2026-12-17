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

## A separate width-sixteen corollary under the two minimal low ranks

**Result.** Let a real strict ordinary-order-ten SDIRK tableau have sixteen stages and exactly five physical abscissae. Let \(E_j\) be the full rooted stage-profile span through grade \(j\) (tree size at most \(j+1\)). It cannot satisfy both \(\dim E_3=6\) and \(\dim E_4=9\). Equivalently, at least one of these ranks is one above its width-fifteen minimum: \(\dim E_3=7\) or \(\dim E_4=10\). The other rank possibilities remain open. This is conditional on the separate complete width-fifteen five-Gauss exclusion; there is no general 16-stage or other-head claim, and the unrestricted interval remains **15–17**.

The two minimal ranks imply \(\dim F_3=2,\ \dim F_4=4\) by the paid pure scalar Hilbert separation. The unit-diagonal Volterra commutator \(M=XL-LX-L^2\) is invertible and \(ME_2\subset F_4\), so \(E_2\) has dimension at most four and hence exactly four by the independent three pure columns and \(M\mathbf1\). Also \(F_3=ME_1\). These are precisely the local forward rank prerequisites in the frozen width-fifteen five-Gauss proof; neither the prefix model reads nor any of its two actual grade-four defects used a higher rank. Its one-prime reductions are unchanged. The only replacements needed are the places where a duplicated strict row was forbidden by width-fifteen saturation.

Write \(N=L-I\). If two physical rows \(i<j\) have identical strict rows of \(N\), as full physical rows (including zero padding), their literal clocks agree by the unit row sums. In physical units the two rows of \(A\) differ only by the two diagonal entries \(\gamma e_j^\top-\gamma e_i^\top\). Every actual rooted stage profile has equal reads at \(i,j\): induct on the child profile sizes; equal child reads make their primitive reads equal because the strict rows coincide and the separate common-diagonal contributions agree. The parent products then agree. This argument neither divides by a weight nor assumes numerical clock ordering.

Remove row and column \(j\); for every remaining row add its old entry in column \(j\) to column \(i\), and add the old weight \(b_j\) to \(b_i\). All modified matrix entries lie strictly below their new row diagonal, since column \(j\) was unread by every row before \(j\), and \(i<j\). Thus the smaller matrix remains lower triangular with exactly the same common nonzero diagonal. The retained row sums are unchanged; the removed row's clock is still present at \(i\), so **exactly five physical abscissae** remain, even if the two weights sum to zero. By induction on rooted trees, every retained stage profile of the merged tableau equals its original read: the only changed primitive redirects the two identical old child contributions to the single retained one. The same redistribution of the two equal output contributions preserves every ordinary rooted order equation. In particular this would give a width-fifteen ordinary-order-ten strict SDIRK tableau with exactly five abscissae, impossible by the separate forward exclusion.

Consequently every duplicate deflation in that prefix proof is valid also here, and the same 40 exact scalar determinants exclude the simultaneous low ranks. At width sixteen the ordinary lower rank recursions on both parities allow at most one unit of excess at these grades, giving the stated alternative. No new numerical replay is needed.

## Width sixteen at five Gauss clocks: a reflected dirty exclusion

**Narrow theorem.** There is no real strict sixteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five physical abscissae satisfying
\[
 \dim E_5=12,\qquad \dim E_8=16,\qquad \dim D_3=6,\qquad qG\ne0.
\]
Here \(E_j\) is the full rooted forward flag, \(D_j\) the genuine dual word flag defined below, \(q\) the literal output row, and \(G\) the normalized forward quadratic defect diagonal. In particular the three rank guards hold if \(\dim E_4=10,\ \dim E_5=12\), and therefore whenever both \(\dim E_3=7,\ \dim E_4=10\), by the usual rank recurrence and the mixed pairing below. No individual weight is assumed nonzero. The condition \(qG\ne0\) concerns individual active defects, not a pooled mean. It is automatic if either of the first two weights is nonzero. This is not a width-sixteen exclusion in general and leaves the unrestricted interval 15–17 unchanged.

### Paid pairing and a local reverse prefix

Normalize \(L=A/\gamma\), \(x=L\mathbf1\), \(X=\operatorname{diag}x\), \(\sigma=1/\gamma\), \(Y=\sigma I-X\), \(N=L-I\), \(M=XL-LX-L^2\), \(g=Lx-x^2/2\) and \(G=\operatorname{diag}g\). Take \(D_j=\operatorname{span}\{qW(L,Y): |W|\le j\}\), with both letters of grade one. Against a full rooted forward column of grade \(k\) with \(j+k\le9\), these are actual rooted tests: attach clock leaves and unary roots, then pair with \(q\). Repeated integration by parts, or adjunction of the Volterra primitive to the reflected primitive, identifies the pairings with the scalar polynomial Gram pairing (degrees at most \(j,k\)). Thus the matrix of pairings between \(D_j\) and \(E_k\) has rank exactly \(\min(j+1,k+1)\), using pure Hilbert columns for the lower bound. Pure dual powers use the actual \(Y\), a polynomial in the genuine clock. The usual invertible-\(M\) recurrence applies on both sides: \(ME_{k-2}\subset F_k\), and \(D_{j-2}M\) has zero dual model. Both use the \(-1\) diagonal, with the same lower ranks. In particular \(\dim D_8\ge15\). Through grade four the dual model is unique by pairing against pure grades through four.

From \(E_5\) of dimension twelve, \(E_7\) has dimension exactly fifteen, by the lower rank increments \(+3,+1\) to \(E_7,E_9\). The pairing bounds \(\dim D_4\le16+5-12=9\), hence equality and its zero-model rows span \(\operatorname{Ann}(E_5)\), of dimension four. If \(\dim E_4=10\), the forward even recurrence forces \(\dim E_8=16\); also \(D_5\) has dimension at most \(16+5-10=11\), and the dual odd recurrence gives \(\dim D_3=6\). An \(E_3\) rank seven forces \(E_5\) rank twelve. For the fixed rank guards in the theorem, the order-one dual comparison against full \(E_8\) gives \(qL=qY\). Both \(qM,qG\) belong to \(\operatorname{Ann}(E_7)\) by ordinary order. Since \(M\) is invertible, \(qM\ne0\); write \(K=qM=\eta qG\) with \(\eta\ne0\).

On any consecutive trailing block of nonzero weights form the true reflected adjoint \(\widehat L=B^{-1}L^\top B\) of that principal block and reverse its physical order, where \(B\) is its literal weight diagonal. Its unit diagonal and reflected row sums follow from triangularity and \(qL=qY\), even with arbitrary earlier dead weights. Its local columns are the corresponding reads of dual rows divided by their weights. In particular \(\widehat M\mathbf1=B^{-1}K^\top\) on this block, and the literal reverse quadratic defect is \(\widehat g=-\eta g/2\) there (with coordinates reversed). Thus the \emph{forward} row \(qG^2\), which is in \(\operatorname{Ann}(E_5)\) by genuine ordinary order, pays the \emph{local reverse} column \(\widehat g^2\) in the grade-four zero-model bank. There is no global division by dead weights and no claim of ordinary order for the reverse tableau.

### Legitimate local contractions and dead coordinates

Use the first-five-row proof of the width-fifteen Gauss exclusion, with the same exact forty-resultant replay (in the replay above). Its local hypotheses are: the grade-three zero-model bank contains the indicated true commutator and quadratic defect operations and has dimension at most two; the grade-four zero-model bank has dimension at most four and contains \(\widehat g\,\operatorname{span}(1,Y,Y^2,\widehat g)\) as well as the two genuine word defects; and no duplicate strict row is accepted as a new effective row. These are precisely the restrictions of the dual grade-three/four banks above. Grade three has dimension two since \(D_3=6\) and the four pure models separate. The first two \emph{effective} rows have distinct clocks: the first has reverse clock \(1\), and if a unit triangular second row has the same clock its sole strict tap is zero. With distinct clocks the first two reads make the grade-three restriction injective. Hence the proof's rank identities also hold globally as dual rows:
\[
 q[L,M]=0,\qquad K(Y-I)=\kappa KN,\qquad \kappa=1+2(y-1)-(y-1)^2\ne0.
\]
These follow by comparing true zero-model rows on the first two effective rows, with either sign of the reflected commutator (its value is zero). They are valid once there are two effective rows; the \(\kappa\) guard is the width-free Gauss pair obstruction. After the first three effective rows, the proof gives three distinct clocks. After the fourth, it gives another clock, four nonzero \(\widehat g\)'s and the invertible evaluation matrix \(V=(1,x,x^2,\widehat g)\) on those rows. Here \(x\) in a reverse evaluation means the actual normalized reflected clock. These conclusions are local computations, not a rank assumption on the later prefix.

If one physical active reverse row duplicates an earlier effective strict row, locally contract it and redirect its later taps to the earlier row. Equality of its clock and its padded strict row gives equality of all actual word and rooted profiles; their values remain exactly the same on retained rows under redirection. A contracted row gives a nonzero column annihilated by every original \(D_j\): if the two literal weights are \(b_i,b_j\ne0\) and the word reads are equal after dividing by them, take \(e_i/b_i-e_j/b_j\). It is immaterial whether their two weights add to zero. A second contraction would give an independent null column using a newly removed physical coordinate and is forbidden by \(\dim D_8\ge15\). This is only a contraction of the \emph{local reflected prefix}. It does not require the original forward tableau to have duplicate rows. Grade-three and grade-four identities restrict and contract faithfully because all component profile values agree on the duplicate class.

At the first encountered dead coordinate \(i\) in reverse order, all already read physical rows are active. If there are no such rows, the dead last stage is removable in the original tableau. Otherwise let \(\xi=Y_{ii}\) and let
\[
 \lambda(F)=\sum_{j>i}b_jL_{ji}F_j
\]
be the strict incoming functional on the existing reflected prefix. It sums the coefficients in a duplicate class whenever \(F\) agrees on that class. Here and in the next display \(x\) denotes its reflected clock. Consistency gives \(\lambda(1)=0\); since \(K=\eta qG\) is zero at the dead coordinate, direct multiplication also gives \(K_i=-2\lambda(x)=0\). For at least three effective rows the two dual grade-three identities yield
\[
 (KN)_i=-2\lambda(\widehat g)=0,\qquad
 (q[L,M])_i=\lambda((\xi+1)x-\tfrac32 x^2+\widehat g)=0.
\]
For the first raw sign, \(qXL=q(\sigma I-Y)L\) and \(qL^2=qYL\), and \(qL\) is zero at \(i\). For the second comparison,
\[
 (qLM)_i=\lambda((\xi-1)x-x^2-\widehat Lx),\qquad
 (qML)_i=-2\lambda(x)-2\lambda(\widehat g).
\]
In \(L^2\) the diagonal of the dead row contributes the extra \(-x\); the other terms use only the active principal suffix. Since \(\widehat Lx=x^2/2+\widehat g\), this gives the displayed comparison. No coefficient at the dead coordinate was divided out.

These raw rows kill all class coefficients: use \(1\) for one effective stage, \(1,x\) for two, \(1,x,x^2\) for three, and \(1,x,x^2,\widehat g\) for four. If there has been no duplicate, all later taps into the dead stage are zero, so delete it from the original strict tableau. At every clock the pooled Gauss mass is positive, hence the dead stage's label survives. This deletion preserves every rooted order condition and contradicts the width-fifteen exact-five theorem. If there has been one duplicate, all class sums are zero. Induction over dual words then gives \(qW e_i=0\) for every \(W\): clock marks and diagonal reads preserve zero; every strict \(L\) read uses the active suffix word profiles, constant on the duplicate class, and its class sums are zero. This gives an independent second vector in \(\operatorname{Ann}(D_8)\), again impossible. Thus no dead coordinate can interrupt the first five effective reflected rows. This inference also covers a dead row immediately following an initial duplicate.

### The fifth obstruction

There is at most one local contraction, and there are no intervening dead coordinates. At an active third or fourth trial row, the width-fifteen local proof either gives the stated distinct prefix or proves a true duplicate before proceeding. At the fifth trial row its same true \(4\times4\) tap solve and zero-model forms give the same two quadratics in its defect. A repeated clock with precisely its earlier defect copies the strict row and is contracted. Every other defect is excluded by the exact retained resultants, with the monic deflation at a repeated clock. In particular the first five effective rows cannot be exposed, but neither can death or a second contraction prevent their exposure. The local prefix uses only that its clocks belong to the same five Gauss nodes (reflected by symmetry), not that it contains all five distinct labels or that original individual weights were positive. The four base divisors and modulo-211 retention are exactly those already audited for the forward proof.

No new arithmetic is needed. The result excludes only the stated dirty rank branch. It leaves \(qG=0\), which forces the first two weights to be zero, and any remaining forward/dual rank pattern outside the displayed guards.

## Width fifteen, five active Gauss labels, and a nonzero weighted defect

**Corollary.** A real strict order-ten SDIRK tableau with fifteen physical rows, exactly five distinct abscissae occurring among its nonzero individual output weights, and \(qG\ne0\) does not exist. Additional physical abscissae occurring only at weight-zero rows are allowed. This says nothing about \(qG=0\) or more than five active labels.

The scalar conditions integrate every polynomial through degree nine. If one of the five individually weighted labels had zero pooled weight, at most four labels would have nonzero pooled mass; the square of their nonzero nodal polynomial would have degree at most eight, zero quadrature, and positive integral. Thus all five pooled weights are nonzero, and their nodal quintic is the shifted Gauss quintic by orthogonality. Its five pooled weights are positive by integrating the squares of the degree-four cardinal polynomials. No condition on the number or signs of individual weights within any pool is needed.

In the reflected argument of the scoped width-sixteen dirty proof [above](#width-sixteen-at-five-gauss-clocks-a-reflected-dirty-exclusion), use the saturated width-fifteen ranks \(E_5=11,\ E_7=14,\ E_8=15,\ D_3=6,\ D_4=9,\ D_8=15\). Then \(qL=qY\), \(qM=\eta qG\ne0\), and \(D_4^0=\operatorname{Ann}(E_5)\) again pays the local \(\widehat g^2\) via \(qG^2\). A local reflected duplicate is now impossible by full \(D_8\). Before five active reverse rows, the same raw dead-column identities in that proof annihilate all incoming taps into a first dead coordinate: the active prefix bases are \(1\), \(1,x\), \(1,x,x^2\), and the certified \(V=(1,x,x^2,\widehat g)\), respectively. This does not use the dead coordinate's clock being Gauss: its only appearance is the coefficient \(\xi+1\) multiplying the already-zero \(\lambda(x)\). A last dead coordinate with empty suffix has no taps automatically. Deleting any such dead row preserves the strict diagonal and all rooted orders, even if its physical label disappears, contradicting the **unconditional** fifteen-stage lower bound. Hence five active reflected rows would be exposed, all clocks Gauss by the scalar argument. The same actual five-row equations and forty certified resultants from the [forward prefix certificate](#exact-residue-and-scope) then exclude them. No new arithmetic or unrestricted stage-count claim is made.

## Width fifteen: an isolated early non-Gauss clock is impossible

**Result.** Suppose a real strict fifteen-stage SDIRK tableau has ordinary rooted order at least ten and exactly five abscissae with nonzero pooled output weight. Among its first five **physical** rows there cannot be just one abscissa outside those five labels in one of rows 1, 2, 3. The outside row may have zero or nonzero individual weight; later physical abscissae are unrestricted. The assertion takes no sign or nonzero-\(qG\) hypothesis. It does not cover an isolated outside row in slot 4 or 5, two or more outside rows in the first five, or more than five nonzero pooled labels. The unrestricted real interval stays 15–17.

### Those are Gauss clocks and the outside value is determined

The scalar degree-nine quadrature conditions on the five nonzero pooled labels alone give the shifted Gauss quintic and its positive five pooled masses (orthogonality of the nodal polynomial against degrees zero through four; positivity from squared cardinals). Weight-cancelled extra labels do not enter this pure argument. Use the existing width-fifteen rooted rank saturation and normalized \(L=A/\gamma,\ x=c/\gamma=L\mathbf1\) of the forward exclusion. In particular \(F_3=ME_1\), \(F_4\) has dimension four, and a genuine padded strict-row duplicate is forbidden by the unconditional width-fifteen lower bound: equal clocks and strict rows give equal rooted profiles, and redirecting the duplicate preserves all order equations and the common diagonal even if the clock inventory changes.

Write the first three actual normalized abscissae as \(1,y,z\), \(u=y-1\), \(\kappa=1+2u-u^2\), and \(t=L_{32}\). The first two are distinct (otherwise duplicate), and the same literal lower-triangular commutator in the forward proof gives \(tu(2y-1-z)=0\). If \(t=0\), a repeat \(z=1,y\) is a true duplicate. The relation \((X-I)g=\kappa(L-I)g\) at the third row then gives \(g_3=g_2\), so \(z=4-y\) by the actual zero-tap formula \(g_3=2z-1-z^2/2\) and \(z\ne y\). If \(t\ne0\), \(z=2y-1\), and \(tH(u)=2u(3u-2)\), with \(H=-2+u+4u^2-u^3\), just as in the forward proof. These deductions precede division by \(H\) or \(\kappa\). Thus the three are distinct and, in physical units, respectively
\[
                  c_2+c_3=4c_1,\qquad c_3=2c_2-c_1.
\]
In each outside slot, the other two distinct Gauss values determine its actual abscissa by this linear equation. For each slot there are twenty ordered Gauss pairs in the first relation. In the arithmetic-progression relation omit exactly four pairs for each slot: the visible midpoint is \(1/2\) (slots 1 and 3), or the two visible endpoints are reflections of one another (slot 2). Those omitted pairs would give a fully Gauss triple, contradicting the outside hypothesis. This uses only that the sole distinct arithmetic progressions in the Gaussian set have midpoint \(1/2\). The retained counts are three times twenty and three times sixteen.

### One shared four-tap test

For a retained frame both \(\kappa\) and, in the progression case, \(H\) are certified units below. The genuine \(h,d\) are the same affine multiples of \(g\) as before. In the first case the three-read interpolant of \(g\) is \(U=2X-1-X^2/2\); in the progression case the existing one is \(U=2X-1-X^2/2+(3u-2)(X-1)(X-y)/H(u)\). No other model changes. Each fourth clock is Gauss by hypothesis. The same actual identity \(B(v)g_4=(J-I)U(v)\), with \(B=H_1-1-U_1-U_2D_1\), determines its defect. The both-side unit check holds at all five candidates, including repeats. A repeated fourth clock would therefore give the corresponding earlier \(g\)-value; the exact restriction-to-three argument in the forward proof makes it a duplicate. At any of the three remaining Gauss candidates the same \(3\times3\) strict solve and invertible \(V\) certify \(GE_2=F_4\), and the fifth actual four-tap solve gives exactly the existing two defect polynomials. The fifth clock too is Gauss. If it repeats one of the three Gauss prefix clocks, the common factor \(a-g_i\) is a genuine strict duplicate by the same \(4\times4\) solve, so remove it once from each equation. Do not deflate at the outside clock: it cannot be the fifth under this hypothesis. The remaining pads are \((1,1)\) for repeats and \((2,2)\) otherwise.

### Exact place and replay

At the split prime 1579 the quintic has full degree and the five simple nonzero roots \(403,772,790,808,1177\). Distinct actual Gauss labels therefore reduce injectively, and reduction of the unique center and reflection map is faithful. At this one place every retained outside candidate is distinct modulo 1579 from **all** five Gauss roots, and its first physical clock is a unit, including when that first clock is the outside value. This excludes false repeats before deflation. The replay checks the two early denominators, all three early defects, the fourth \(B,(J-I)U\) at all five clocks, the actual prefix read identities and \(V\), the two padded leading coefficients, and both exact repeat factors in residue, before the Sylvester cuts. Vandermonde distinctness holds for the three physical prefix clocks; the denominators \(2,3,4\) are units. There is no integrality requirement on a hypothetical fifth defect: a nonzero scalar resultant has no common root over characteristic zero.

The [shared replay](sdirk10-five-gauss-width15.py), SHA `c5b1d37d884c669c183c5be9c3bf1a6ba0ef5d1a311aa9fc8aa10222670a4715`, retains the original five-Gauss test as its default path. Run without arguments for the original 8/40 receipt, exact stdout SHA f35ed300a399ed2a102b7db2495373380b50d89dedb79569a56c0f93139e6c3b, unchanged. Run with `--early-outsider` for 108 triples and 1,620 determinants (972 repeated and 648 new fifth clocks), exact stdout SHA cefb8d779c8ded52c07e0be1060f853d9303803ba5395d30653e1d6ab78b4566. The six zero-tap/progression slot products are 1566, 1518, 1518, 1550, 552, 1487.

## Further restrictions with non-Gauss physical stages

- [Finitely many first-five blocks for one outsider](SDIRK10-FIVE-GAUSS-LATE-OUTSIDER.md): the linked
  exact guards also force all five quadratic defects to be nonzero.
- [Rank bound from the Gaussian nodal polynomial](SDIRK10-FIVE-GAUSS-KERNEL-RANK.md): a structural
  restriction on dirty Gaussian rows and arbitrary physical outsiders.
- [No unique physical outsider](SDIRK10-FIVE-GAUSS-UNIQUE-OUTSIDER.md): at width fifteen and five nonzero pooled nodes,
  the number of physical stages outside the five Gauss nodes is at least two.
- [No common outsider in the first and last five stages](SDIRK10-FIVE-GAUSS-COMMON-REFLECTED-OUTSIDER.md)
  when the weighted quadratic defect is nonzero and each window has one outsider.
- [A single extra numerical node needs at least three rows](SDIRK10-FIVE-GAUSS-CLEAN-SAME-OUTSIDER.md#consequence-without-a-weighted-defect-assumption)
  when there are exactly five pooled nodes and six distinct abscissae.
- [With two distinct outside abscissae appearing once each, both rows must be among the first five](SDIRK10-FIVE-GAUSS-TWICE-STRICT.md#why-it-applies-to-two-distinct-outsiders-one-early).
- [Two distinct outsiders at rows 2 and 3 with zero mutual tap](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-STAR.md)
  are excluded when the first-three parameter is nonzero.
- [A coupling-free first-three opening with nonzero first-three parameter](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-STAR.md)
  also cannot have one outside row in slots 2/3 and the other in slots 4/5.
- The zero-parameter uncoupled opening with the two outside abscissae in rows 2 and 3 is excluded: see the [nonbinary](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-NONBINARY-STAR.md) and [binary](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-BINARY-STAR.md) cases. This does not cover the progression opening.
- [Mixed early outsiders with a progressed first-three opening](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-AP.md) are
  excluded when the first-three parameter is nonzero and the two outside
  positions are split between rows 2/3 and rows 4/5.

- [Both outsiders in rows 4 and 5 in the progressed opening](SDIRK10-FIVE-GAUSS-BOTH-LATE-AP.md)
  are excluded when the first-three parameter is nonzero, whether either quadratic defect is zero or nonzero.

- [Zero-parameter progression at rows 2 and 3](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-AP.md) is excluded in both the binary and nonbinary cases.
- [Nonzero-parameter progression at rows 2 and 3](SDIRK10-FIVE-GAUSS-BOTH-EARLY-AP.md) is excluded in every fresh, repeated, zero-defect, and lost-degree case.

## At least three physical outsider stages at width fifteen

**Scoped consequence.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled numerical abscissae would have at least **three physical stages** whose abscissae are outside those five. The five pooled labels are the shifted five-point Gauss nodes. This is a statement about physical rows, including rows with zero individual weight and repetitions; it is not a lower bound of three extra *distinct* labels. It leaves width sixteen, more than five nonzero pooled labels, and the unrestricted real 15–17 interval unchanged.

### Physical versus pooled clocks

Pool \(b_i\) at each numerical abscissa. Scalar order ten is exact through degree nine. With exactly five nonzero pools the nodal quintic is orthogonal to degrees zero through four, so it is the shifted Gauss quintic. Each pool is positive by testing the square of its degree-four cardinal. An outside physical stage is one whose label has zero pool; if that label occurs once its individual weight is zero, but if two outside stages share a label their opposite weights need not individually vanish. Handle the latter possibility before assuming any individual zero or \(qG=0\).

1. **Zero outside stages.** The existing first-five Gaussian theorem excludes this. Its proof actually rules out a width-fifteen tableau whose initial five physical rows are all Gauss, regardless of later clocks. It uses the literal saturated \(E_3,E_4\) and exact forty-resultant rows; forbidden duplicate contraction uses the unconditional fifteen-stage floor, not preservation of five physical labels. The strengthened local reading is already explicit in the one-outsider note.
2. **Exactly one outside stage.** Use the [full single-physical-outsider proof](SDIRK10-FIVE-GAUSS-UNIQUE-OUTSIDER.md) (head, tail, and both late slots in the first five); no extra chronology assumption.
3. **Exactly two, at the same numerical outside label.** Split \(qG=0\) from \(qG\ne0\) before touching their individual weights. The [clean-output proof](SDIRK10-FIVE-GAUSS-CLEAN-SAME-OUTSIDER.md) covers the former and proves any individual zero it uses. In the nonzero weighted-defect branch the [reflected-window theorem](SDIRK10-FIVE-GAUSS-COMMON-REFLECTED-OUTSIDER.md) covers the latter: the first-five forward and last-five weighted adjoint cuts each demand an outsider, so under exactly two occurrences there is exactly one in each boundary window; the shared numerical clock is excluded. Do not use the distinct-singleton reasoning here.
4. **Exactly two, at different labels.** Both are physical singletons, so both individual weights vanish. The five positive pools now give exactly five individually weighted labels, and the dirty five-active-label theorem forces \(qG=0\). At least one outsider is in the first five by item 1. If exactly one is early, use the [twice-strict corollary](SDIRK10-FIVE-GAUSS-TWICE-STRICT.md#why-it-applies-to-two-distinct-outsiders-one-early): with seven physical labels the \(K\)-cardinals cost degree six, and its actual last-four raw argument pays the required Gaussian suffix even if the other outsider is near the end. No condition on actual rows six and seven is added. So assume both outsiders are in the initial five. The last individual weight is nonzero by literal deletion; \(qL=qY\) makes its clock \(1-\gamma\), hence the first clock \(\gamma\) is Gaussian by reflection. The only physical placements are \(\{2,3\},\{2,4\},\{2,5\},\{3,4\},\{3,5\},\{4,5\}\). Now the actual last four are Gaussian automatically; the standard \(K\)-clean count used by the local proofs applies.

### Complete split with both distinct outsiders early

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ u=x_2-1,\ \kappa=1+2u-u^2\). The true second stage cannot repeat the first or it is a padded duplicate. For \(y=1+u,z=x_3,t=L_{32}\) the paid third-row equation is
\[
          3d_3-2z g_3-2h_3=-2tu(z-1-2u)=0.
\]
This is the literal substitution in \(d=\tfrac23(Xg+h)\) from \([L,M]\mathbf1=0\), not an extra assumption about chronological order by clock. When \(t\ne0\), \(z=2y-1\), the progression. When \(t=0\), \(z=1\) and \(z=y\) are padded duplicates. Otherwise the true \((X-I)g=\kappa Ng\) at the third gives \(g_3=g_2\) and the zero-mutual-tap reads give \(z=4-y\), STAR. These alternatives hold also when \(\kappa=0\).

**Zero \(\kappa\) forces placement \(\{2,3\}\).** The second normalized clock is \(2\pm\sqrt2\); the third is \(2\mp\sqrt2\) in STAR and \(3\pm2\sqrt2\) in AP. None is a Gaussian ratio. At the existing simple split place 211 all Gaussian physical nodes are distinct nonzero elements of the prime field, so all their ratios reduce into that field. But \(2\) is nonsquare there (\(211\equiv3\bmod 8\)); the displayed equalities would put a root of \(\theta^2=2\) in the prime field. This uses the same coefficient place with \(\sqrt2\) adjoined and no reduction of an unknown outsider. Thus the [exact zero-\(\kappa\) STAR](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-BINARY-STAR.md) and [zero-\(\kappa\) AP](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-AP.md) packets, both nonbinary and binary, meet their intended placement. STAR's binary proof consists of \(\ge3\) dirty, unequal-/equal-\(h\) two dirty, and sole dirty; \(g_1=1/2\) makes zero dirty impossible.

**All-Gauss first three imply the centered nonzero-\(\kappa\) progression.** For the \(\{4,5\}\) placement the first three are Gauss and distinct. The already tracked Gauss triple lemma precludes STAR. Equivalently at the split place 211 the deviations from 106 are \(0,\pm24,\pm51\). A STAR sum \(a+b=4\gamma\) would force a sum of two different deviations to be \(1+4d_\gamma\bmod211\), none of which occurs: \(1,\pm96+1,-6,8\) are outside the possible pair sums modulo 211. For a three-term progression the two-end deviation sum is twice the midpoint deviation, and the distinct pairs give only the reflected pairs about 0. The actual centered Gauss progression follows by simple split preservation of distinctness. Its \(\kappa\ne0\) follows by the same nonsquare guard. This is the fixed regular first-three Gaussian model of the four both-late AP proofs, not an assumption about \(g_4,g_5\).

For the remaining nonzero-\(\kappa\) split use the actual placement:

| Physical outsiders | Zero-mutual-tap STAR | Nonzero mutual tap AP |
| --- | --- | --- |
| \(\{2,3\}\) | [two-early STAR proof](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-STAR.md) | [complete division ledger](SDIRK10-FIVE-GAUSS-BOTH-EARLY-AP.md) |
| One of \(\{2,3\}\), one of \(\{4,5\}\) | [mixed STAR proof](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-STAR.md) | [mixed AP proof](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-AP.md), including clean fourth/fifth and repeated old fifth, exact fixed 16+16 initial frames |
| \(\{4,5\}\) | impossible by the actual first-three Gaussian cut just stated | [both-late AP pieces](SDIRK10-FIVE-GAUSS-BOTH-LATE-AP.md) partition \(g_4,g_5\) as nonzero/nonzero, nonzero/zero, zero/nonzero, zero/zero; all four have peer acceptance |

The [complete nonzero-parameter progression for rows 2 and 3](SDIRK10-FIVE-GAUSS-BOTH-EARLY-AP.md) supplies the remaining cases, including actual first-four rank before the conditional clean-fifth test. This argument uses written proofs and exact replays, not a new Lean certificate for the whole census.

The next case of [exactly three outside stages all sharing one numerical label](SDIRK10-FIVE-GAUSS-THREE-SAME-OUTSIDERS.md) is also excluded. The [four-or-more repeat proof](SDIRK10-FIVE-GAUSS-SIX-NUMERICAL-ABSCISSAE.md) excludes the remaining multiplicities at one outside abscissa. Consequently a width-fifteen tableau with exactly five nonzero pooled abscissae requires at least **seven distinct numerical abscissae**, as well as at least three physical outsider stages. This does not exclude two or more distinct outside abscissae.

When there are exactly three outside stages on two numerical labels, [both labels must occur among the first five stages](SDIRK10-FIVE-GAUSS-DOUBLE-SINGLE-OUTSIDER.md). When the three outside labels are distinct, its separate corollary requires at least two early outside stages.


## Exactly four physical outsiders in the five-pool strict SDIRK10 chart

**Scope.** A real strict fifteen-stage SDIRK tableau has ordinary rooted order at least ten, exactly five numerical clocks with nonzero pooled output mass, and exactly four physical sites off those five clocks. Call them outsiders, including zero-weight rows. The five nonzero pools are Gaussian and positive. The result is a necessary structural restriction, not an exclusion of this chart. It is independent of the last three-distinct-outsider AP proof.

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ K=qM\), with the actual original output row \(q\). Use the saturated true rooted \(E_j\), in particular \(K,qG\in\operatorname{Ann}(E_7)\) (dimension one), \(K\ne0\) and \(qL=qY\). A literal weight-zero row with no strict consumers deletes, or an actual padded duplicate contracts, against the unconditional fifteen-stage floor; the clock inventory need not be preserved.

### Numerical/weight census and the shared defect cut

The already tracked six-numerical-clock exclusion rules out \(4\) on one outside label. The remaining multiplicities give:
| Outside multiplicities | Total numerical labels | Maximum active outside labels | \(K\) on singleton outsiders |
| --- | --- | --- | --- |
| \(3+1\) | \(7\) | \(1\) | Zero |
| \(2+2\) | \(7\) | \(2\) | None present |
| \(2+1+1\) | \(8\) | \(1\) | Zero |
| \(1+1+1+1\) | \(9\) | \(0\) | Zero or all nonzero (see below) |

Here active means individually nonzero output weight. A singleton outsider is individually dead, and an active outside label has at least two sites by zero pooled mass. In the seven- and eight-label cases, pure \(K\)-marks through degree seven isolate every physical clock pool, so all are zero. On a double this says its \(K\)'s are opposite, without a conclusion about each. In the nine-label case the \(K\)-pools lie on the one-dimensional cofactor line \(K_{\rm pool}(t)=\lambda /D_9'(t)\), where \(D_9\) is the monic hull of the nine distinct numerical clocks. Thus their values are all zero or all nonzero; in particular a singleton outside is no longer entitled to \(K_i=0\) merely from zero weight.

There are at most seven individually weighted numerical labels. The degree-seven pure marks of the true zero-model defect \(qG\) kill its pool separately at each. Through degree five the analogous marks of \(qG^2\) are paid. If there are at most six active labels they kill every second-defect pool directly. If there are seven, necessarily both double fibres are active, and each has two opposite weights. Its already proved first-defect pool forces equal actual \(g\) at its two sites, so its second-defect pool is zero. The remaining five Gaussian second moments then vanish by five marks. At every active outside fibre, the pooled moments of powers \(0,1,2\) are now zero. There are at most three active sites there, so Vandermonde in the distinct actual defects gives zero weight sum at each value. Each nonempty active value needs at least two sites. Consequently all active sites of a given exterior fibre have the **same true defect**, and every higher \(qg^r\) pool there vanishes as well.

**Shared cut.** \(qG=0\) unless the partition is \(2+2\) and **both** exterior labels carry a nonzero cancelling pair. If no outside label is active, use the tracked five-individually-weighted-label result. Otherwise suppose there is just one such label; the preceding equality and all-power cancellation allow the tracked signed one-cancelling-label reverse-five proof, including three active sites at the label:
1. If \(qG\ne0\), \(K=\zeta qG\) for nonzero \(\zeta\). On every consecutive actual active reverse suffix the true reflected defect \(\widehat g=-K/(2b)\) is one nonzero common scalar times \(g\) (after the original-coordinate identification). The last and penultimate original sites are active and distinct. At a first dead reverse third, \(qL=qY\) and \(K_i=0\) give two zero raw tap moments on the last two distinct reads, and it deletes. Thus the actual first three reverse clocks are distinct; at most one is outside by the active clock count. The old all-Gauss/one-outside guard then gives reverse \(\kappa\ne0\). Alternatively, if \(\kappa=0\), the normalized first-three clocks are \(1,2\pm\sqrt2,2\mp\sqrt2\) or \(1,2\pm\sqrt2,3\pm2\sqrt2\); the ratio of any two is outside the prime field at the existing split 211 (for the last two the ratios are \(3\pm2\sqrt2\) and \(1\pm\sqrt2/2\), or reciprocals). Two Gaussian physical clocks cannot have such a ratio.
2. A first dead fourth deletes by the same actual \(K(Y-I)=\widehat\kappa KN\) and commutator raw moments; a repeated active outside clock at fourth would have equal reflected \(g\) and hence the same three strict targets \(N1,Nx,Nx^2\) as its earlier copy. The true first-three Vandermonde forces a padded duplicate. The actual first-four \(V=(1,x,x^2,g)\) is therefore one of the already audited invertible all-Gauss/one-outside frames. The raw four moments delete a dead fifth, and the literal \(V\) solve deletes any duplicate active outside clock in that fifth place by the fourth target \(Ng\). These arguments use only the equality of all active copies on the one label; extra dead outsider labels and a third cancelling copy elsewhere do not change them.
3. The five genuine reverse reads are all active with at most one outside occurrence. Zero outside occurrences would violate the existing reverse all-Gauss test, so there is exactly one. The true reverse square payment \(qG^2\in\operatorname{Ann}(E_5)\), with the nonzero common reflected scale, lets the legacy one-outside first-five proof apply (no assumption of full reverse rooted order). It gives all five defects nonzero, the outsider in slot 4 or 5, and either four distinct dirty active Gaussian labels or three such labels with two differing nonzero defects at one. These are statements about the actual Gaussian labels/defects after undoing reflection. At each dirty Gaussian label its paid first two powers and positive pool force at least three individually weighted sites. Four such labels already cost \(4\cdot3+1=13>11\) physical Gaussian sites. If there are three in the whole method, their third powers are separately paid by degree-two cardinals on the three dirty Gaussian labels, since all higher exterior powers cancel. With at most three active sites at the unequal-defect label, the first three signed moments would make every nonzero-defect class cancel separately, impossible with two different observed nonzero defects. So that label costs at least four sites, giving \(4+3+3+1+1=12>11\). This proves the cut without a new local scan.

### Causal consequences without physical/numerical conflation

* At least one outsider lies in the first five, by the prior literal all-Gauss forward exclusion. If exactly one, it is in slot 4 or 5 and all first-five actual defects are nonzero, independently of other outsider positions or their weights. If all outside sites are dead, the last two active clocks are Gaussian and the last clock is \(1-\gamma\), so the first clock \(\gamma\) is Gaussian too. The actual third-dead raw comparison with those two Gaussian tails either deletes that stage or forces \(H(u)=-2+u+4u^2-u^3=0\) for their normalized spacing. The irreducible cubic cannot vanish in the degree-eight Gaussian splitting field. Hence the last three are actually active Gaussian (and form the old centered progression); this argument does not require \(K_i=0\) at a possible dead third in the nine-label case.
* Let \(a\in\{1,2\}\) count active outsider **labels**. Multiplying the normalized monic Gaussian hull \(P_G(X)\) by the degree-\((a-1)\) cardinal on those active exterior labels isolates the actual weight row of any one such fibre. The genuine paired scalar integral for tests in \(E_{5-a}\) is zero: the total grade is at most \(5+(a-1)+(5-a)=9\); scalar quadrature kills the Gaussian nodes and has zero non-Gauss pools. Thus any two-site active cancelling pair has equal **actual** \(E_3\) reads (even \(E_4\) when \(a=1\)). It cannot already repeat among the first four: first-three clocks are distinct, and at the fourth equal \(x,g,Lg\) give equal \(N1,Nx,Nx^2\) by the genuine \(d=\frac23(xg+Lg)\) identity. The first-three tap Vandermonde then copies the earlier row. It cannot repeat among the first five whenever the literal first-four \(V\) is invertible, by appending the \(Ng\) target. This is a paired assertion; a three-weight fibre has only the displayed signed relation, not equal individual \(E_3\) reads in general.
* With four singleton outside labels the row \(K P_G(X)\) annihilates \(E_2\), by the true product grades \(5+2\le7\). In the rank-one nonzero cofactor branch it restricts to a nonzero multiple of \((1/P_O'(v))_{v\in O}\), where \(P_O\) is their degree-four hull. Its \(g\) pairing is therefore precisely the vanishing cubic divided difference: the four actual outsider defects fit one quadratic. If the last four clocks are Gaussian, the tracked true active suffix detects \(D_2M=\operatorname{Ann}(E_5)\), hence \(KG=0\) by \(qG=0\). In the nonzero cofactor branch every singleton outsider is then clean, contradicting a unique early outsider (whose defect would be nonzero). In the zero cofactor branch, all outside \(K_i=0\) and the last-five raw deletion argument extends directly; a unique early outsider is dirty, so there are at most eight distinct clean labels and the old twice-strict window excludes it. Thus with four singleton outsiders and Gaussian last four, at least two of them are early, in either cofactor branch. No Gaussian last-four premise is inferred from the nine-label inventory alone.
* In the only residual \(qG\ne0\) slice, \(2+2\) both active, forward \(\kappa\) cannot be zero. Otherwise \((X-I)g=0\) would put \(K\) on the first physical clock \(\gamma\). The last coordinate \(K_{15}=-b_{15}\ne0\) and \(c_{15}=1-\gamma\) give \(\gamma=1/2\), and the second reverse active clock then has zero defect, so reverse \(\kappa\) is zero as well. Both ends have two distinct non-Gauss successors in their first three, by the fixed split-211 \(\sqrt2\) guard. Since only two extra labels exist, the forward pair of normalized clocks and the reverse pair are reflections of the same two labels under \(x\mapsto 2-x\). Their sums would add to \(4\). A zero-\(\kappa\) STAR sum is \(4\), and a zero-\(\kappa\) AP sum is \(5\pm3\sqrt2\); no two allowable sums add to \(4\). In this same residual slice, reverse \(\kappa=0\) is possible only when the last physical clock is Gaussian and the second and third reverse clocks are the two clean active outside labels. Indeed reverse \(\kappa=0\) needs both distinct exterior labels in the literal reverse first three. If the last physical clock were exterior then its reflected mate \(\gamma\) is the other exterior label (it cannot be the same, since \(1/2\) is Gaussian); its active row at the other reverse head would have zero reflected defect, contradicting its equal-defect pairing with the first physical stage \(g_1=1/2\).

**Dependencies.** The argument uses `SDIRK10-FIVE-GAUSS-CLOCKS.md`, `SDIRK10-FIVE-GAUSS-SIX-NUMERICAL-ABSCISSAE.md`, `SDIRK10-FIVE-GAUSS-LATE-OUTSIDER.md`, `SDIRK10-FIVE-GAUSS-TWICE-STRICT.md`, the tracked three-same proof, and the reusable signed cancelling-label packet `8c82531b`. There is no new exact computation or stage-count bound. In particular the exceptional dirty-output \(2+2\) branch and the possible nonzero nine-label \(K\)-cofactor with a non-Gaussian fourth-last stage remain distinct.


## Four physical outsiders: the dirty two-active-pair branch has at most two dirty Gaussian labels

**Result.** In the real strict fifteen-stage ordinary order-ten SDIRK chart with exactly five nonzero pooled clocks and four physical outsiders, suppose \(qG\ne0\). Then there are two active cancelling exterior pairs by the four-outsider census, and at most **two numerical Gaussian labels** carry an active nonzero quadratic defect. This excludes the three-dirty-Gaussian branch only. The \(qG=0\) chart, the lower dirty-label counts and the unrestricted 15–17 interval are unchanged.

### The equality census and the actual end heads

Normalize \(L=A_{\rm RK}/\gamma\), \(x=c/\gamma\), \(N=L-I\), \(g=Lx-x^2/2\), and \(\mu=J-I\) with \(J\) the primitive from zero. Let \(r\) count Gaussian labels with active dirty sites. The shared first two signed defect moments vanish at every Gaussian label. A positive dirty pool costs at least three active sites; the other Gaussian pools cost one each. Hence \(5+2r\le11\). If \(r=3\), equality holds: the eleven Gaussian sites are all active and have the fibre sizes \(3,3,3,1,1\). The true third powers (grade six, with degree-two marks on the three dirty Gaussian labels) pool to zero, since all exterior defect powers cancel. Vandermonde in the distinct nonzero defects makes each of the three dirty Gaussian triples an equal-defect dirty pair and a clean site. Every individual weight, including the four exterior weights, is therefore nonzero.

Use the actual ordinary weighted reflection, which applies to all-weighted width fifteen. Its clocks in original physical indexing are \(1-c\), with the same diagonal \(\gamma\), and its true normalized defect is \(s g\) on those coordinates for one nonzero scalar \(s\), by \(K\propto qG\). In particular each orientation has three Gaussian dirty labels. Its first-three \(\kappa\ne0\): otherwise \((X-I)g=0\) in that orientation would confine dirty labels to one clock. The first or last physical stage must be Gaussian if at most one outside label is dirty: both ends are dirty, their physical clocks are \(\gamma,1-\gamma\), and one exterior cannot be its own reflected clock because \(1/2\) is Gaussian. There cannot be two dirty exterior labels, since the tracked \(d=m=5\) quadratic/nonquadratic paired-boundary exclusions cover that possibility. Thus \(\gamma\) is Gaussian.

In either actual order a first-five window with no outsider is impossible. Exactly one would have all five defects dirty by the true one-outside bank. Its four Gaussian reads are at four different labels, or at three labels with an unequal dirty repeat (a repeat of the same \((x,g)\) is the actual strict duplicate in the one-outside bank). Both are impossible for the three paired Gaussian fibres. Thus the four physical outsiders split two at each end. A clean exterior clock can occur in an end's first three only as the third, in AP, and with the dirty exterior clock as the second: the first is Gaussian and the second defect \(\kappa/2\) is nonzero; the STAR third agrees with the second; a clean AP third requires
\[
 D_3(u)=4u^3-12u^2+3u+2=0,\qquad u=x_2-1 .
\]
If the second clock is Gaussian, \(u\) lies in the Gaussian splitting field of degree eight, which cannot contain a root of the irreducible cubic \(D_3\) (rational-root check).

If both outside pairs were clean, both end heads would therefore be entirely Gaussian. Whenever both end heads are all Gaussian, they are the true centered Gaussian progression with the same normalized clock and defect triples. Each dirty Gauss fibre gives its equal pair; comparing at the center gives \(s=1\), and then the endpoints require \(g_3=1/2\). This is the tracked incompatible quartic comparison in the six-numerical-clock signed proof: \(g_3-1/2=(2u/H)(u^4-5u^3+6u^2+u-2)\), while centered noncentral Gaussian \(u\) has minimal polynomial proportional to \(8u^4-80u^3+20u^2+60u+15\). Hence there is exactly one dirty exterior label \(\alpha\), and the other \(\beta\) is clean.

### At least one end head is entirely Gaussian

We show that \(\alpha\) cannot occur in both end heads. If both heads also contain \(\beta\), each is AP on the two given exterior labels, with \(\alpha\) second and \(\beta\) third. The forward and reflected equalities \(\beta=2\alpha-\gamma\), \(1-\beta=2(1-\alpha)-\gamma\) force \(\gamma=1/2\), so the two spacings are \(u,-u\). They cannot both satisfy \(D_3=0\), whose odd part is \(u(4u^2+3)\). If exactly one head also has \(\beta\), the other is a mixed head on \(\alpha\) and two Gaussian labels. Its literal affine relation makes \(\alpha\) belong to the Gaussian field, contradicting the irreducible \(D_3\) in the first head.

If neither contains \(\beta\), each mixed head with Gaussian \(\gamma\) and other Gauss \(\delta\) has exterior physical clock \(f(\gamma,\delta)\) with \(f=4\gamma-\delta\) in STAR, \((\gamma+\delta)/2\) in AP with outsider second, and \(2\delta-\gamma\) in AP with outsider third. Therefore \(f(\gamma,\delta)+f'(\gamma,\delta')=1\) for the two actual directions. The five Gauss numbers are \(1/2+\{0,\pm a,\pm b\}\) with \(1,a,b\) rationally independent. To see independence, over \(\mathbb Q(\sqrt{70})\) the two centered squares and their product are nonsquares, so simultaneous sign reversal is a field automorphism, and \(a/b\) is irrational by the distinct conjugate squares. The constant term of the shared-clock equality thus forces both ends AP: the coefficient sum of STAR is three, that of AP one.

Center the Gaussian offsets at \(g_0,d,d'\) for \(\gamma,\delta,\delta'\), respectively. If both AP slots are second, \(2g_0+d+d'=0\). A nonzero \(g_0\) would force \(d=d'=-g_0\) and \(\alpha=1/2\), impossible. If both slots are third, \(d+d'=g_0\), and \(g_0\ne0\) would make one of \(d,d'\) equal \(g_0\), duplicating the Gaussian head clock. Mixed slots give \(d+4d'=g_0\) up to exchanging ends; \(d'\ne0\) cannot be cancelled by coefficients of absolute value one, and \(d'=0,d=g_0\) is again duplicate. Hence \(\gamma=1/2\) and the same AP slot at both ends. The two spacings are opposite. At the Gaussian center the physical endpoints are the equal dirty pair, so \(s=1\). At the shared dirty exterior \(\alpha\) the resulting normalized defects must agree, contrary to \(\kappa(u)\ne\kappa(-u)\) in AP-slot-two. For AP-slot-three the difference of the two \(g_3\)'s has numerator proportional to \(u(u^6-28u^4+21u^2-4)\). Here the ordinary Gauss spacing \(u=2\delta-1\) satisfies \(63u^4-70u^2+15=0\); the even polynomial has remainder \((1362-5168u^2)/567\ne0\), since \(u^2\) is quadratic irrational. This completes the head comparison.

Thus one orientation has no early \(\alpha\), and no early \(\beta\) either by the clean-head rule. Take it to be forward. The two physical outsiders in its first five occupy rows four and five, one of each label: if they were the same exterior label, their equal actual defect and the first-four Vandermonde pivot (true \(\eta T/B\ne0\) for the Gaussian head and fresh exterior fourth) would duplicate the strict fifth row.

### The six exact comparisons

The forward centered progression is \(1,y=1+u,z=1+2u\), with \(\lambda=\gamma^{-1}=2+2u\) and the distinct noncentral Gauss \(u=1/(2\gamma)-1\). Let
\[
 H(a)=-2+a+4a^2-a^3,\quad k(a)=1+2a-a^2,\quad
 G_3(a)=-k(a)D_3(a)/(2H(a)).
\]
The three dirty Gaussian defects, in forward order, are \(1/2,k(u)/2,G_3(u)\). The reverse scale is \(s=1/(2G_3(u))\) because its first row is the actual original last row of clock \(z\), with dirty defect \(G_3(u)\). A reverse all-Gauss head was already excluded. If the reverse head contains only \(\alpha\) among the outsiders, its other Gaussian row is dirty: this is immediate in slot two or STAR, and a clean AP third is impossible since the mixed affine clock \(\alpha\) and hence its spacing belong to the Gaussian splitting field. Its local Gaussian clock is thus \(y\) or \(z\) by reflection of the three dirty Gaussian labels.

At \(y\), STAR or AP with Gaussian second compares the local \(k(u)/2\) to \(s k(u)/2\); AP with Gaussian third compares \(G_3(u/2)\) to \(s k(u)/2\). At \(z\), the respective local fits are \(k(2u)/2\) and \(G_3(u)\), each required to equal \(s/2\). Thus one of
\[
 2G_3(u)-1,\qquad 4G_3(u)G_3(u/2)-k(u),\qquad
 2G_3(u)k(2u)-1,\qquad 4G_3(u)^2-1
\]
would vanish. Their primitive numerators, reduced modulo the minimal quartic of \(u\), are all nonzero, with unit coefficient denominators at the actual \(u\).

In the remaining reverse head both \(\alpha,\beta\) are early, necessarily the AP clean-third case. For its spacing \(t\), \(D_3(t)=0\) and \(t\) has degree three over the degree-eight Gaussian splitting field. Its original clean exterior clock is \(w=\lambda-(1+2t)=1+2u-2t\). In the actual Gaussian forward head write \(U=2X-1-X^2/2+(3u-2)(X-1)(X-1-u)/H(u)\), \(m=\mu U\). If the clean \(\beta\) is physical fourth, the true \(B(w)g_4=m(w)\) gives \(m(w)=0\). If it is fifth, the dirty exterior fourth pays the literal \(V\) pivot, so \(F_4=GE_2\). The true \(f=g-U\) vanishes through the first three; \(N f\) then vanishes through fourth, and \(N^2 f\) is zero at fifth. Its scalar model is \(-\mu m\); the true \(F_4\) error at that clean stage vanishes. Hence \((\mu m)(w)=0\). Reduce \(H(u)m(1+2u-2t)\) and \(H(u)(\mu m)(1+2u-2t)\) modulo \(D_3(t)\). The primitive remainders modulo the Gauss quartic of their \(t^2\) coefficients are \(32u^3+72u^2-124u+1\) and \(281u^3-364u^2+82u-49\), both nonzero. Neither degree-less-than-three remainder can vanish at the actual \(t\). This completes the \(r=3\) exclusion.

Run the [exact checker](sdirk10-four-outsiders-dirty-two-pairs-three-gaussian-labels-check.py) with `python -B`, assertions enabled, and SymPy. Independent replay reproduced the expected stdout (SHA-256 `f63746eb25df552bf84a098f01638797fdec2033c39f8af58cefe9720c5c2e51`). It checks four actual mixed-head fits and two coefficient tests.


## Four outsiders: no dirty-output tableau with zero dirty Gaussian labels, or with one and at most one dirty outside pair

**Scope.** Real strict width-fifteen SDIRK, ordinary rooted order at least ten, exactly five nonzero pooled clocks and exactly four physical outsiders. Suppose \(qG\ne0\). The shared census leaves two active outside pairs with equal true defect within each pair. Write \(r\) for the number of Gaussian labels with an individually weighted nonzero quadratic defect. Then \(r=0\) is impossible, and \(r=1\) is impossible if zero or one of the two exterior labels is dirty. This does not treat \(r=1\) with both exterior pairs dirty, \(r=2\), or \(qG=0\).

Use \(L=A_{\rm RK}/\gamma,\ x=c/\gamma,\ X=\operatorname{diag}x,\ Y=\lambda I-X,\ \lambda=1/\gamma,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ N=L-I,\ M=XL-LX-L^2,\ K=qM\), with \(\mu=J-I\) integrating from zero. The saturated identities give \(qL=qY,\ K=\nu qG\) with \(\nu\ne0\). On the consecutive active reverse suffix the true reflected defect is \(\widehat g=-K/(2b)\), one fixed nonzero multiple of original \(g\) on those physical coordinates. The last two are active and distinct, and a dead reverse third deletes by the genuine zero \(\lambda(1),\lambda(\widehat x)\) moments with \(K_i=0\). The true first three reverse clocks are distinct. Only this active suffix is used. No dead Gaussian weight is divided out. Forward and reverse \(\kappa=0\) would confine original weighted dirty labels to a single numerical clock: in reverse use \(K(Y-I)=\widehat\kappa KN\); in forward use the true \((X-I)g=\kappa Ng\).

### No dirty Gaussian label

The last physical weighted read has \(K_{15}=-b_{15}\ne0\), so its physical clock is outside. Its original first-clock mate \(\gamma\) is also outside, necessarily the other outside label: the same would mean the Gaussian center \(1/2\). All exterior sites are active and \(g_1=1/2\), so both exterior labels are dirty. The actual reverse \(\widehat\kappa\ne0\). Its second clock must therefore be the other outside label (all active Gaussian reads are clean). Its third is Gaussian and clean, hence AP: the STAR third would have the same nonzero defect as the second. The reverse gap is \(t=\lambda-2\); the physical reflected third clock is \(\gamma(1+2t)=2-3\gamma\). Thus \(\gamma,t\) belong to the degree-eight Gaussian splitting field. A clean AP third requires \(D_3(t)=4t^3-12t^2+3t+2=0\). The rational-root check makes \(D_3\) irreducible over \(\mathbb Q\), so it has no root in that field of degree a power of two. Contradiction.

### One dirty Gaussian label and two clean outside pairs

Only one Gaussian numerical label supports \(K\), namely the original last clock (since \(K_{15}\ne0\)); this makes the endpoints Gaussian and the true reflected second defect zero, so \(\widehat\kappa=0\). Its second and third clocks are both outside by the split-211 \(\sqrt2\) guard for the two actual \(\kappa=0\) formulae. In the already proved four-outsider census, forward \(\kappa\ne0\) in the dirty-output branch: otherwise the single \(K\) clock would force \(\gamma=1/2\), and the forward/reverse zero-\(\kappa\) head sums on the same two active outside labels could not add to \(4\).

Consequently forward second is Gaussian (its nonzero defect cannot be on an active clean outsider). Third cannot be outside clean either: STAR third has the nonzero second defect; AP would force the irreducible \(D_3\) at a spacing in the Gaussian field. The first-three forward head is the actual centered Gaussian progression, with noncentral \(\gamma\), normalized clocks \(1,1+u,1+2u\), \(u=1/(2\gamma)-1\). There must be at least one early outsider, and exactly one is impossible by the prior true one-outside first-five theorem (all its defects nonzero). Thus fourth is a clean outsider. Transforming the reverse zero-\(\kappa\) labels \(2\pm\sqrt2,\ 2\mp\sqrt2\) or \(2\pm\sqrt2,3\pm2\sqrt2\) back by \(X=\lambda-Y,\ \lambda=2+2u\), its possible values are \(w=2u-s\) or \(2u-1-2s\), \(s^2=2\).

The true fourth fit gives \(m(w)=(\mu U)(w)=0\), where \(U\) is the genuine centered first-three interpolant. Multiply by \(H(u)=-2+u+4u^2-u^3\) and reduce in \(s\) modulo \(s^2-2\). The coefficients of \(s\) after reduction of \(u\) by \(8u^4-80u^3+20u^2+60u+15\) are proportional to
\[
 -1036u^3+664u^2+493u+143,\qquad
 -946u^3+904u^2+91u+158,
\]
both nonzero of degree at most three. The quartic is the minimal polynomial of the noncentral Gaussian ratio. Also \(\sqrt2\) is not in the Gaussian splitting field (the Gauss quintic splits simply at 211 and \(2\) is nonsquare there). Thus the actual necessary fourth equation fails even if its constant coefficient vanishes. No reverse higher-order stage formula is used.

### One dirty Gaussian label and one dirty exterior pair

Let \(\alpha\) be the dirty exterior label and \(\beta\) the clean exterior label. There are two weighted dirty numerical labels in all, so both \(\kappa,\widehat\kappa\ne0\). The endpoints are Gaussian. Indeed if the original first clock were outside it would be the dirty \(\alpha\), but the terminal \(K\ne0\) forces a distinct dirty non-Gauss mate \(1-\gamma\), which cannot be \(\beta\); a Gaussian mate would itself force \(\gamma\) Gaussian. The literal reverse second nonzero defect cannot be at another Gaussian label because the sole dirty Gaussian is the last clock; hence its clock is \(\alpha\) in unreversed coordinates. Reverse third, distinct from the first two, is clean. It cannot be another Gaussian: the true clean AP third would give \(D_3(t)=0\) with \(t=(\widehat x_3-1)/2\) in the Gaussian field (STAR is nonzero). Thus reverse third is \(\beta\), AP with spacing \(D_3(t)=0\). In original normalized coordinates the precise values are \(\alpha=\lambda-1-t,\ \beta=\lambda-1-2t\). The actual cubic \(t\) has degree three over the degree-eight Gaussian splitting field.

Forward first-three must be Gaussian. Just one exterior there would be a literal mixed STAR/AP head: its two known Gaussian abscissae determine that exterior clock by a rational affine formula. Either equality to \(\lambda-1-t\) or \(\lambda-1-2t\) puts \(t\) in the Gaussian field, impossible. If both exterior labels lie in the original first three, \(\kappa\ne0\) makes the clean \(\beta\) the third (an actual clean third is AP). The shared two AP equations \(\beta=2\alpha-\gamma\) and \(1-\beta=2(1-\alpha)-\gamma\) in physical coordinates give \(\gamma=1/2\), then two opposite gaps for \(D_3\), impossible because its odd part is \(t(4t^2+3)\). This did not presume that any early Gaussian is active.

Use the real centered Gaussian forward head with \(u\) as above. Both early outsiders would have to occupy rows four/five; the clean \(\beta\) at \(w=1+2u-2t\) pays \(m(w)=0\) when fourth. When fifth, fourth is the dirty fresh \(\alpha\), and the true fourth fit and \(\eta T\ne0\) give a full first-four \(V\) with \(F_4=GE_2\). The literally zero \(N^2(g-U)\) read on clean fifth pays \((\mu m)(w)=0\) as in the reviewed \(r=3\) reduction. Both equations are already excluded by the nonzero quadratic-in-\(t\) residues of the exact \(r=3\) proof: the \(t^2\) coefficients of \(H m(w)\), \(H\mu m(w)\) after \(D_3(t)\) reduction have primitive Gauss-quartic remainders \(32u^3+72u^2-124u+1\) and \(281u^3-364u^2+82u-49\).

Thus only a single early physical outsider is possible, necessarily the dirty \(\alpha=\lambda-1-t\) in row four or five; the local one-early theorem makes all five defects nonzero, so the clean \(\beta\) cannot be sole early. Use the **unchanged** genuine first-four and padded fifth-row provider. At split prime 10079, the five Gauss nodes are \(613,2326,5040,7754,9467\), and \(D_3\) has three simple roots \(3830,7266,9065\). The possible fixed ordered pairs \((\gamma,t)\) therefore reduce among four noncentral Gauss \(\gamma\)'s and those three roots. All fixed inverses in the existing forward provider are checked, and \(\alpha\) retains a distinct residue from every Gaussian label in all roles. With \(\alpha\) fourth, test all five Gaussian fifth choices (60); with \(\alpha\) fifth, test the two legal fresh Gaussian fourth choices (24). The exact padded residual cut is nonzero at every role, with products \(9390,5935\). Any Gaussian fifth repeat of a preceding clock uses the single exact old duplicate deflation, never a modular collision; the pole \(t\) was algebraic and paid before reduction. No hypothetical raw defect is reduced. This closes the one-dirty-exterior branch without a later-tap solve.

Run the [exact checker](sdirk10-four-outsiders-one-dirty-gaussian-small-exits-check.py) with `python -B`, passing `sdirk10-five-gauss-width15.py` as its sole argument. It reads the shared helper definitions and uses SymPy. Independent replay against the current runner reproduced the expected output (SHA-256 `a970d41f633894311475d4221cc5df5ef41235c895cc226d6bc78ed3192e5c12`). The clean-fourth and clean-fifth identities used above were established independently of the number of dirty Gaussian abscissae.
