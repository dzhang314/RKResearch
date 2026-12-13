# Strict SDIRK of order ten: two vanishing quadratic stage defects are impossible at fifteen stages

**Theorem.** Let a lower triangular Runge–Kutta tableau over a characteristic-zero field have one common nonzero diagonal $\gamma$ and classical rooted-tree order at least ten. If exactly two entries of the quadratic stage defect vanish, at least sixteen stages are necessary. There are no assumptions on signs, distinct abscissae, or nonzero output weights.

**Scope.** This excludes one case at fifteen stages. It does not raise the unconditional lower bound of fifteen, prove existence at sixteen, or narrow the real interval 15–17. The argument below is a written proof with a finite exact arithmetic certificate, not a Lean theorem.

**Idea.** At fifteen stages the order conditions leave just enough room to represent the weight vectors and their duals. The two zero entries would force a unique zero output weight at a third stage. Once its abscissa is determined, the first three and last three rows impose incompatible conditions on a single affine polynomial. No complete tableau needs to be solved for.

## 1. Which spaces can be supported on the two coordinates?

Use column vectors, and set
\[
\begin{aligned}
\mathbf c&\coloneqq A\mathbf 1, & C&\coloneqq\operatorname{diag}(\mathbf c),&
 B&\coloneqq\operatorname{diag}(\mathbf b),\\
\mathbf g&\coloneqq A\mathbf c-\tfrac12 C\mathbf c, &
G&\coloneqq\operatorname{diag}(\mathbf g),&
M&\coloneqq CA-AC-A^2 .
\end{aligned}\tag{1}
\]
Let $E_j$ be the span of the actual Butcher weight vectors of trees of order at most $j+1$. Evaluate the same expressions formally by starting at the constant $1$, replacing componentwise products by products, and replacing $A$ by the primitive
\[
 (Jf)(x)\coloneqq\int_0^x f(t)\,dt .
 \tag{2}
\]
All integrals here are polynomial operations over the field. Say a vector represents $f$ at grade $j$ if it has such a linear combination with polynomial $f$ at that grade. Let $F_j$ consist of the vectors admitting a representation of the zero polynomial. A vector need not have a unique representative. Every element of $E_j$ is of the form $f(\mathbf c)+\mathbf z$ with $\deg f\le j$, $\mathbf z\in F_j$. The order conditions state that $\mathbf b^\top \mathbf v=\int_0^1 f$ through grade nine. They apply to products as well if the grades sum to at most nine.

Since $xJ-Jx-J^2=0$, both $ME_{j-2}$ and $GE_{j-2}$ belong to $F_j$. The triangular matrix $M$ has diagonal $-\gamma^2$. Pairing the first $\min(j+1,10-j)$ powers of $\mathbf c$ against the corresponding weighted powers gives an invertible Hilbert matrix and kills $F_j$. Thus
\[
 \dim E_j\ \ge\ \dim F_j+\min(j+1,10-j)
 \ \ge\ \dim E_{j-2}+\min(j+1,10-j).
 \tag{3}
\]
Take negative grades as zero. Through grades 0–9 the resulting lower bounds are
\[
             1,2,4,6,9,11,13,14,15,15.
\]
Thus at least fifteen stages are necessary. Suppose there are fifteen. Since the final bound on *each* parity is fifteen, every inequality in (3) is sharp; in particular $F_j=ME_{j-2}$.

Write $i<j$ for the two **physical** indices with $g_i=g_j=0$, and set
\[
 a\coloneqq c_i,\qquad b\coloneqq c_j,\qquad
 U\coloneqq\ker G=\operatorname{span}\{\mathbf e_i,\mathbf e_j\}.
 \tag{4}
\]
The scalars $a,b$ are not sorted by value. Identify rows with their transposes for intersections, and write
\[
 k_m\coloneqq\dim(E_m\cap U),\qquad
 k'_m\coloneqq\dim(BE_m\cap U).
 \tag{5}
\]
We will prove $k_3=0$, $k_4=1$ and $k'_3=1$.

First $k_2=k'_2=0$. For a vector of grade two supported there, before or after multiplying by $B$, its representing polynomial $f$ satisfies
$\int_0^1 (x-a)(x-b)f(x)P(x)\,dx=0$ for every $\deg P\le5$. The degree-four Hilbert pairing forces $f=0$; $F_2$ is spanned by $\mathbf g$, which vanishes on the two coordinates. Consequently $F_3=GE_1$ and $F_4=GE_2$ by dimension, both zero at $i,j$.

Multiplication by $B$ is injective on $E_4$. Indeed, if $B\mathbf v=0$ then moment detection puts $\mathbf v\in F_4$, so $\mathbf v=G\mathbf u$ with $\mathbf u\in E_2$. Now $B\mathbf u\in U$ implies $B\mathbf u=0$ by $k'_2=0$. Detection again gives $\mathbf u\in F_2$. But $B\mathbf g\ne0$: otherwise at most two weights could be nonzero, contradicting the rank-five moment matrix. Hence $\mathbf u=0$.

For $m=3,4$ the order conditions now imply
\[
 (BE_m)^\top M=\operatorname{Ann}(E_{7-m}),\qquad
 (BE_m)^\top G\subseteq\operatorname{Ann}(E_{7-m}).
 \tag{6}
\]
Indeed both products annihilate those columns, and the first has the full required dimension by invertibility of $M$ and injectivity of $B$ on $E_4$. The rank of the restriction of this annihilator to $U$ is $2-k_{7-m}$. It is at least $k'_m$ by invertibility of the two-by-two principal block of $M$; it is at most $k'_m$ by the second inclusion and rank-nullity. Thus $k'_m=2-k_{7-m}$.

Let $L_5$ be the monic shifted Legendre polynomial of degree five:
\[
 L_5(x)\coloneqq x^5-\tfrac52x^4+\tfrac{20}9x^3-\tfrac56x^2+\tfrac5{42}x-\tfrac1{252}.
 \tag{7}
\]
It has five simple roots, none at $0$ or $1$. A nonzero vector in $E_3\cap U$ or $BE_3\cap U$ must have a cubic profile $f$ with $(x-a)(x-b)f$ proportional to $L_5$: test against all four-degree polynomials and use that $F_3$ vanishes on $U$. Thus $a,b$ are distinct roots. Such a vector cannot lie on a single axis, by the same argument with a single linear factor. In particular $k'_3\le1$. If $k_3>0$, the vector and its product by $C$ span $U$ in $E_4$, giving $k'_3=0$ by (6). This contradicts injectivity of $B$ on $E_3$. Therefore $k_3=0$ and $F_5=GE_3$ vanishes on $U$.

It remains to rule out $k_4=2$. In that case $\mathbf e_j$ has a polynomial $f$ of degree at most four satisfying $(x-b)f\propto L_5$ by the same moment calculation. As $F_4$ vanishes on $U$, $f(a)=0$ and $f(b)=1$, so $a,b$ are distinct roots. Since $F_5$ vanishes there too, triangularity would give $0=(A\mathbf e_j)_i=(Jf)(a)$. For every directed pair of distinct roots the certificate below checks
\[
 \int_0^a \frac{L_5(x)}{x-b}\,dx\ne0 .
 \tag{8}
\]
This proves the claim: $k_4=1$ and $k'_3=1$.

## 2. One zero output weight determines the affine relation

Because $k_3=0<k'_3$, some output weight is zero. Every such coordinate vector belongs to $\operatorname{Ann}(BE_4)=F_5=GE_3$ by dimension and orthogonality. If $G\mathbf u$ is such a coordinate vector, $\mathbf u\in E_3$, then $B\mathbf u\in U$. Injectivity on $E_3$ and $k'_3=1$ allow at most one such coordinate. Denote its index by $\ell$. Neither $i$ nor $j$ can be $\ell$, since $F_5$ vanishes there.

Normalize the representative of the supported row in $(BE_3)^\top$ by setting
\[
 r(x)\coloneqq\frac{L_5(x)}{(x-a)(x-b)},\qquad
 \mathbf v\coloneqq r(\mathbf c)+G(\alpha\mathbf1+\beta\mathbf c)
 \quad\text{with}\quad B\mathbf v\in U\setminus\{0\}.
 \tag{9}
\]
Here $F_3=GE_1$. The vector $\mathbf v$ is supported at $i,j,\ell$ with respective values $r(a),r(b),\eta$, all nonzero since $k_3=0$. Thus all rows except these three satisfy an affine relation between $r(c_m)/g_m$ and $c_m$.

The reverse primitive is $(J^*f)(x)\coloneqq\int_x^1 f(t)\,dt$. The row $\mathbf v^\top BA-\mathbf b^\top (J^*r)(C)$ annihilates $E_5$ by polynomial integration in the two possible orders. Now $\operatorname{Ann}(E_5)=(BE_2)^\top G$, since both have dimension four by $k'_2=0$. This row vanishes at $j$. Only the diagonal contributes there to $\mathbf v^\top BA$, so
\[
 \gamma=\frac{(J^*r)(b)}{r(b)} .
 \tag{10}
\]
At $i$, $A\mathbf v$ and $AC\mathbf v$ have their exact polynomial values since $F_4,F_5$ vanish there. Consequently
\[
 \begin{aligned}
 D&\coloneqq (Jr)(a)-\gamma r(a)=A_{i\ell}\eta,\\
 N&\coloneqq (J(xr))(a)-\gamma a r(a)=c_\ell A_{i\ell}\eta .
 \end{aligned}
 \tag{11}
\]
For $a+b=1$, $r(1-x)=-r(x)$ gives $D=0$, but the certificate gives $N\ne0$. Otherwise it gives $D\ne0$ and $d\coloneqq N/D\ne\gamma$. Hence $\ell<i$ and $c_\ell=d$. In particular $\ell\ne1$.

We need three nonzero-defect rows at each end. On the prefix through $i$, the three rows $\mathbf e_i^\top A^k$, $k=0,1,2$, read the columns $\mathbf c^{\odot t}$, $t=0,1,2$, as $a^{t+k}t!/(t+k)!$, and kill $\mathbf g$ because $F_4$ vanishes there. The determinant is $-a^6/72$ and $g_1=\gamma^2/2\ne0$, so $i\ge4$. On the suffix from $j$ the rows $\mathbf b^\top(I-C)^t$ against $A^k\mathbf e_j$ have the same matrix with $1-b$ replacing $a$, multiplied by $b_j\ne0$. This follows as in (10), since the differences from the reverse primitive formulas annihilate $E_5$. The nonzero row $\mathbf b^\top G$ kills all three columns on this suffix: its product by $A^k$ annihilates $E_5$, and $b_{15}g_{15}\ne0$. Indeed $b_{15}\ne0$ by deleting a zero-weight last stage against (3), and $\mathbf b^\top G$ and $\mathbf b^\top M$ are nonzero elements of the same one-dimensional $\operatorname{Ann}(E_7)$. Therefore the suffix has at least four rows. The last three rows have nonzero weights as well, by $\ell<i<j$.


## 3. The outer three rows allow only a few slopes

We use the same argument at either end. First consider the leading three rows. Let $S\coloneqq A-\gamma I$. The first two abscissae differ, since otherwise the first two rows would agree on every weight vector and $E_8$ could not be full. Thus $\mathbf g,S\mathbf g$ are independent on the first two coordinates and span $F_3$. The vector $[A,M]\mathbf1$ belongs to $F_3$ and vanishes at the first two coordinates because $A,M$ have constant diagonals. Hence it vanishes everywhere. Set
\[
 u\coloneqq(c_2-\gamma)/\gamma,\quad
 w\coloneqq(c_3-\gamma)/\gamma,\quad
 t\coloneqq A_{32}/\gamma,\quad
 \kappa(X)\coloneqq1+2X-X^2,\quad H(X)\coloneqq-2+X+4X^2-X^3.
 \tag{12}
\]
Directly $g_2/g_1=\kappa(u)$, $g_3/g_1=\kappa(w)+2tu$. Comparing the first two coordinates in $F_3$ gives $(C-\gamma I)\mathbf g=\kappa(u)S\mathbf g$. The two identities at the third coordinate say
\[
 tu(2u-w)=0,\qquad w(\kappa(w)+2tu)=\kappa(u)(w+t(\kappa(u)-1)).
 \tag{13}
\]
If $t=0$, $w=0$ or $w=u$ would duplicate a preceding row, so $w=2-u\ne0,u$ and $g_3/g_1=\kappa(u)$. Otherwise $w=2u$ and $tH(u)=2u(3u-2)$; $H(u)$ cannot vanish since $u\ne0$ and $H(2/3)=4/27$.

**Why the same equations apply at the other end.** On the last three physical indices only, transpose the principal block of $A$, conjugate it by the nonzero weights as $B^{-1}A^\top B$, and reverse the three indices. Use hats for this local triangular block. It is not necessary to define the transpose through the zero weight. Its row sums are $1-c_m$ in reversed order since $\mathbf b^\top A=\mathbf b^\top(I-C)$ by testing against $E_8$. Its commutator $\widehat M$ is the weighted transpose of the corresponding block of $M$. Hence its quadratic residual, $-\widehat M\mathbf1/2$, equals $\mathbf g/\tau$ on the suffix in reversed order, where $\tau\coloneqq g_{15}/g_1$, by the proportionality of $\mathbf b^\top G$ and $\mathbf b^\top M$.

To exclude a duplicated reflected row, consider the spaces of rows generated by $\mathbf b^\top$ followed by words of length at most $j$ in $A,C$. Their dimensions obey (3) as well: multiply the earlier rows by $M$ on the right, then add the indicated weighted powers of $C$. The first summand kills those clock columns by the order conditions, as $M$ produces zero polynomial and subsequent letters preserve zero. Thus the rows span the entire dual space by grade eight. Restricting them to the last three coordinates uses just the last three rows and columns of $A,C$. A duplicated row of the reflected three-stage calculation would force a fixed proportionality between two coordinates of all those words, which is impossible.

Finally $\operatorname{Ann}(E_6)$ has dimension two. It contains $\mathbf b^\top M,\mathbf b^\top MS$, independent on their last two coordinates by the nonzero reflected first gap. It also contains $\mathbf b^\top[A,M]$ and $\mathbf b^\top M(I-C)$. The former is zero on its last two coordinates and so vanishes. The latter lies in the indicated span, so comparison on the same two coordinates gives the reflected analogue of $(C-\gamma I)\mathbf g=\kappa(u)S\mathbf g$. This proves (13) at both ends, including the restrictions on the two cases.

To use the affine relation (9), set
\[
 P(X)\coloneqq r(\gamma(1+X)),\qquad
 \widetilde P(X)\coloneqq r(1-\gamma(1+X)),\qquad
 L\coloneqq 1/\gamma-2 .
 \tag{14}
\]
Both constant terms are nonzero by the certificate. Since (9) holds at the active endpoints, there is a single scalar $h$ such that at each active row with nonzero $g_m$,
\[
 P(x_m)=\frac{g_m}{g_1}P(0)(1+h x_m),\qquad
 x_m\coloneqq(c_m-\gamma)/\gamma .
 \tag{15}
\]
In the reflected coordinate $X=L-x_m$ the slope is $\widetilde h=-h/(1+Lh)$; the denominator cannot be zero by (15) at the last row.

For a cubic $P(X)=p+xX+yX^2+zX^3$ (here $p$ is the constant coefficient), define
\[
\begin{aligned}
 K(X)&\coloneqq x-2p+(y+p)X+zX^2,\\
 T(X)&\coloneqq 4x-2y-6p+(-8x+5y-6z+15p)X\\
 &\qquad{}+(3x-4y+7z-10p)X^2+2(y+2z+p)X^3,\\
 F_P(Y)&\coloneqq\operatorname{Res}_X(T(X),K(X)-pY\kappa(X)),\\
 V(Y)&\coloneqq(1+LY)^3 F_{\widetilde P}\bigl(-Y/(1+LY)\bigr).
\end{aligned}
\tag{16}
\]
The Sylvester determinant defining $F_P$ has just three rows affine in $Y$, so $F_P$ and $V$ have degree at most three.

If both the second and third rows are active, (15) gives $K(u)=ph\kappa(u)$. For $t=0$ the third row then requires $w(w-u)(y+p+2z)=0$, impossible since the certificate checks $y+p+2z\ne0$. For $t\ne0$ the third row requires
\[
 H(u)\kappa(u)P(2u)
 -\bigl(H(u)\kappa(2u)+4u^2(3u-2)\bigr)
       \bigl(p\kappa(u)+2uK(u)\bigr)
 =2u^2\kappa(u)T(u)=0 .
 \tag{17}
\]
Thus $T(u)=0$ and $F_P(h)=0$. The last three rows are always active. Applying this to $\widetilde P$ gives $V(h)=0$ in every case.

* For $\ell\ge4$, the certificate gives a nonzero degree-three-by-three Sylvester determinant of $F_P,V$, so no common $h$ is possible.
* For $\ell=2$ the first gap is fixed at $u_0\coloneqq d/\gamma-1$. The third row alone gives (15) with $(x_m,g_m/g_1)$ equal to either $(2-u_0,\kappa(u_0))$ or $(2u_0,\kappa(2u_0)+4u_0^2(3u_0-2)/H(u_0))$.
* For $\ell=3$ the third gap $w=u_0$ fixes the second gap at $u=2-u_0$ or $u=u_0/2$. The second row alone gives (15) with $(x_m,g_m/g_1)=(u,\kappa(u))$.

In each of the four single-row alternatives the certificate verifies that (15) determines $h$ and $V(h)\ne0$. This exhausts all physical positions of the zero weight.

## 4. Why one finite calculation proves the inequalities in characteristic zero

Every scalar tested after (7) is a rational expression in two **ordered** roots of one fixed rational polynomial. Work in the splitting field of $L_5$ over the rationals. Each root is integral over the localization of the integers at 269 since $L_5$ is monic with denominators prime to 269. Reduce at a prime over 269. All five roots reduce to distinct roots because
\[
 L_5(X)\equiv(X-46)(X-74)(X-135)(X-196)(X-224)\pmod{269}.
\]
Thus every directed pair reduces to one of the twenty checked pairs. Reflection is preserved in both directions by distinctness of the reductions and $L_5(1-X)=-L_5(X)$. Any inverse used in the certificate is taken only after a nonzero reduction. Every nonzero reduced result therefore certifies nonvanishing for the original algebraic quantity in every characteristic-zero field containing the pair. We never reduce unknown tableau entries or assume the method itself descends to a finite field.

Run `python3 check.py`, using Python 3.8 or later without optimization. The certificate uses only integer arithmetic. It checks (8), verifies the two third-row expansions over the integers by linearity in $p,x,y,z$ and interpolation in $u$, and uses fixed-size Sylvester matrices, not floating-point root estimates. Interpolation in (16) uses four values because the degree in $Y$ is at most three; the transformed $V$ is evaluated homogeneously, with no division by a candidate slope. The log gives $(a,b)$, then either `mirror` with $\gamma,N$, or `other` with $\gamma,D,d,\operatorname{Res}(F_P,V)$ and the four single-row evaluations of $V$. The same checks are repeated at the independent split prime 1997. One prime suffices.

### Relation to prior work

The proof above is self-contained apart from elementary linear algebra, polynomial integration and ordinary facts about reduction in a number field. At the audited revision the relevant earlier arguments are:

* [Nonsingular parity recurrence](../../lean/RKCert/ReviewedNative/NonsingularDIRKStageFloor.lean) and [all-order formula](../../lean/RKCert/ReviewedNative/NonsingularDIRKQuadraticFloor.lean): (3).
* [Saturated weighted mirror duality](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md): the two ends of the tableau. Only the last three weights are inverted here.
* [SDIRK8, two zero-defect stages](../sdirk-eight-two-zero-line/README.md): the support-dimension argument and the position of the zero output weight.
* [SDIRK8, one zero-defect stage](../sdirk-eight-singleton-exclusion/README.md): compatibility of slopes of an affine relation on a cubic. At order ten it is a pair of zero-defect stages, not a singleton, that leaves a cubic after removing the Gauss roots.
