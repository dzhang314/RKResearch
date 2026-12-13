# One vanishing quadratic stage defect at the strict SDIRK10 floor

**Result.** Over a characteristic-zero field, the existence of a 15-stage order-at-least-ten strict SDIRK tableau with exactly one vanishing quadratic stage defect reduces to two polynomials of weighted degrees four and seven, followed by chronological linear tests. Its common diagonal is one of the three Gauss half-weights, not a search parameter. The fourteen other stages fall into either **seven** or **nine through fourteen** distinct abscissae. No signs or distinct abscissae are assumed.

This is an exact feasibility reduction, not an exclusion of this defect count. It does not narrow the unrestricted real interval 15–17. The argument is written mathematics, not yet a Lean certificate.

## 1. Locate the zero stage and determine its diagonal

Let $\mathbf c=A\mathbf 1$, $C=\operatorname{diag}(\mathbf c)$, $B=\operatorname{diag}(\mathbf b)$, and set
\[
 \mathbf g\coloneqq A\mathbf c-\tfrac12 C\mathbf c,\qquad
 G\coloneqq\operatorname{diag}(\mathbf g),\qquad
 M\coloneqq CA-AC-A^2 .
 \tag{1}
\]
Take $\gamma$ to be the common nonzero diagonal. Let $i$ be the unique physical index with $g_i=0$, $a=c_i$, and $U=\ker G=K\mathbf e_i$.

Let $E_j$ be the span of Butcher weight vectors of order at most $j+1$. In any linear combination representing a vector, one may replace coordinate multiplication by polynomial multiplication, $\mathbf1$ by $1$, and $A$ by the polynomial primitive $Jf(x)=\int_0^x f(t)\,dt$. Call the resulting polynomial a representative at grade $j$, and let $F_j$ be the vectors represented by zero. A vector may have more than one representative. Order ten pairs a vector with representative $f$ against $C^k\mathbf b$ by $\int_0^1 x^kf(x)\,dx$ if $j+k\le9$. The product rule gives the corresponding pairings of two arbitrary represented vectors.

Both $ME_{j-2}$ and $GE_{j-2}$ lie in $F_j$. For the former use $xJ-Jx-J^2=0$; for the latter use the zero representative of $\mathbf g$. The lower triangular matrix $M$ has diagonal $-\gamma^2$. The first $\min(j+1,10-j)$ clock-moment probes separate that many independent clock polynomials modulo $F_j$, by an invertible Hilbert matrix. Thus, with negative grades zero,
\[
 \dim E_j\ge\dim F_j+\min(j+1,10-j)
             \ge\dim E_{j-2}+\min(j+1,10-j).
 \tag{2}
\]
The lower dimensions are $1,2,4,6,9,11,13,14,15,15$. Both parities reach the width, so equality holds throughout and $F_j=ME_{j-2}$. Also $F_j$ is exactly the kernel on $E_j$ of the indicated clock-moment probes: their rank is the same Hilbert rank, since every degree-$j$ polynomial representative gives the corresponding moment vector. In particular the vectors $L_{10-j}(\mathbf c),\ldots,L_j(\mathbf c)$ are in $F_j$, where $L_k$ denotes the monic shifted Legendre polynomial of degree $k$ (and the list is empty when its first index exceeds its last).

**First supported grade.** If a vector in $E_j$ for $j\le3$ is supported just at $i$, its representative $f$ satisfies $\int_0^1(x-a)f(x)P(x)\,dx=0$ for every $P$ of degree at most five. Thus $f=0$. At grade one this already gives $E_1\cap U=0$ because $F_1=0$. Hence $G$ is injective on $E_1$, so $GE_1=F_3$ by (2), and $F_3$ vanishes at $i$. This proves $E_3\cap U=0$. It follows that $F_4=GE_2$ and $F_5=GE_3$; every order-through-six weight vector has its exact polynomial value at $i$. If $E_4\cap U=0$, then $F_6=GE_4$ would vanish at $i$ as well. But $L_4(\mathbf c),L_5(\mathbf c)\in F_6$, and the two consecutive Legendre polynomials have no common root. Thus $\mathbf e_i\in E_4$.

**All weights are nonzero.** For $v\in E_2$ with $Bv$ supported at $i$, the preceding scalar tests, now applied to $Bv$, show that $v\in F_2=K\mathbf g$, so $Bv=0$. Also $B\mathbf g\ne0$: otherwise only the single weight at $i$ could be nonzero, contradicting the rank-five moment matrix. If $v\in E_4$ and $Bv=0$, then $v\in F_4=GE_2$; writing $v=Gu$ gives $Bu$ supported at $i$, hence $Bu=0$ and $u\in F_2$. Thus $u=0$ and $B$ is injective on $E_4$. For $w\in E_3$ the row $w^\top BM$ annihilates $E_4$ by order and the zero representative of $M$. Hence $BE_3$ cannot contain $\mathbf e_i$: its row $ \mathbf e_i^\top M$ would not annihilate $\mathbf e_i\in E_4$. Finally $\operatorname{Ann}(BE_4)=F_5=GE_3$ by equality of dimensions and ordinary pairing. Each silent coordinate axis would be in $F_5$; if $\mathbf e_\ell=Gu$ with $u\in E_3$ were such an axis, then $Bu\in U$, forcing $Bu=0$ and $u=0$. This is impossible.

**Gauss abscissa and mass.** A representative $f$ of $\mathbf e_i$ at grade four has $f(a)=1$. Multiplying the clock tests by $x-a$ shows that $(x-a)f(x)$ is a nonzero multiple of $L_5(x)$. Thus $a$ is a root of $L_5$, and
\[
 r(x)\coloneqq\frac{L_5(x)}{x-a},\qquad
 r(\mathbf c)-GQ(\mathbf c,\mathbf g)=r(a)\mathbf e_i
 \tag{3}
\]
for a polynomial $Q(x,z)$ of weighted degree at most two (weights $1,2$). Here $E_2$ is the evaluation of $1,x,x^2,z$ at the pairs. The weight $b_i$ is its Gauss mass $\omega_a$, by integrating $r$ and using (3). The five Gauss masses are the weights given by the degree-four cardinal polynomials at the five roots of $L_5$; division by $L_5$ gives exactness through degree nine. They are nonzero (integrate the squared cardinal polynomials in the real splitting field). No positivity is required of the other *tableau* weights.

**Two literal reads.** Applying $A$ to (3) and reading coordinate $i$ gives $(Jr)(a)=\gamma r(a)$, by the clean grade-five property. For the reverse read, $b_i r(a)\mathbf e_i^\top A-\mathbf b^\top (J^*r)(C)$, where $J^*f(x)=\int_x^1f(t)\,dt$, annihilates $E_4$ by polynomial integration in the two orders. Evaluate on $\mathbf e_i\in E_4$ and divide by $b_i\ne0$. Thus
\[
             \gamma=\frac{(Jr)(a)}{r(a)}
                    =\frac{(J^*r)(a)}{r(a)}=\frac{\omega_a}{2}.
 \tag{4}
\]
In particular $a\ne0,1$ and $\gamma\ne0$. The exact possible diagonals are $32/225$ for $a=1/2$ and $(322\pm13\sqrt{70})/3600$ for the two reflected pairs of other Gauss nodes (see the arithmetic check).

## 2. The fourteen nonzero-defect pairs form a complete intersection

In fact every $E_j$ is the evaluation of polynomials in $(x,z)$ of weighted degree at most $j$. This is established through grade five by (2): scalar polynomials plus $GE_{j-2}$ span, using $E_3\cap U=0$. From grade six on, $GE_{j-2}$ is a hyperplane in $F_j$, because $E_{j-2}\cap U=U$. At least one of $L_{10-j}(a),L_{11-j}(a)$ is nonzero, since these are consecutive Legendre polynomials. Its clock evaluation supplies the missing direction in $F_j$. This proves the claim by induction. In particular the pairs $(c_m,g_m)$ are distinct, since their polynomial evaluations by grade eight span all fifteen coordinates. This does not say that the $c_m$ alone are distinct.

Remove the pair $(a,0)$ and denote the restricted evaluation space by $E_j^\circ$. It has dimension $\dim E_j-\mathbf1_{\{j\ge4\}}$. Let $\mu^\circ$ be the four-node Gauss measure obtained by deleting $\omega_a$ at $a$; its nodes are precisely the roots of $r$. For all weighted degrees at most nine the fourteen remaining pairs, with their output weights, represent $\mu^\circ$ on scalar traces. The monic cubic $\rho$ orthogonal to $1,x,x^2$ for $\mu^\circ$ exists and is unique: the moment matrix is positive definite in the real splitting field by the four distinct real Gauss nodes and their positive masses. Its determinant therefore is nonzero in characteristic zero, even though no ordering or positivity is assumed for the tableau. Moreover $\rho$ has no common root with $r$. For each root $\alpha$ of $r$, the values of $\rho$ satisfy
\[
                 \omega_\alpha \rho(\alpha)=h/r'(\alpha),\qquad
                 h\coloneqq\mu^\circ(\rho^2)\ne0.
 \tag{5}
\]
Indeed the kernel of the three low-degree moment rows on four slots is the line of the Lagrange top coefficients $1/r'(\alpha)$; pairing against the monic cubic gives the normalization. This also proves the coprimality claim.

Now $\dim E_7^\circ=13$. The kernel of its first three scalar moment probes is exactly $GE_5^\circ$: this subspace is killed by those probes by order, its dimension is ten, and the three clock columns give rank three by the four-node moment matrix. Thus the evaluation of $\rho$ is $G$ times an evaluation of weighted degree at most five. Equation (3) and this last fact give two polynomials
\[
 P(x,z)\coloneqq r(x)-z Q(x,z),\qquad
 T(x,z)\coloneqq \rho(x)-z R(x,z),\qquad
 \deg_{\rm w}Q\le2,\quad\deg_{\rm w}R\le5,
 \tag{6}
\]
vanishing at all fourteen nonzero-defect pairs.

**Multiplicity and leading terms.** Substitute $z=t^2$ over an algebraic closure. The ordinary degrees are four and at most seven. The resulting polynomials share no nonconstant factor: a common factor would restrict at $t=0$ to a nonzero constant since the traces $r,\rho$ are coprime. The quotient of the degree-four polynomial by that factor would then already need degree at least four to restrict to $r$ times a constant. That is impossible for a nonconstant factor. There are twenty-eight distinct affine intersections, two for each nonzero second coordinate. Bézout's theorem counts at most $4\cdot7=28$ intersections with multiplicity, so the degrees are exactly four and seven, every intersection is simple, and there are none at infinity or anywhere else. In particular there is **no $t=0$ point** (also immediate from the coprime traces), and the clean pair $(a,0)$ is not part of this count, since $r(a)\ne0$. At the twenty-eight points $2t\ne0$, so simplicity gives the nonzero Jacobian in $(x,z)$ too. Finally the degree-seven leading form after substitution contains a factor $x$; if the coefficient of $z^2$ in $P$ vanished, its leading form would also vanish at $[x:t]=[0:1]$ at infinity. Hence this coefficient is **necessarily nonzero**, not a genericity assumption.

Reduce the second polynomial modulo the first to obtain the following form, writing $q\ne0$ for the coefficient of $z^2$ in $-P$:
\[
 \begin{aligned}
 P(x,z)&=r(x)-zQ_0(x)-q z^2,\qquad \deg Q_0\le2,\\
 T(x,z)&=S(x)+zD(x),\qquad S(x)=\rho(x)+r(x)L(x),\\
 &\hspace{29mm}\deg L\le3,\qquad \deg D\le5 .
 \end{aligned}
 \tag{7}
\]
In fact one may first remove multiples of $P$ in $R$ to make its $z$-degree at most one, then use $qz^2=r-zQ_0$ in $T$. The degree-seven leading form still has a factor $x$ and the transformed system still has no points at infinity (also by the same Bézout check).

**Clock counts.** The abscissae of the fourteen pairs are described by the degree-fourteen polynomial
\[
              K(x)\coloneqq qS(x)^2-Q_0(x)S(x)D(x)-r(x)D(x)^2.
 \tag{8}
\]
Indeed at a root with $D(c)\ne0$, the second coordinate is $z=-S(c)/D(c)$. The root is simple: the derivative of $P(x,-S(x)/D(x))$ there is the nonzero Jacobian divided by $D(c)$. When $D(c)=0$, (8) forces $S(c)=0$. Then $r(c)\ne0$ by (5) and (7), so the two roots in $z$ of $P(c,z)$ are nonzero. They are distinct, since $T_z(c,z)=0$ and a repeated root would make the Jacobian zero. At such a common zero each term in (8) vanishes to order at least two. The coefficient of degree fourteen in (8) is nonzero: if $D$ has a nonzero leading degree-five coefficient, its vanishing would give a common point at infinity by setting $x=1$ and $z=-S_7/D_5$, then choosing a square root $t$ of $z$. If the degree-five coefficient is zero, $S_7$ must be nonzero because $T$ has weighted degree seven. Thus the pair count fourteen exhausts the roots counting multiplicity; each common zero of $S,D$ contributes exactly a double root.

* If $D=0$, $K=q S^2$ and $S$ has seven simple roots, each carrying two nonzero defects.
* If $D\ne0$, at most five distinct roots have $S=D=0$. Thus there are nine through fourteen distinct nonzero-defect abscissae. Eight is not possible.

The clean abscissa $a$ may itself be among these abscissae; its associated pair is separate. No step sorts by clock or assumes that physical chronology agrees with abscissae.

## 3. Exact weights and the finite feasibility test

For a pair $(c,z_0)$ with $z_0\ne0$, form the determinant of the two-by-two matrix of the divided differences of $P,T$ at that pair: first subtract the value at $(c,z)$ and divide by $x-c$, then subtract the value at $(c,z_0)$ and divide by $z-z_0$. Its weighted degree is at most eight. It vanishes at every other pair and is the Jacobian $J_{c,z_0}$ at its own pair: the matrix at another pair annihilates the nonzero difference of coordinates. At $z=0$ its trace is
\[
   -\frac{r(x)S(c)-S(x)r(c)}{z_0(x-c)} .
\]
Integrating under $\mu^\circ$, the term $rL$ in $S$ contributes zero. The remaining divided difference integrates to $h$ before the factor $-1/z_0$: this follows from (5) and the partial fractions of $1/r(c)$, with equality at the roots by polynomial continuation. Hence the exact weight at each nonzero-defect pair and at the clean pair is
\[
                    b_{c,z_0}=-h/(z_0 J_{c,z_0}),
                     \qquad b_{a,0}=\omega_a .
 \tag{9}
\]

Conversely, for a selected Gauss root $a$, take polynomials as in (7) with fourteen distinct simple nonzero-defect intersections in the coefficient field and no intersections at infinity after $z=t^2$. Use (9) for their weights and append $(a,0,\omega_a)$. This data set satisfies every weighted polynomial moment of degree at most nine. To verify it, the highest-weight forms of $P,T$ are coprime, so the filtered ideal they generate has dimension quotient
\[
                N_j-N_{j-4}-N_{j-7}+N_{j-11},
 \tag{10}
\]
where $N_j$ counts monomials of weighted degree at most $j$ and is zero for $j<0$. Here is the elementary degree argument: cancellation between the leading terms of two multiples can be removed by subtracting a multiple of the syzygy $(T,-P)$, lowering the maximal degree, and the dimension count is inclusion-exclusion on the two spaces of leading multiples. The quotient has eventual dimension fourteen. The divided-difference separators give all fourteen coordinate axes by weight eight, so the ideal is exactly the vanishing ideal. Any vanishing polynomial of weight at most nine therefore splits as a multiple of $P$ of allowed multiplier weight at most five plus a multiple of $T$ of allowed multiplier weight at most two. Its trace integrates to zero under $\mu^\circ$, because $r$ vanishes on those four nodes and $\rho$ is orthogonal to degree two there. Use the separators to conclude the moment formula for all other polynomials; appending the clean pair restores the original integral.

It remains to select a *physical ordering* of the pairs and test triangularity, not just moment feasibility. The tests are linear once the pairs are fixed. Write $V_j$ for their weighted polynomial evaluation spaces, and let $Z_j\subseteq V_j$ be the kernel of the weighted clock probes of degrees $0,\ldots,9-j$. By (10) and the extra coordinate supported by $P$ at grade four, the $V_j$ have dimensions (2), and the $Z_j$ are exactly the pure spaces of a possible method. For each physical index $m$, take the least grade $d_m$ admitting a vector in $V_{d_m}$ with all earlier values zero and value one at $m$. Choose a polynomial $f_m$ representing that vector, and set $u_m=J(f_m(\cdot,0))$.

The following tests are necessary and sufficient, together with the certified moment data, the forced $\gamma$ in (4), and the first pair $(\gamma,\gamma^2/2)$:
\[
 \bigl(-u_m(c_1),\ldots,-u_m(c_{m-1}),\gamma-u_m(c_m)\bigr)
                    \ \in\ Z_{d_m+1}|_{\{1,\ldots,m\}}
                       \qquad(1\le m\le15).
 \tag{11}
\]
Necessity is the primitive read of $A$ on an actual leading-pivot vector. For sufficiency choose for each $m$ a lift from the right-hand space and add it to $u_m(\mathbf c)$ to define the image under $A$. The resulting input and output column matrices are both lower triangular with diagonals $1$ and $\gamma$, respectively. The input columns of grade at most $j$ form a basis of $V_j$ by the pivot rule. If a polynomial vanishes as a stage vector, its scalar trace is orthogonal to degree at most $9-j$ by the moment formula, and its primitive is orthogonal to degree at most $8-j$ by reversing the order of integration. Thus the primitive condition is independent of the chosen grade-$j$ representative, modulo $Z_{j+1}$. The same reasoning applies to representatives of $Z_j$, and $Z_jV_k\subseteq Z_{j+k}$ by polynomial multiplication and the moment budget. Inducting along actual rooted sums and extensions now gives every order condition through ten. Also $A\mathbf1=\mathbf c$ since $Z_1=0$, and $A\mathbf c-\frac12 C\mathbf c$ is a multiple of $\mathbf g$ since $Z_2=K\mathbf g$; the prescribed first pair forces that multiple to be one. Thus the one vanishing defect in the data is an actual defect of the reconstructed method.

In particular, (7) has only fourteen coefficient slots, two fixed by the first pair, and the nonzero diagonal is already fixed. The second relation has ten slots (four in $L$, six in $D$). This is a smaller exact feasibility test than solving directly for a triangular tableau, not a claim that there is a solution or that the twelve-parameter test has been exhausted.

## 4. Chronological filters at the two actual ends

The reverse operation is legitimate here, since all weights are nonzero. For a direct justification let $W_j$ be the span of rows obtained from $\mathbf b^\top$ by words of length at most $j$ in $A,C$, with formal density defined by the same words in $J^*$ and multiplication by $x$. The estimate (2) holds for $W_j$ as well, now using right multiplication by $M$. This changes the density to zero, and the clock columns supply the same Hilbert separation. Thus the row dimensions are saturated and the pure rows in $W_j$ are exactly $\operatorname{Ann}(E_{9-j})$. Weighting a column in $E_j$ by $B$ identifies it with a row in $W_j$, since this is true on clock columns and on pure columns by the same annihilator. This identification preserves the formal polynomial representative. Right multiplication by $A$ is therefore the reflected primitive. Products give ordinary rooted order for $B^{-1}A^\top B$ in reversed chronology. Its clock is $1-\mathbf c$ from the exact row identity $\mathbf b^\top A=\mathbf b^\top(I-C)$ (test on $E_8$, which is full). Its defect is $\mathbf g/\tau$ on the unreversed coordinates, where $\tau=g_{15}/g_1\ne0$: both $\mathbf b^\top G$ and $\mathbf b^\top M$ span $\operatorname{Ann}(E_7)$, and their last components give the ratio. Equivalently its commutator is $B^{-1}M^\top B$, before reversing indices.

**Position of the clean pair.** The prefix through $i$ has an exact point evaluation of all stage representatives through grade five at $a$. Its probes $\mathbf e_i^\top A^k$ read powers $c^m$ as $a^{m+k}m!/(m+k)!$ whenever $m+k\le5$. For fixed grade $j$ the first $\min(j+1,6-j)$ such reads separate that many clock columns from the pure space. The matrix is nonsingular: after removing powers of $a$ and rescaling columns by factorials, its rows are monic polynomials of distinct consecutive degrees evaluated at distinct integers. Multiply earlier pure columns by the actual prefix $M$ and repeat (2), with six instead of ten. The two final dimensions are at least six. Apply the same argument in the reverse chronology at $1-a$. Thus the clean index is in $\{6,7,8,9,10\}$, and the first and last five rows have nonzero quadratic defect.

**First three rows at each end.** In an end block normalize $x=(c-\gamma)/\gamma$ and $z=2g/\gamma^2$ using the local (forward or reflected) clock and defect. The first pair is $(0,1)$. Write $u=x_2$, $\kappa(X)=1+2X-X^2$, $\kappa=\kappa(u)$ and $H(u)=-2+u+4u^2-u^3$. Then $u\ne0$, since otherwise the first two stages have identical rooted weights, and $\kappa\ne0$ since they are not clean. Let $S_0=A/\gamma-I$ in that end's chronology. Because $F_3$ is two-dimensional, with a basis whose first two entries are independent, the actual identities are $[A,M]\mathbf1=0$ and $(C-\gamma I)\mathbf g=\kappa(A-\gamma I)\mathbf g$. They follow by comparing the first two entries of the corresponding pure vectors (the commutator of two constant-diagonal lower triangular matrices has zero diagonal and first subdiagonal). In the third row these give exactly two alternatives:
\[
 \begin{array}{c|c|c}
  & x_3 & z_3 \\ \hline
  A_{32}=0 &2-u&\kappa\\
  A_{32}\ne0&2u&\kappa(2u)+4u^2(3u-2)/H(u).
 \end{array}
 \tag{12}
\]
In the second line $H(u)\ne0$ follows directly from the uncleared equation $H(u) A_{32}/\gamma=2u(3u-2)$, since $H(2/3)=4/27$. These tests at each end must use the same curve (7), converting the clock and defect as above. They are necessary, not by themselves sufficient.

**One more exact linear test.** On the four-dimensional space of polynomials spanned by $1,x,x^2,z$ the action of $S_0$ is explicitly
\[
 \begin{aligned}
 S_0 1&=x,&
 S_0 x&=\tfrac12(z-\kappa(x)),&
 S_0 z&=xz/\kappa,\\
 S_0 x^2&=\bigl((x-1)(z-\kappa(x))+x(z/\kappa-1)\bigr)/3 .
 \end{aligned}
 \tag{13}
\]
The first three expressions use the row sums, the definition of $\mathbf g$, and the pure relation above. For the fourth, expand $[A,M]\mathbf1=0$ in the scaled variables, giving $x(S_0 x)-2S_0(x^2)+S_0^2 x=0$, and substitute $z=1+2x-x^2+2S_0x$. Let $f(x)$ be the degree-two polynomial interpolating the first three normalized pairs; their clocks are distinct by (12), since a duplicate in the zero-tap case would duplicate all rooted weights of an earlier row. Set $\delta(x,z)=z-f(x)$. The polynomial $S_0\delta$ from (13) must vanish at the fourth pair: $S_0$ is strictly lower triangular and $\delta$ vanishes on the first three pairs. This does not divide by a coefficient that might vanish, or assume rank four on the first four stages. It is a useful cheap filter before the full prefix test. At rank four, one can proceed to the fifth pair by applying the same interpolation to the two additional monomials $x^3,xz$ and testing their primitive differences in $GE_2$.

### Pinned references and scope

This dossier is relative to repository revision `36ad56189fda821fb0972ff0d20b4e52755d668b`. The relevant previous source is the reviewed nonsingular parity recurrence, the saturated weighted mirror analysis, the no-zero complete-intersection and chronology proofs, and the order-eight singleton analysis. See `REFERENCE-SHA256SUMS` for their pinned content. No repository source was modified. The neighboring exactly-two-zero exclusion is separate. This dossier supplies no exclusion of the one-zero case as a whole.
