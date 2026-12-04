# Exact extension defects and a genuinely compensated two-repeat fold

**Scope.** Consider the actual real ordinary order-14 width-twenty cell \((e_6,e_7,e_{11})=(13,14,20)\), with three genuine cleared non-\(C(2)\) masks, \(f_4=4\), nonzero moving ordinary coupling, invariant reverse rank \(k=2\), and a singleton exterior terminal. There are the two literal equal-clock/equal-head repeat pairs from the pinned chronology. Both agree through grade nine. Their first extension defects and the effect of folding them are as follows.

* The uncompensated simultaneous merge of the two later indices into their earlier partners always fails at an elementary weight of tree order 11 or 12.
* There is an exact causal rank-one compensation family. Its four scalar moment equations are necessary and sufficient for full ordinary order fourteen **within that family**.
* In particular, suppose the original reflected cubic defect \(D_3\) is supported only on the first repeat pair, and **each pair is completed before its next distinct reflected weighted proper event**. The four moments have a causal solution, giving a genuine real 18-stage lower triangular order-14 method, contrary to the established real width-19 lower exclusion. Thus this full scoped subcase is impossible. This does not exclude interposed repeat chronologies or arbitrary higher-rank compensations.

Non-singleton exterior terminal groups are not covered.

## 1. Exact first high-stage discrepancies, not implied agreement

Write \(p_i<q_i\), \(i=0,1\), for the two pairs in original physical order, the index \(q_i\) being the actual first weighted proper row at its clock in the reflected order. Thus both \(b_{q_i}\ne0\). The repeat matrix \(\eta\) has rows \(\mathbf e_{q_i}^{\mathsf T}-\mathbf e_{p_i}^{\mathsf T}\), spanning \(U_r\subset M_4=\operatorname{Ann}E_9\). Use row conventions for the reflected defects, so \(D_3=d^{\mathsf T}\eta\). Its first component \(d_0=b_{q_0}y_0^3/6\ne0\). Put \(\beta=(Y bw)^{\mathsf T}\), with componentwise \(bw\), \(Y=I-C\), and \(w\) the actual cleared pure head. This row kills \(E_8\) by the grade-five pure pairing.

The true outgoing quotient of \(N U_r\), where \(N\) is the physical reversal of \(A^{\mathsf T}\), is exactly the line of \(\beta\) with kernel \(\mathbb R D_3\), by the [grade-nine repeat theorem](../dirk14-width-twenty-unmarked-three-masks-rank-two-repeat-grade-nine/README.md). Thus there are a real \(2\)-by-\(2\) matrix \(B\) and nonzero column \(\lambda\) such that
\[
                      \eta A=B\eta+\lambda\beta,\qquad d^{\mathsf T}\lambda=0 .
\]
In particular \(\lambda_1\ne0\). The genuine \(\beta\) does not kill \(E_9\): the \(M_4\) moving line is \(bw\), while \(Ybw\) is independent of it modulo \(U_r\) (the two actual independent numerator directions in \(M_5\)). Therefore some actual rooted input of grade nine has its nonzero \(\beta\) evaluation.

For the pair difference vector \(\Delta_t=\eta\boldsymbol\Phi_t(A)\) the true unary formula is
\[
                       \Delta_{[t]}=B\Delta_t+\lambda\beta\boldsymbol\Phi_t(A).
\]
At grade ten this is zero for rooted sums of positive grades, and equals \(\lambda\beta\boldsymbol\Phi_t(A)\) for the unary extension of a grade-nine input. Hence the possible grade-ten discrepancies form exactly the line \(\mathbb R\lambda\). At grade eleven, a unary extension of a grade-ten vector has the additional actual term \(B\Delta_t\). A rooted sum of grades ten and one instead multiplies the first high difference by \(\operatorname{diag}(c_{q_0},c_{q_1})\), because the grade-one weight vector is exactly \(c\) on both pairs. These distinctions do not say the two high discrepancies vanish. In particular if \(d_1=0\), the first pair still agrees through grade ten but must differ at grade eleven (full \(E_{11}\)), while the second pair already differs at grade ten.

## 2. A causal rank-one perturbation of the actual physical merge

Let \(Q\) now denote the matrix with the two columns \(\mathbf e_{q_i}\), and set \(P=I-Q\eta\). Thus \(P\) replaces each later coordinate by its earlier partner, leaves every retained row alone, and has image \(\ker\eta\). If \(\pi\) discards the two later coordinates and \(E\) reinserts their earlier partners, then \(P=E\pi\). The actual reduced weights are \(\bar b^{\mathsf T}=b^{\mathsf T}E\) and the actual retained clock matrix \(\bar C\) satisfies \(CE=E\bar C\).

For a vector \(z\in\ker\eta\), consider the lifted matrix \(\mathcal A=P A+z\beta\). Its actual retained matrix is
\[
                         \bar A=\pi A E+(\pi z)\,\beta E .
\]
The first term is lower triangular because every removed later column is sent to a physically earlier column. For the correction it is sufficient, and is the causal requirement here, that \(\pi z\) be supported no earlier than the rightmost nonzero coordinate of the actual retained covector \(\beta E\). Its clocks are unchanged, because \(\beta\mathbf1=0\) and \(Pc=c\). The lifted profiles of this actual retained tableau are the profiles evaluated with \(\mathcal A\): the coordinate-equality space \(\ker\eta\) is preserved by the operator, leaf value, and coordinatewise products. Thus no hypothetical nonmultiplicative quotient of rooted trees is being used.

Set \(v=Q\lambda-z\). On the modified profile space \(A-\mathcal A=QB\eta+v\beta\) acts only by \(v\beta\). If \(\Psi_t\) denotes the modified lifted vector and \(\delta_t=\boldsymbol\Phi_t(A)-\Psi_t\), then
\[
                           \delta_{[t]}=A\delta_t+v\beta\Psi_t .
\]
All differences vanish through grade nine, since \(\beta\) kills the true \(E_8\). The first possible difference is thus at grade ten, and equals \(v\beta\boldsymbol\Phi_t(A)\) on unary extensions of grade-nine inputs. Also \(D_3 v=d^{\mathsf T}\lambda=0\) automatically, regardless of the compensating \(z\).

## 3. Four moments are necessary and sufficient in this family

The scalar moment equations are
\[
                          b^{\mathsf T}C^j v=0,\qquad j=0,1,2,3 .
\]
They are necessary for this causal family: choose one actual grade-nine rooted input with nonzero \(\beta\) value. Multiply the degree-ten difference on its extension by the original \(c^{\odot j}\), through rooted sums with the \(j\)-leaf bush. These are exactly the unchanged low grade companions, so the ordinary elementary weight differences are exactly that nonzero \(\beta\) value times \(b^{\mathsf T}C^jv\). Their grades are at most thirteen.

For sufficiency, all differences through grade thirteen expand into scalar multiples of low rooted contexts acting on \(v\), by the unary formula and coordinatewise products. At most one high (grade at least ten) factor can be affected in any such product. A context from the first injection to the final output has total residual grade at most three, using \(A\) of cost one or multiplication by actual stage vectors of grade at most three with their own grade costs. Those low stage vectors on the cleared three-mask branch are their scalar monomials plus pure values supported on the zero-weight mask space (the actual \(F_3=\operatorname{span}(g,Cg)\)). Consequently any such context, when measured by \(b^{\mathsf T}\), gives a row in the span of \(b^{\mathsf T}C^j,\ 0\le j\le3\), and possibly \(D_3\). Indeed multiplying a scalar weighted row by a low stage factor is just scalar multiplication by its polynomial profile since the masks have zero weight. Multiplication on the right by \(A\) reduces a polynomial-weighted row by the genuine reflected \(D_1,D_2,D_3\) formulas. \(D_3\) can appear only at residual grade three, where there is no further positive-cost operation. Hence every observed context kills \(v\) by the four moment equations and the automatic \(D_3v=0\). This proves all original elementary weights through order fourteen for the actual reduced method.

For the uncompensated merge \(z=0\), the two source coefficients of \(v\) at the removed rows are \(\lambda_i\). In particular \(\lambda_1 b_{q_1}\ne0\), and their clocks are distinct. Zero scalar moments for \(j=0,1\) would already force both weighted coefficients to be zero by the two-point Vandermonde. Thus this merge always fails at tree order 11 or 12, by the explicit trees used in the necessity argument.

## 4. A true 18-stage result under the completed-pair chronology

Suppose \(d_1=0\), so \(\lambda_0=0\), and both actual repeat pairs are completed before their next distinct reflected weighted proper event. The [genuine grade-nine chronology](../dirk14-width-twenty-unmarked-three-masks-rank-two-repeat-grade-nine/README.md) says the first pair has opposite ordinary weights, \(T(c_{q_0})=0\), and the second pair has nonzero ordinary pool. The [true regular-pole weight guard](../dirk14-width-twenty-unmarked-three-masks-regular-pole-weight-coupling/README.md) then excludes the first clock from being a live pole. Thus at that clock the first pair is the entire exterior group, and its merged \(\beta\) coefficient is zero. At the second pair the folded coefficient at \(p_1\) is nonzero: its proper \(Y\) value, ordinary pair pool and relative head are nonzero (either by the pole class guard or by \(T(c_{q_1})\ne0\) on the nonpole group).

All physical rows strictly later than \(p_1\) with nonzero \(Yb\) have one of the first two reflected proper clocks, by completion of the second pair before the third distinct proper event. After the fold the first clock contributes no \(\beta E\); rows at reflected zero have no \(\beta E\) either. Therefore the rightmost retained nonzero coefficient of \(\beta E\) is at an actual row \(j\) of the second clock and has \(\bar b_j\ne0\). Choose
\[
                      \pi z=\frac{b_{q_1}\lambda_1}{\bar b_j}\,\mathbf e_j .
\]
It is causal by the precise rightmost coefficient, and matches all four moments because \(\lambda_0=0\) and \(c_j=c_{q_1}\). This constructs an actual 18-stage real lower triangular tableau of order fourteen. Padding it by an independent zero-weight stage contradicts the [unrestricted width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

Thus in the stated completed-pair chronology, any surviving width-twenty tableau necessarily has both components of \(D_3\) nonzero and hence \(\lambda_0\ne0\). In that case this same causal compensation family cannot complete the fold: the weighted suffix from the rightmost retained \(\beta\) entry contains only the second clock and the terminal clock, after the first pair is canceled. The polynomial \((x-c_{q_1})(x-1)\) annihilates every supported weighted compensation there, but has a nonzero moment contribution from the removed \(b_{q_0}\lambda_0\) at the distinct first proper clock. This is a genuine obstruction to this family, not a claim that every possible order-preserving transformation has been ruled out.

## Replay

Both exact modes check the remaining-grade context budget, matrix projection and scalar moment algebra, and the two-clock obstruction. The actual grade-nine repeat geometry and genuine 19-stage impossibility are pinned proof inputs. No non-singleton terminal branch or general width-twenty exclusion is asserted.
