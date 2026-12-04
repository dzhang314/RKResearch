# The fixed Lobatto nine-pair chart has a single aggregate parameter and late closures

Consider the real width-26 maximal-midpoint chart \(f_8=11\) in the [latest zero-pool disposition](../erk16-width26-maximal-m19-excluded-m18-pruned/README.md). Assume \(n=9,m=18\), pooled living seed rank \(r=8\), and that the unique pooled-dead seed pair does not contain the literal origin. The established actual ranks are \((f_5,f_6,f_7)=(5,7,9)\). There are seven original silent offseed axes \(G\), all nonorigin, the terminal is the lone live offseed site, and the true grade-six seed trace \(\mathbf w\) has a nonzero signed \(\mathbf d\)-pool at all nine seed labels. Every seed fibre is an opposite signed pair.

Then the eight living seed labels and the literal terminal are exactly the nine Lobatto nodes. The aggregate original seed-to-living matrix is a one-parameter deformation of the polynomial integration matrix on these fixed living seed labels. At most one of the seven nonzero living seed pairs can have its later physical member occur before all eight living seed clocks have first appeared. Such an early completion requires the pooled-dead seed clock already to have appeared and at least six living seed clocks already to have appeared. No complete exclusion of the chart is asserted.

## 1. The fixed scalar quadrature and a clean ordinary pair projection

The pooled-dead pair is individually silent. Indeed on its opposite signed \(\mathbf d\)-entries its ordinary \(\mathbf b\)-entries are proportional to \(\mathbf d\). If this proportionality were nonzero, the genuine fit \(\mathbf b\odot\mathbf w\in D_6\) would force \(\mathbf w\) to be constant on the pair, contrary to its nonzero signed pool. The pair's indicator \(\mathbf v\) belongs to actual \(F_8\): its signed \(\mathbf d\)-pool is zero, its axis is off the literal origin, and its ordinary weighted probes vanish. Here \(E_8^\perp=D_6\) makes the indicator first a true \(E_8\) vector, and the paid scalar/pure separation makes it pure.

The original \(\mathbf w,C\mathbf w,C^2\mathbf w\) are true columns in \(F_8\); their signed \(\mathbf d\)-pools are the nonzero barycentric entries times powers of the clock, hence independent. They are independent modulo \(G+\mathbb R\mathbf v\), whose \(\mathbf d\)-pools are zero. The count \(7+1+3=11\) gives equality in the actual space:
\[
                       F_8=G+\mathbb R\mathbf v
                                    +\mathbf w\,\mathbb R[X]_{\le2}(\mathbf c).
\]
Every \(F_8\) column has zero ordinary weighted pool at each original seed fibre and zero terminal value. For the three marked columns this uses the actual \(\mathbf b\odot\mathbf w\in D_6\) and zero \(\mathbf d\)-pool on each fibre, and the fact that every \(F_7\) column vanishes at the live terminal. The other summands are individually silent, with zero terminal value.

Apply the original [terminal scalar cardinal argument](../erk16-three-label-exact-lobatto-residual/README.md#3-a-terminal-cardinal-polynomial-fixes-every-live-outside-clock). The literal \(\mathbf e_t\in E_8\) has decomposition \(\mathbf e_t=\mathbf u+b_t\,\mathbf c\odot L_8'(\mathbf c)\), where \(\mathbf u\in F_8\), and \(L_8\) is the shifted Legendre polynomial normalized at one. At the terminal \(\mathbf u_t=0\) so \(b_t=1/72\). At a living seed fibre the weighted pool of \(\mathbf u\) is zero and the ordinary weight of the fibre is nonzero, so its clock is a root of \(X L_8'(X)\). All eight of those distinct roots must be used by the eight living seed labels. Since \(r+h=9\) and the terminal is the only live offseed row, these sources have the fixed ordinary quadrature weights \(B_x\) at the nine nodes. The pooled-dead pair's reflected or forward clock is not prescribed by this argument.

Let \(S\) be the set of eight living seed clocks in forward orientation, including \(0\). Let \(x\) range over \(S\cup\{1\}\), and \(y\) range over \(S\cup\{\chi\}\), where \(\chi\) is the dead forward clock, distinct from all members of \(S\). It may equal \(1\). Define the aggregate of the **original** coefficients
\[
                   K_{xy}\coloneqq
                     \sum_{i\ {\rm in\ source}\ x} b_i
                     \sum_{j\ {\rm in\ seed\ fibre}\ y}a_{ij} .
\]
The source \(x=1\) is the literal terminal, not the dead seed pair even if the two numerical clocks coincide. All \(A G\) columns belong to \(F_8\), so their contributions to these living output aggregates are zero. The actual forward scalar primitive defects through input degree seven also belong to \(F_8\). Thus
\[
   \sum_y K_{xy}y^k=B_x\frac{x^{k+1}}{k+1}\quad(0\le k\le7).
\]
The corresponding reverse degree-through-six identities are
\[
   \sum_x(1-x)^p K_{xy}
       =\frac{(1-y)^{p+1}}{p+1}B_y\quad(0\le p\le6),
       \qquad B_\chi=0 .
\]
They follow by pooling the actual original \(\mathbf r_p\in D_6\); the pooled seed contributions of \(\mathbf r_p\) vanish. Neither displayed identity treats a shortened aggregate array as an RK tableau.

## 2. The single aggregate parameter

Write \(W(X)=\prod_{y\in S}(X-y)\) and \(I_x(P)=\int_0^xP(X)\,dX\). For \(y\in S\), let \(L_y(X)=W(X)/((X-y)W'(y))\) be the degree-seven Lagrange cardinal, and set \(L_\chi=0\). Let \(\lambda_y\) be the barycentric coefficient at \(y\) on the nine distinct inputs \(S\cup\{\chi\}\). The general solution of the forward moment equations, row by row, is
\[
                  K_{xy}=B_x I_x(L_y)+u_x\lambda_y .
\]
The first term also satisfies the reverse equations through degree six. Indeed the fixed ordinary quadrature is exact through degree fifteen, so for \(y\in S\)
\[
 \sum_x B_x(1-x)^p I_x(L_y)
  =\frac{1}{p+1}\int_0^1 (1-X)^{p+1}L_y(X)\,dX
  =\frac{B_y(1-y)^{p+1}}{p+1},
\]
by polynomial integration in the first step and the same exact quadrature in the second; the terminal term is zero. For \(y=\chi\) both sides are zero. Thus the \(u_x\) have moments zero through degree six on the nine distinct living labels.

At the origin pair, the literal origin has \(\mathbf w_o=0\); its mate has a nonzero \(\mathbf w\)-entry because the signed pool there is nonzero. The actual fit \(\mathbf b\odot\mathbf w=\mathbf d P(\mathbf c)\) makes \(P(0)=0\) at the literal origin (which is seed-supported), so the mate is individually silent. The literal origin's row of \(A\) is zero, hence \(K_{0y}=0\) and \(u_0=0\). The space of moment-zero \(u\) through degree six with \(u_0=0\) is one-dimensional, by the seven Vandermonde rows on the eight remaining labels. It contains the nonzero column \(B_x I_x(W)\): the same double integration calculation gives zero since \((1-X)^{p+1}W\) vanishes on all nine ordinary nodes; the terminal entry is nonzero because \(I_1(W)=B_1W(1)\). Both integrands used in this calculation have degree at most fifteen. Thus
\[
                K_{xy}=B_x\bigl(I_x(L_y)+\theta I_x(W)\lambda_y\bigr)
\]
for one real \(\theta\).

For each positive active \(x\), \(I_x(W)\ne0\). Indeed \(W\) is a nonzero multiple of \(X L_8'(X)\), and the shifted Legendre differential identity gives
\(\int_0^x L_8=0\) at its derivative roots (and at the endpoints); integration by parts gives a nonzero multiple of \(x L_8(x)\). This is nonzero by simplicity and distinctness of the Legendre roots and derivative roots. The replay below also checks these denominators directly.

## 3. Chronological consequences and exact replay

By strictness a coefficient \(K_{xy}\) is zero if no physical site of the seed fibre \(y\) is before the later physical member of the living output pair \(x\). For \(y\in S\),
\[
     \frac{K_{xy}}{B_x}
        =\frac{1}{W'(y)}
          \left(I_x\!\left(\frac{W}{X-y}\right)
                      +\frac{\theta I_x(W)}{y-\chi}\right).
\]
For a fixed missing living input \(y\) and positive output \(x\ne y\), its forced zero therefore prescribes the ratio
\(I_x(W/(X-y))/I_x(W)=-\theta/(y-\chi)\). The exact replay checks that those ratios are all distinct as \(x\) ranges over the seven positive living seed clocks other than \(y\), and that the denominators are nonzero. Fix the last living seed clock to open. It cannot equal a pair that closes before it opens, and its forced zero can occur in at most one other positive living output row. Therefore there is at most one early positive closure, as stated.

For the finer threshold, available live seed labels before a nonzero pair's later member include \(0\) and its own clock. Write \(H_T(X)=\prod_{u\in T}(X-u)\) for a subset \(T\subset S\) of available live labels containing those two. If \(\chi\) is not available and \(|T|\le7\), degree-seven exactness requires \(I_x(X^j H_T)=0\) for \(0\le j\le7-|T|\). The replay excludes all these cases. If \(\chi\) is available, the necessary conditions are
\[
                 I_x(X^{j+1}H_T)=\chi I_x(X^jH_T),
                          \qquad 0\le j\le6-|T|.
\]
For \(|T|\le5\) the replay excludes them by at least one nonzero successive two-by-two moment determinant. For \(|T|=6\) the first equation fixes \(\chi=I_x(XH_T)/I_x(H_T)\), with nonzero denominator. The exact checks also show the candidate values are different for different outputs in the same six-label set. Thus an early positive close must have \(\chi\) already open and at least six living seed labels already open. Independently the global slope check bounds the number of early closes by one even when the active set expands from six to seven.

The standalone rational replay encloses the three positive roots of \(715u^6-1001u^4+385u^2-35\) in disjoint rational sign-changing intervals, applies its even symmetry plus the exact center and endpoint, and performs only rational interval arithmetic, with the substitution \(X=xZ\) for the primitive tests. Root enclosure does not assume approximate root locations: exact signs certify one root in each bracket, symmetry gives six distinct roots and the polynomial has degree six. There are 441 active-only support tests, 294 support-plus-dead tests with at most five live labels, 105 nonzero denominator tests for six labels, 210 coincident-dead comparisons on the same six-label set, and 126 global slope comparisons. No sign, interval, or exclusion assumption is placed on \(\chi\) itself, except distinction from the eight living seed clocks.
