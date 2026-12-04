# The eight-row inlet fails at distinct clocks when size-five branches are exact on the outputs

Keep the scaled Cash–Karp eight-row inlet and arbitrary suffix correction \(B\) defined in the six-output clock obstruction. This packet covers eleven suffix positions consisting of helpers followed by the live outputs, with all fourteen nonrough clock positions pairwise distinct. It applies to seven or eight live outputs of any signs, and to any number of live outputs of one sign. It does not rule out repeated-clock cells or the genuinely signed nine-output case with an inexact size-five branch.

## When size-five branches are exact

For any size-five tree \(u\), on the active nodes let \(\Delta\) be the normalized discrepancy \(5(A\mathbf F_u)_i-c_i^5\). Seven marked extensions \([u]\) give \(\sum_i b_i c_i^j\Delta_i=0\) for \(j=0,\ldots,6\). This makes \(\Delta=0\) if there are at most seven active nodes. Independently, the rooted sum of two size-six profiles gives \(\sum b_i\Delta_i^2=0\); its marked version gives \(\sum b_i c_i\Delta_i^2=0\). In particular positive output weights give \(\Delta=0\) for any active count. If there are eight active nodes, the seven linear moments instead give
\[
 b_i\Delta_i=\frac{\nu}{M'(c_i)},\qquad
 M(X)=\prod_{\textrm{active }i}(X-c_i).
\]
If \(\nu\ne0\), the two square moments imply that the interpolating polynomial of \(\Delta\) has degree at most five. Exact degree-eleven quadrature therefore identifies its weighted square with a strictly positive real integral, a contradiction. If \(\nu=0\), the discrepancy was already zero. Thus the size-five branches are exact also with signed eight-node weights. Smaller branches are exact in these cases: for eight nodes the available marks for branches of size at most four already give all eight Vandermonde equations, and positive weights handle such branches by their own squares.

In the remainder assume these branches through size five are exact on every output. Six or more live nodes are necessary, since a squared node polynomial would otherwise contradict degree-eleven quadrature. If there is no helper, the first suffix row has no suffix taps and its size-five chain branch has discrepancy \(-5sX^2(X-s)^2/4\). An active first row at a distinct nonanchor clock is therefore impossible. Otherwise the first suffix row is a helper. There is a second suffix row, which may be either a helper or the first active row.

## Annihilators and a one-dimensional error shape

For a nonnegative integer \(m\), set
\[
\boldsymbol\ell_m^\top\coloneqq
\mathbf b^\top\! C^m A-
\mathbf b^\top\frac{I-C^{m+1}}{m+1}.
\tag{1}
\]
The marked extension and rooted-sum conditions show \(\boldsymbol\ell_m^\top\mathbf F_t=0\) for \(|t|\le11-m\). In particular it annihilates clock powers zero through \(10-m\).

Because the old rough coordinates can be isolated with the size-three and size-four chains, both \(\boldsymbol\ell_0^\top\) and \(\boldsymbol\ell_1^\top\) vanish there. The size-six chain difference is supported, after those coordinates are removed, only at the midpoint and the helpers. It is zero at the old endpoint and on the outputs. At the midpoint and first helper its values are nonzero. There are at most six such coordinates, and at most five if there are at least seven live outputs. The same marked selectors kill the midpoint and first helper in \(\boldsymbol\ell_0^\top\), and also in \(\boldsymbol\ell_1^\top\) when needed below.

Let \(P_6\) be the monic shifted Legendre polynomial of degree six. For each size-six child \(u\), write \(\Delta_u\) for the size-seven profile \(\mathbf F_{[u]}-\mathbf c^{\odot6}\). Every active output satisfies
\[
\sum_i b_i c_i^j(\Delta_u)_i=0\qquad (j=0,\ldots,5).
\tag{2}
\]
This uses only ordinary marked extensions and bush conditions through order twelve.

**Terminal clock not one.** The terminal coefficient of \(\boldsymbol\ell_0^\top\) is nonzero. On the twelve surviving distinct clocks, eleven scalar moments make this row a nonzero multiple of the barycentric weights. Interpolating the values of \(\Delta_u\) on those clocks gives a polynomial of degree at most six, by its five vanishing marked differences \(j=0,\ldots,4\) against the row. All active positions are included. Equation (2) and exact degree-eleven quadrature now make the interpolant orthogonal to degrees zero through five under ordinary integration, so it is proportional to \(P_6\). It vanishes at the included origin, where \(P_6(0)=1/924\). It is therefore zero at the old endpoint as well, contrary to the extended-bush defect \(-s^6/160\).

**Terminal clock one.** With six active nodes, order-twelve quadrature would be Gaussian and no active clock could be one. Thus there are at least seven active nodes, so the two selectors apply also to \(\boldsymbol\ell_1^\top\). The terminal coefficient of \(\boldsymbol\ell_0^\top\) is zero; the other eleven retained clocks and eleven moments make \(\boldsymbol\ell_0^\top=0\). At the penultimate active clock \(a\ne1\), strict triangularity then gives \((\mathbf b^\top A)_a=b_a(1-a)\). Multiplying the contribution from the only later (terminal) row by its clock one leaves it equal. Thus the \(\boldsymbol\ell_1\) coefficient there is \(b_a(1-a)^2/2\ne0\). Its terminal coefficient is zero, so its ten scalar moments make it a nonzero barycentric row on the eleven remaining nodes.

The four marked equations \(j=0,\ldots,3\) for \(\Delta_u\) against \(\boldsymbol\ell_1^\top\) give a degree-at-most-six interpolant \(V_u\) on that support. The support contains the old endpoint, the origin and every active node except the terminal. By (2) and exact degree-eleven quadrature,
\[
\int_0^1 X^j V_u(X)\,dX
=b_{\rm last}\bigl[V_u(1)-(\Delta_u)_{\rm last}\bigr]\qquad (j=0,\ldots,5).
\]
It follows that \(V_u\) is in the span of \(P_6\) and the degree-five polynomial representing evaluation at one under the integral pairing. This span has dimension two, and vanishing at the origin cuts it to one dimension since \(P_6(0)\ne0\). The resulting single shape does not vanish at the old endpoint, by the nonzero extended-bush residual. Consequently any linear combination of these size-seven differences which vanishes at the old endpoint must vanish on the whole eleven-node support, including the second suffix row.

## Two actual rooted-tree combinations force a repeated clock

For this calculation rescale to the old endpoint \(1\); write \(X\) for the rescaled suffix clock, \(K=X(X-1/2)(X-1)\), and \(J f=\int_0^X f\). Rescale \(B\) as well. The scaled old decoder satisfies
\[
X^5-D_4(X)\mathbf F_u^{\rm old}
=K(X)(r_{u,0}+r_{u,1}X+r_{u,2}X^2)+z_u JK(X)
\]
for each size-six tree \(u\). Here \(z_u=0\) when \(u\) is not unary, and otherwise \(z_u=5\alpha_t\), with \(X^4-D_4(X)\mathbf F_t^{\rm old}=\alpha_t K\) for its size-five child \(t\). The included exact recursion checks that the twenty coefficient rows \((r_{u,0},r_{u,1},r_{u,2},z_u)\) span dimension four; a selected minor is \(27/2560\). Put \(\mathbf Z=B K(\mathbf c)\) in suffix coordinates. The discrepancy \(\Delta_u/6\) on the suffix is the corresponding linear combination of the four residuals
\[
B(C^j K)-J(X^jK)\quad(j=0,1,2),\qquad
B\mathbf Z-J^2K .
\]
Indeed the only possible departure of a size-six profile from its scalar value on the suffix is the unary child of size five, with discrepancy \(z_u(BK-JK)\). At the old endpoint the residual formulas have the same integral terms and zero suffix taps.

Choose the two combinations having coefficient vectors \((1,0,0,0)\) and \((0,1,0,1)\). The first has zero endpoint discrepancy since \(JK(1)=0\). The second also has zero endpoint discrepancy, because integration by parts gives
\[
 J(XK)+J^2K=X\,JK .
\]
They must both vanish at the second suffix row. With rescaled first and second suffix clocks \(h,x\), the only suffix tap there is \(\beta\) into the first row, and \(Z(h)=0\). The two residual equations are therefore
\[
 \beta K(h)=JK(x),\qquad
 \beta h K(h)=x\,JK(x).
\]
A distinct second suffix clock cannot equal either \(0\) or \(1\), so \(JK(x)=x^2(x-1)^2/4\ne0\). Subtracting \(x\) times the first equation from the second gives \(h=x\), contrary to the assumed distinct clocks.

Thus the distinct-clock part of this fixed inlet admits no order-twelve instance with stage-five honesty on its outputs. The proof identifies explicitly the first row obstruction and does not impose a sign constraint on the eight-output case.
