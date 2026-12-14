# Exact stage costs for parallel quadratic terminal corrections

If the new stages are parallel and each paid root can see at most two changed child factors, order is a **linear constraint on a signed moment matrix**. Its rank gives the exact number of new stages needed to realize it. A pure quadratic correction has a special cost: two extra stages beyond rank, or one extra if an existing prototype can supply the compensating output weight.

## Which moments ordinary order actually tests

Work over an infinite field of characteristic different from two, with \(p!\ne0\). Fix a strict prefix \(H\), and let \(\mathbf h_t\) be its Butcher weight vector for \(t\). In a bank of new terminal stages, permit incoming rows \(\mathbf a^{\mathsf T}+\mathbf z^{\mathsf T} L\) on the prefix alone. Here \(L\) is a fixed matrix with \(L\mathbf h_u=0\) for every child \(u\) of order less than \(d\), and \(d\ge2\). In particular \(L\mathbf1=0\): the stage clock is always \(\mathbf a^{\mathsf T}\mathbf1\). No stage in any terminal bank feeds another terminal stage. Neither a truthful prefix nor exact small-child values at the prototype are required.

For a root with children \(u_1,\ldots,u_k\), its entry at a new stage is exactly
\[
 f_t(\mathbf z)\coloneqq\prod_{j=1}^k
       \bigl(\mathbf a^{\mathsf T}\mathbf h_{u_j}
               +\mathbf z^{\mathsf T}L\mathbf h_{u_j}\bigr).          \tag{1}
\]
If \(p-1<3d\), no paid root has three children of size at least \(d\), so \(f_t\) has degree at most two. Through order \(p\) all weights of an entire bank therefore enter only through
\[
 M\coloneqq
   \sum_i w_i\binom{1}{\mathbf z_i}\begin{pmatrix}1&\mathbf z_i^{\mathsf T}\end{pmatrix}
   =\begin{pmatrix}\mu&\boldsymbol\lambda^{\mathsf T}\\
                     \boldsymbol\lambda&Q\end{pmatrix}.             \tag{2}
\]
The exact equations are obtained by replacing the constant, linear and quadratic terms in every (1) by the corresponding entries of (2), adding the true old weighted profile \(\mathbf b^{\mathsf T}\mathbf h_t\), and setting the result to \(1/t!\). With disjoint parallel banks add their separate expressions. These are linear equations in the matrices and in any free old output weights. **Only the combinations measured by actual trees are prescribed.** Complete any unobserved entries in this affine system before minimizing stage cost; testing the rank of a separately chosen completion need not give the minimum.

The earlier [controlled-tail criterion](../erk-six-ring-minimum/CONTROLLED-RESIDUAL-TAPS.md) uses the linear range \(p-1<2d\) with stronger prototype assumptions and eliminates the distinct clocks explicitly. Here the genuinely quadratic terms remain when \(2d\le p-1<3d\).

## Exact cost of a moment matrix

Write \(r=\operatorname{rank} M\). With arbitrary signed weights, the minimum number of atoms \((w_i,\mathbf z_i)\), with zero weights omitted, is
\[
 \begin{cases}
  0,& M=0,\\
  r,& \text{the first row of }M\text{ is nonzero},\\
  r+2,& M\ne0\text{ and its first row is zero}.
 \end{cases}                                                       \tag{3}
\]
Indeed the rank is always a lower bound. If the first row is nonzero, put on \(W=\operatorname{im}M\) the nondegenerate symmetric form \(B(M\mathbf x,M\mathbf y)=\mathbf x^{\mathsf T}M\mathbf y\). Choose an orthogonal basis of \(W\) with nonzero norms. It can be made to have nonzero first coordinate in every vector: if \(\mathbf u\) has zero first coordinate and \(\mathbf v\) has nonzero first coordinate, replace them by \(\mathbf u+t\mathbf v\) and \(\mathbf v-t B(\mathbf v,\mathbf v)\mathbf u/B(\mathbf u,\mathbf u)\), avoiding zero and the finitely many roots giving zero norms. The replacements are still orthogonal and now both have nonzero first coordinate. For the resulting basis \((\mathbf v_j)\),
\[
 M=\sum_j \frac{\mathbf v_j\mathbf v_j^{\mathsf T}}{B(\mathbf v_j,\mathbf v_j)}.
\]
This identity follows by applying \(B(M\mathbf x,\mathbf v_j)=\mathbf x^{\mathsf T}\mathbf v_j\). Divide each vector by its first coordinate and multiply its weight by the square of that coordinate to obtain the required atoms.

If the first row is zero but \(M\ne0\), the span of the atom columns strictly contains \(\operatorname{im}M\), since every atom column has first coordinate one. With at most \(r+1\) atoms it would have dimension \(r+1\), all columns independent. Multiplying those columns by a nonsingular diagonal weight matrix and the transposed column matrix would then give rank \(r+1\), impossible. For the upper bound add a dummy coordinate, giving the augmented symmetric matrix the only new nonzero entries \(M_{0,\mathrm{dummy}}=M_{\mathrm{dummy},0}=1\). Its rank is \(r+2\) and its first row is nonzero. Use the previous construction, then discard the dummy coordinate from every atom. This proves (3), and uses only field operations. Over the reals, **positive** weights are a different constraint: a nonzero matrix admits them exactly when it is positive semidefinite and \(\mu=M_{00}>0\), in which case it costs \(r\). A zero mass cannot be a sum of positive weights. In this case the form \(B\) above is positive definite, and all constructed weights are positive.

An old prototype at \(\mathbf z=0\) with freely adjustable weight makes \(\mu\) free, with its change transferred to that old weight. If \(q=\operatorname{rank}Q\), minimum *new* stage cost is \(q\) for \(0\ne\boldsymbol\lambda\in\operatorname{im}Q\), \(q+2\) for \(\boldsymbol\lambda\notin\operatorname{im}Q\), and \(q+1\) for \(\boldsymbol\lambda=0\), \(Q\ne0\). It is zero if \(Q=\boldsymbol\lambda=0\). To verify this, diagonalize \(Q\) into its nonsingular part and kernel. If \(\boldsymbol\lambda\) lies in its image, eliminate its nonsingular part by congruence, leaving one scalar that can be set to zero by choosing \(\mu\). If \(\boldsymbol\lambda\) has a nonzero kernel component, the scalar coordinate and that component instead add a nonsingular two-dimensional block for every \(\mu\). Finally if \(\boldsymbol\lambda=0\) and \(Q\ne0\), choose nonzero \(\mu\) to avoid the zero-first-row penalty. This count assumes signed output weights with no prescribed sign on the old prototype.

## A genuine quadratic repair with an exact one-stage saving

Start with the [seven-stage rational ERK6 literal](../erk-six-ring-minimum/SEVEN-STAGE-SYMBOLIC.md). Its stages 2 and 4 have clock \(1/3\), weights \(0,27/40\), and entries \(0,1/18\) in \(\mathbf d\coloneqq A\mathbf c\). Let \(S\) be identity except for row 4, which is \(2\mathbf e_4^{\mathsf T}-\mathbf e_2^{\mathsf T}\), and apply \(A'=SAS^{-1}\), \(\mathbf b'^{\mathsf T}=\mathbf b^{\mathsf T}S^{-1}\). Strictness is preserved. So are the clock and all words in \(A,C\), since \(S\mathbf1=\mathbf1\) and \(SC=CS\). The two affected entries in \(\mathbf d'=A'\mathbf c\) are \(0,1/9\), and the new two weights are both \(27/80\).

Through order five the only tree profile that is not an \(A,C\) word on \(\mathbf1\) is the root with two size-two children. Its Butcher weight vector is \(\mathbf d^{\odot2}\). Its elementary weight increases by \(1/480\). Take \(d=2\), prototype zero, and the one-dimensional tap \(\mathbf u^{\mathsf T}\coloneqq3(\mathbf e_2-\mathbf e_1)^{\mathsf T}\), for which \(\mathbf u^{\mathsf T}\mathbf1=0\) and \(\mathbf u^{\mathsf T}\mathbf c=1\). Use taps \(\mathbf u^{\mathsf T},-\mathbf u^{\mathsf T},0\) with weights \(-1/960,-1/960,1/480\), respectively. Their mass and mean tap vanish, but their squared response to \(\mathbf c\) is \(-1/480\). Thus all seventeen order conditions through order five hold, while the order-six tree with one further root leaf on that fork still has defect \(1/1440\): both affected old coordinates have clock \(1/3\), and all new ones are at zero.

At fixed old weights no two new parallel rows can do this even with arbitrary taps at zero clock. Consistency forces opposite weights, the size-three tall condition forces equal reads of \(\mathbf c\), and their squared reads then cancel. But the old stage 1 already supplies the zero tap. Reweight it by \(1/480\) and use only the two other rows. One new row cannot suffice in this version because the tall condition forces its read of \(\mathbf c\) to vanish. This is an exact ten-to-nine-row compression in this example, **not** a new unrestricted fifth-order upper bound. The companion rational replay uses no numerical tolerance. Its literal identities also specialize to nonzero rings with \(5!\) invertible.

For a separate obstruction that can rule out parallel extensions before choosing a moment matrix, see the [order-five extension proof](../erk-classical-four-to-five/README.md).
