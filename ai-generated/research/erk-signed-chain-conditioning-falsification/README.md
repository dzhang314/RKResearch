# Signed chain conditioning alone cannot detect nonlinear ill-conditioning

Status: independently peer-audited mathematical proof and exact rational replay; not a Lean formalization. The reviewer independently replayed all homogeneous coefficient and finite tableau checks. This is an impossibility/falsification result for a candidate accuracy descriptor. It concerns arbitrary finite numbers of stages, not minimal-stage tableaux.

Let a real explicit RK tableau satisfy the order-\(p\) conditions. For the \(n\)-vertex chain its elementary weight is
\[
 f_n(A,\mathbf b)=\mathbf b^\top\! A^{n-1}\mathbf1=\frac1{n!}.
\]
Its actual componentwise relative first-order coefficient condition number is
\[
 \kappa_n\coloneqq
 n!\left(\sum_i|b_i\partial_{b_i}f_n|
                +\sum_{i>j}|a_{ij}\partial_{a_{ij}}f_n|\right).
\tag{1}
\]
Homogeneity gives \(\kappa_n\ge n\). This is the signed polynomial Jacobian (taking absolute values *after* differentiating), not the absolute monomial majorant. The candidate score considered here is
\[
                  \eta\coloneqq\max_{1\le n\le p}(\kappa_n-n).
\tag{2}
\]

**Theorem.** If order \(p\) is attainable by an ERK with at most \(k\ge1\) nonzero entries per row, then among such exact-order-\(p\) tableaux, without a stage-number bound, the infimum of \(\eta\) is zero. More precisely, there is a family of exact-order-\(p\) tableaux depending on a real parameter \(M\ge1\), all with the same finite stage count and row cap \(k\), satisfying
\[
                     \eta=O(M^{-1}).
\tag{3}
\]
For \(p\ge4\), the same family can be chosen so that the relative first-order coefficient condition number of the order-\(p\) bush tree tends to infinity at least as fast as \(M^{p-3}\).

Thus even the actual signed chain condition numbers, on their entire paid range, can approach their optimal values while a nonlinear elementary weight becomes arbitrarily sensitive. In particular above a positive-coefficient order ceiling the infimum is not attained, by the earlier shortest-path equality theorem, but it is still zero. No uniform signed-chain-only gap independent of coefficient size is possible.

## 1. A positive base with all chain conditions exact

Use a single explicit chain of stages numbered \(0,\ldots,p-1\), with \(a_{i,i-1}=1\) for \(i\ge1\), and output weights
\[
 b_i=\frac1{(i+1)!}-\frac1{(i+2)!}\quad(0\le i<p-1),
 \qquad b_{p-1}=\frac1{p!}.
\tag{4}
\]
All coefficients are nonnegative and the row cap is one. A chain weight at a stage is one if its number of edges does not exceed the stage's depth, and zero otherwise. Hence the output weight of the \(n\)-vertex chain is the telescoping sum
\[
                 \sum_{i=n-1}^{p-1}b_i=1/n!,
                       \qquad 1\le n\le p.
\]
Call this base tableau \(B\). Its \(\kappa_n\) equals \(n\) on the whole paid range because each signed relative derivative contribution is nonnegative. The base does not in general satisfy the other tree conditions.

## 2. Isolating the height of a tree weight

Use the height of a rooted tree to mean the largest number of edges along a path from its root to a leaf. Its grade is \(|t|-1\). Chains are exactly the trees whose height equals their grade.

For any explicit tableau \(T\), there is a finite tableau \(T^{[h]}\) with the same row cap such that
\[
 w_t(T^{[h]})=
 \begin{cases}
 w_t(T),&\text{height}(t)\le h,\\
 0,&\text{height}(t)>h,
 \end{cases}
\tag{5}
\]
and every nonzero path from an output stage has length at most \(h\). Here \(w_t\) is the elementary weight.

Construct it by unrolling the predecessor graph separately from each nonzero output stage through depth \(h\). At each node labeled by an original stage \(i\) of remaining depth \(r>0\), create a separate copy of each of its nonzero predecessor slots with remaining depth \(r-1\), and keep its original edge coefficient. At depth zero the row is zero. Arrange all children before their parent and use the original output weight on the root. Different output roots are disjoint. This finite unrolling preserves the row cap, and makes every root-to-predecessor path have length at most \(h\). Induction on tree height proves (5): when the tree fits within the remaining depth its weight is the original recursive value, and otherwise one root child is too tall, making its extension zero.

For \(h\ge1\), the disjoint union of \(T^{[h]}\) and \(T^{[h-1]}\), with the latter's output weights negated, therefore isolates exactly the tree weights of height \(h\). Denote such a block by \(\Delta_h(T)\). It has no nonzero elementary weights at other heights, and its maximum nonzero output-path length is still \(h\). Subtraction here is subtraction of elementary weights via the output row of a disjoint union, not subtraction of stage matrices.

## 3. Isolating a grade while suppressing all linear sensitivities

Fix any tableau \(T\) satisfying all order-\(p\) conditions, with the desired row cap \(k\). Let \(D\) be the disjoint union representing the difference between \(T\) and the base \(B\): its elementary weights are \(w_t(T)-w_t(B)\).

For every pair \(1\le h<d\le p-1\), start with \(\Delta_h(D)\). Choose \(N=p-h\) distinct positive rational numbers \(c_j\), and solve
\[
            \sum_{j=1}^N u_j c_j^\ell=
                 \begin{cases}1,&\ell=d,\\0,&\ell\ne d,\end{cases}
                  \qquad h\le\ell\le p-1 .
\tag{6}
\]
The coefficient matrix is a Vandermonde matrix times an invertible diagonal matrix, so the \(u_j\) exist and are rational. They do not depend on \(M\).

For each \(j\), make a disjoint copy of the height block with its stage coefficients multiplied by \(Mc_j\) and its output weights multiplied by \(M^{-d}u_j\). A tree of grade \(\ell\) has its elementary weight in that copy multiplied by \(M^{\ell-d}u_j c_j^\ell\). Consequently the union of these copies changes the elementary weights through order \(p\) by exactly \(w_t(D)\) when the tree has height \(h\) and grade \(d\), and by zero otherwise, using (5)–(6). This is true at every \(M>0\), not merely asymptotically.

Adjoin all these correction blocks to \(B\). Every nonchain tree through order \(p\) has precisely one height-grade pair \(h<d\), so its weight is corrected from \(w_t(B)\) to \(w_t(T)\). Every chain through order \(p\) is untouched. All order conditions are therefore exact. There are only finitely many disjoint blocks, with stage count and pattern independent of \(M\); none exceeds the row cap \(k\). The base has maximum nonzero output-path length \(p-1\), and every correction has length at most \(p-2\). The chain of order \(p+1\) consequently has zero elementary weight, so the resulting method has exact order \(p\).

Now consider the actual signed relative derivative contributions (1) of a correction block for a chain of grade \(\ell=n-1\). Every chain polynomial is homogeneous of degree \(\ell\) in the stage coefficients and one in the output weights. Its relative derivatives \(a\partial_a f_n,\ b\partial_b f_n\) have the same homogeneity, so in each scaled copy they are multiplied by \(M^{\ell-d}u_j c_j^\ell\). If \(\ell>h\), all such relative derivative contributions vanish structurally: a nonzero contribution requires a nonzero path of length \(\ell\), and differentiating a zero coefficient still gives zero after multiplication by that coefficient. If \(\ell\le h<d\), their total absolute value is \(O(M^{\ell-d})=O(M^{-1})\). The derivative sums of the disjoint blocks add because their nonzero variables are disjoint (cross-block zeros contribute no relative derivative). The base contributes exactly \(n\). This proves (3).

## 4. The nonlinear sensitivity diverges

For \(p\ge3\), already the three-vertex bush weight of the base is wrong:
\[
 w_{\text{three-vertex bush}}(B)
   =\mathbf b^\top\mathbf c^{\odot2}=\frac12
   \ne\frac13=w_{\text{three-vertex bush}}(T).
\]
Indeed every positive-depth stage of (4) has clock one. The height-one, grade-two correction block therefore has at least one unscaled root stage with both its output weight \(b_i\ne0\) and clock \(c_i\ne0\). It has at least one copy with \(u_j\ne0\) in (6). In that copy, for the order-\(p\) bush tree \(w_t=\mathbf b^\top\mathbf c^{\odot(p-1)}\), the absolute relative derivative contribution of its output coefficient is
\[
 \left|b_i'\partial_{b_i'}w_t\right|
     =|u_j b_i|\,c_j^{p-1}|c_i|^{p-1}\,M^{p-3}.
\tag{7}
\]
This is a single term in the actual signed relative-derivative sum for the bush; it cannot be cancelled by a derivative in another output coefficient. Normalizing by the bush factorial \(t!=p\) preserves the divergence. Thus for \(p\ge4\) its condition number diverges at least at the asserted rate, while all the chain condition numbers approach their individual minima.

The absolute elementary-weight factors also diverge: the absolute tableau's contribution at that stage is at least \(|b_i'|\,|c_i'|^{p-1}\), the magnitude in (7), since the absolute row sum is at least the magnitude of the row sum. The result is consistent with the earlier uniform absolute conditioning gap above a positive-order ceiling, and with the quantitative signed-chain versus absolute tradeoff that includes a row-norm factor. It shows why one cannot remove that factor and hope for a uniform signed-chain gap.

## 5. Exact rational example with row cap one

A simple positive order-four source tableau, with nine stages and row cap one, is enough to demonstrate the effect. Use an origin stage with output weight \(1/6\). For each output clock \(x=1/2,1\) with respective weight \(B_x=2/3,1/6\), use the following two stage components, sharing only the origin:
- one row of clock \(x\) with predecessor the origin, output weight \(B_x/4\);
- a three-edge chain from the origin with successive stage coefficients \(x/3,2x/3,x\), output weight \(3B_x/4\) on its final stage.

The two local predecessor ratios are \(0,2/3\) with probabilities \(1/4,3/4\); their first and second moments are \(1/2,1/3\). The middle predecessor of the three-edge chain has its grade-two stage profile exact. The output Simpson weights integrate degree three. The companion replay verifies all eight order-at-most-four elementary weights exactly (and the order-five chain vanishes).

Apply §§1–3 to this source at \(p=4\), choosing \(c_j=j\) in (6). The resulting family has a fixed 226 stages, each row still with at most one nonzero entry. The exact relative signed chain conditions are
\[
 \begin{aligned}
 \kappa_1-1&=20/M^2+29/(3M^3),\\
 \kappa_2-2&=32/M+20/M^2,\\
 \kappa_3-3&=12/M,\\
 \kappa_4-4&=0 .
 \end{aligned}
\tag{8}
\]
Thus for \(M\ge1\), \(\eta=32/M+20/M^2\). In contrast the actual normalized signed relative derivative of the four-vertex bush has condition number
\[
                           188+384M .
\tag{9}
\]
In this row-one example the bush derivative sum is \(16\sum_i|b_i c_i^3|\), because each row has at most one entry. The exact replay computes the coefficients in (8)–(9) by block homogeneity, in addition to checking all eight order conditions and the next chain at several rational parameters. This is not a new practical RK method: the point is to falsify chain-only coefficient sensitivity as a robust descriptor across unrestricted tableaux.

No claim is made about minimizing the stage count of these counterexamples, or about a fixed minimal-stage family. Their stage count is finite and independent of the diverging parameter.
