# A finite B-series prefix and lower-order conditioning do not bound higher-order conditioning

Status: mathematical proof and exact polynomial replay, independently peer audited. This extends the earlier bounded-abscissa order-four example to any chosen nonlinear grade and an arbitrarily long finite prefix of elementary weights. It does not claim that all absolute nonlinear tree monomial factors stay bounded.

**Theorem.** Fix an explicit Runge–Kutta tableau, an integer \(N\ge4\), and \(K\ge N\). There is a family of explicit tableaux, with a fixed finite number of stages and fixed abscissae, such that:

1. Every elementary weight through order \(K\) agrees exactly with the original tableau; the entire stability polynomial agrees exactly as well.
2. For every tree of order \(<N\), the actual relative coefficient condition number converges to the condition number of the original tableau. This holds also for every chain of every order. The absolute chain monomial factors converge too.
3. The actual relative coefficient condition number of the order-\(N\) tree consisting of a root with one leaf and an \((N-2)\)-vertex bush attached diverges.

If the original tableau's abscissae lie in \([0,1]\), all abscissae of the family do. If the original tableau is of exact order \(p\) and \(K\ge p+1\), every member has exact order \(p\). The family can consist of minimal realizations of their full B-series whenever the original tableau is a minimal realization.

The additional stage count depends on \(N\) and \(K\), but not on the diverging parameter. Thus, for a prescribed finite prefix of elementary weights, a condition-number profile measured only at lower grades can miss arbitrarily severe nonlinear coefficient sensitivity. This is distinct from claiming that a finite cutoff depending on the stage count is insufficient for identifying a full-series realization.

## 1. Add stages that are undetectable by the prescribed tree weights

Put \(d=N-2\ge2\). Choose \(d\) distinct numbers \(x_1,\ldots,x_d\in(0,1)\), different from all the original tableau's abscissae, and one further number \(a\in(0,1)\) different from these and the original abscissae. Define
\[
 v_i\coloneqq\frac1{\prod_{j\ne i}(x_i-x_j)} .
\tag{1}
\]
Comparing the coefficient of degree \(d-1\) in the Lagrange interpolation formulas gives
\[
 \sum_i v_i x_i^r=0\quad(0\le r<d-1),
       \qquad \sum_i v_i x_i^{d-1}=1 .
\tag{2}
\]

Leave all the existing entries of the original tableau unchanged. Add \(d\) predecessor stages, each having only one nonzero coefficient, \(x_i\), pointing to the original first stage. These predecessor stages have zero output weights. Their abscissae are exactly \(x_i\). Every nonleaf weight vector vanishes at the original first stage. Consequently the value of \(\Phi_t\) at predecessor \(i\) is \(x_i^{|t|-1}\) if \(t\) is a bush, including the leaf, and zero otherwise.

Let \(w_i=a/d\), and set \(q=\lfloor(K-1)/d\rfloor\ge1\). Add \(q+2\) further stages, indexed by \(j=0,\ldots,q+1\), with no dependence on one another: each has coefficients only into the \(d\) new predecessor stages, given by the row
\[
       w+(j+1)M v
\tag{3}
\]
for a positive parameter \(M\). Its output weight is
\[
       M^{-3/2}(-1)^j\binom{q+1}{j}.
\tag{4}
\]
By (2) the abscissa of every row (3) is \(a\), independent of \(M\).

For any rooted tree \(t\) with children \(u_1,\ldots,u_\ell\), the value of its Butcher weight vector at such a stage equals
\[
       \prod_{\alpha=1}^{\ell}
        \left[w^\top\Phi_{u_\alpha}
                    +(j+1)M v^\top\Phi_{u_\alpha}\right],
\tag{5}
\]
where the vectors inside the pairings are restricted to the new predecessor stages. By (2), the term multiplying \((j+1)M\) is zero whenever \(|u_\alpha|<d\). Thus (5) is a polynomial in \((j+1)M\) of degree at most \(\lfloor(|t|-1)/d\rfloor\).

For \(|t|\le K\) this degree is at most \(q\). The finite-difference weights in (4) annihilate every polynomial of degree at most \(q\). It follows that the contribution of all the new output stages to the elementary weight of \(t\) is exactly zero. The existing stages have not changed, proving the prefix equality. Each new output stage has paths of length at most two, and its weight for a chain of at most three vertices is affine in \((j+1)M\). Hence the added contribution to every chain is zero: for the short chains by the same finite difference, for all longer chains by the path length. This proves the full stability polynomial equality.

The exact-order assertion follows since the first failing order-\((p+1)\) elementary weight of the original method is included in the preserved prefix when \(K\ge p+1\). The construction adds only \(d+q+2\) stages, and only \(1\) or \(d\) predecessor entries per additional row. All new abscissae lie in \([0,1]\). If the original tableau and the chosen clocks are rational, one can set \(M=m^2\) with integer \(m\) to obtain entirely rational tableaux.

## 2. Lower signed sensitivities remain, but one nonlinear direction grows

For a tree \(t\) define its actual normalized relative coefficient condition number by
\[
 \begin{split}
 w_t&\coloneqq\mathbf b^\top\Phi_t(A),\\
 \kappa_t&\coloneqq t!\left(\sum_i|b_i\partial_{b_i}w_t|
                     +\sum_{i>j}|a_{ij}\partial_{a_{ij}}w_t|\right).
 \end{split}
\tag{6}
\]
This uses the signed elementary-weight polynomial before taking the derivative's absolute values. It is not the condition number of the monomial majorant.

In this construction, the original elementary-weight contribution and the added one depend on disjoint sets of nonzero tableau coefficients. The new predecessors refer only to the original first stage, whose weight-vector values are constant (zero except for the leaf). Consequently the old relative derivatives are unchanged, and the extra derivative norm is precisely the new componentwise absolute derivative sum. Zero coefficients cause no extra relative derivative term.

Consider a tree of order \(|t|\le N-1=d+1\). If any child has order at least \(d\), it is the only child, by the order budget. In that case (5) is a single factor of size \(O(M)\). Otherwise every factor of (5) is bounded independently of \(M\).

A componentwise relative derivative of any single factor in (5), whether with respect to one of its own row coefficients or to a predecessor coefficient, is \(O(M)\): the predecessor profiles are independent of \(M\) and the entries in (3) have size at most \(O(M)\). In the latter case their derivatives multiply these entries. The product rule therefore gives \(O(M)\) for every relative derivative of the whole product for \(|t|\le d+1\): all undifferentiated factors are bounded unless there is only one factor. Differentiating the output weight itself yields the same estimate. Multiplication by \(M^{-3/2}\) in (4), and summation over the fixed finite number of new coefficients, give
\[
          0\le\kappa_t(\text{new})-\kappa_t(\text{original})
                         =O(M^{-1/2})\qquad(|t|\le d+1).
\tag{7}
\]
The identical conclusion for every chain follows directly by its path expansion: at most one edge in each added path has size \(O(M)\); all others are fixed. This also proves convergence of the absolute chain monomial factors. The added monomials and their relative derivatives vanish identically for chains of order greater than three.

For the first growing nonlinear sensitivity, let \(u\) be the \(d\)-vertex bush and \(t\) the tree with two children, \(u\) and the leaf. Then \(|t|=d+2=N\) and \(t!=Nd\). By (2), at an added output stage the child-\(u\) factor in (5) equals
\[
                   w^\top (x_i^{d-1})_{i=1}^d+(j+1)M .
\tag{8}
\]
Its leaf factor is the constant \(a\).

At the first added output stage (index \(j=0\)), the relative derivative with respect to its \(i\)-th row entry is obtained by differentiating these two factors. Including that stage's output weight, the normalized relative derivative equals
\[
 Nd\,M^{-3/2}(w_i+Mv_i)
      \left[w^\top(x_i^{d-1})_{i=1}^d+M+a x_i^{d-1}\right].
\tag{9}
\]
There are no successors of this output stage, so (9) includes all contributions for this coefficient. Its absolute magnitude is
\[
                         Nd\,|v_i|M^{1/2}+O(M^{-1/2}),
\tag{10}
\]
which diverges. The leading constant is nonzero by (1). In particular \(\kappa_t\) diverges despite (7), the exact stability equality and the exact equality of all elementary weights through order \(K\).

The separation arises because the row sum is fixed by cancellation while the high-child factor (8) grows. Differentiating the row sum multiplies this growing factor by an additional \(O(M)\) relative coefficient. The signed derivative bound at lower grades does not see that product. The absolute **nonlinear** tree monomial factors need not follow the lower signed derivatives; for example the absolute row sums already grow in (3). Thus this result does not invalidate scores containing independent information about those absolute nonlinear factors or coefficient magnitudes.

## 3. The new stages cannot be removed by canonical full-series reduction

Suppose the original tableau has distinct weight-vector profiles at its stages and every original stage is connected to a nonzero output weight by an active path, as is the case for a minimal full-series realization over the real numbers.

The new predecessor stages have distinct abscissae, different from the original clocks. The new output stages all have abscissa \(a\), another different value. They distinguish one another by the order-\((d+1)\) weight vector of the extension of the \(d\)-vertex bush: its entries are (8), distinct for every \(M>0\). Thus no profiles merge. Every new output weight (4) is nonzero. Each new predecessor is connected to these output stages, since for all sufficiently large \(M\) every entry of (3) is nonzero. The existing paths have not changed.

Weight vectors span the entrywise algebra generated by their entries, so distinct profiles imply that the coordinate indicators belong to their linear span. A nonzero output path to any stage, together with these indicators at each vertex of the path, supplies a stump row equal to a nonzero multiple of the coordinate extraction at that stage. The pairing of formal linear combinations of trees and stumps therefore has rank equal to the total number of stages. Any other realization of the same complete B-series has that same pairing and at least this many stages. This proves minimality for all sufficiently large \(M\), using only the coordinate-algebra and active-path characterization.

The exact replay checks every elementary-weight prefix cancellation as a polynomial identity in \(M\), not merely at sample parameters. It also checks degree at most one for every lower relative derivative before multiplication by \(M^{-3/2}\), including the contributions from the predecessor coefficients, and verifies the nonzero quadratic leading coefficient in (9). The tests cover target grades \(4,5,6,7,8,10\) and prefixes through grade \(12\); the proof is uniform in the two integers.
