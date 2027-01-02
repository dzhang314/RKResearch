# Tall-tree cancellation controls cancellation on all rooted trees

Consider a Runge–Kutta tableau over an ordered field, not necessarily explicit. Absolute values and positive parts of matrices or vectors are taken entrywise. Define the nonnegative tall-tree gaps
\[
 d_j\coloneqq |\mathbf b|^T |A|^j\mathbf1-\mathbf b^T A^j\mathbf1
 \qquad(j\ge0),
 \qquad K\coloneqq\max_i\sum_j|a_{ij}|.
\tag{1}
\]
A tall-tree gap is twice the total absolute weight of negatively signed stage-index paths of that length.

**Theorem.** For a rooted tree \(t\) of order \(n\), with vertex depths \(h(v)\) measured from its root at depth zero, let \(w_t=\mathbf b^T\boldsymbol\Phi_t(A)\) denote its elementary weight, \(w_t^+\) the weight of the tableau \((A_+,\mathbf b_+)\) obtained by deleting all negative entries, and \(w_t^{\rm abs}\) the weight of \((|A|,|\mathbf b|)\). Then
\[
 \boxed{\begin{aligned}
 |w_t-w_t^+|&\le \tfrac12\sum_{v\in t}K^{n-1-h(v)}d_{h(v)},\\
 0\le w_t^{\rm abs}-w_t&\le\sum_{v\in t}K^{n-1-h(v)}d_{h(v)} .
 \end{aligned}}
\tag{2}
\]
The same proof applies over every ordered field and uses no triangularity, consistency, or order hypotheses. In particular the tallest path suffices to determine how many gaps are needed in the estimate.

**Proof.** Expand the elementary weight as a sum over assignments of stage indices to the vertices:
\[
 w_t=\sum_{\ell:V(t)\to\{1,\ldots,s\}}
         b_{\ell(r)}\prod_{(u,v)\in E(t)}a_{\ell(u),\ell(v)} .
\tag{3}
\]
Here \(r\) is the root and edges are directed from parent to child. Taking absolute values of individual factors gives precisely the expansion of \(w_t^{\rm abs}\).

Deleting negative entries removes exactly those summands having at least one negative factor, with zero summands irrelevant. In each such assignment choose a negative factor at the smallest depth where one occurs (the root factor is \(b_{\ell(r)}\)). The path from the root through that factor has negative product, since its preceding factors are positive. Thus the total magnitude of removed terms is bounded by summing, over vertices \(v\), all assignments whose root-to-\(v\) path product is negative. Repeated counting only increases the bound.

For a fixed assignment along that path, sum the magnitudes of the factors on all remaining edges, working from the leaves towards the path. Each remaining edge contributes a factor at most \(K\); there are \(n-1-h(v)\) such edges. Summing the absolute weights of the negative paths gives \(d_{h(v)}/2\), by expanding (1). This proves the first inequality by the triangle inequality. For the second inequality only negatively signed whole-tree terms contribute to the gap, each with twice its magnitude. These terms are a subset of the removed terms. \(\square\)

## Consequences for stage counts and conditioning

* If \(d_0,\ldots,d_{p-1}=0\), replacing the tableau by its entrywise positive part preserves **every** elementary weight through order \(p\). In fact it suffices to require zero gaps up to the height of any particular tree. This result concerns the stage-index products before cancellation, not the stability polynomial alone.
* For an order-\(p\) tableau, \(d_j=|\mathbf b|^T|A|^j\mathbf1-1/(j+1)!\) for \(j<p\). Thus zero gaps in all the paid tall-tree conditions suffice for a fully nonnegative tableau with the same elementary weights through order \(p\), via clipping. Conversely fully nonnegative tableaux automatically have zero gaps, so the minimum widths of the two classes agree. In particular an ERK or DIRK tableau of order \(p\) with no such cancellation must obey the [cubic-logarithmic stage lower bound](NONNEGATIVE-STAGE-COMPLEXITY.md). Its zero-cancellation width is \(\Theta(p^3\log p)\), since the fully nonnegative constructions attain that scale. In the strict SDIRK class at order at least two, the common diagonal is automatically positive under the zero-gap hypothesis: $d_0=0$ forces nonnegative output weights, and a negative common diagonal would then give a negative length-one path at every positive output. Thus clipping preserves strictness as well. The positive-diagonal constructions give the upper bound in the strict class.
* If \(K\le1\), each gap is at most \(D\) through degree \(p-1\), and the tableau satisfies the order conditions through \(p\), then its entrywise positive part satisfies
\[
 |t!w_t^+-1|\le \tfrac12|t|\,t!D
 \quad (|t|\le p).
\]
The absolute tableau has the corresponding bound without the factor \(1/2\). In particular, small tall gaps constrain the cancellation of all the branching conditions, albeit not with a uniform-in-order relative constant. This is a deterministic algebraic bound, not a floating-point roundoff model. A small absolute gap need not mean a small factorial-relative tree error at high order.

One must include every path length used by the tree: if \(\mathbf b=(-1,1)\), \(A=\operatorname{diag}(-1,1)\), the gap at length 1 is zero even though the length-zero gap is positive and the three-vertex bush has nonzero cancellation. Likewise \(d_0=0\) alone cannot control negative stage coefficients. The estimates distinguish the output norm \(\|\mathbf b\|_1\) from higher path cancellations.

Exact checks on signed rational and sparse tableaux, including branching and the zero-mass case, are in `check_tall_cancellation.py`. The original proof of the full quantitative inequality (2) is a written combinatorial proof; a later Lean certificate for the same sharp bound is given below. The zero-gap implication is also proved directly in Lean in [TallCancellation.lean](../../lean/RKCert/ReviewedNative/TallCancellation.lean): a row where the local length-one gap vanishes is nonnegative; its positive taps reach stages where all local gaps of one smaller depth vanish. Induction on the Butcher product then shows that any replacement of negative entries leaves the relevant weight vector unchanged. The global output-gap hypothesis gives this induction on every output-supported stage. The theorem `clip_preserves_order` states the original denominator-cleared `HasOrder` preservation with matrix powers, while `common_diagonal_positive` and `clip_preserves_zero_entries` handle the triangular classes. The local argument requires only a linear ordered commutative ring, not a field.
All fourteen named proof entries pass the axiom audit on Lean 4.34.1, 4.36.0 and 4.37.1.

## Lean-certified cumulative bound

A simpler, somewhat weaker quantitative inequality permits a direct
inductive proof without formalizing index assignments. Put
\(M\ge\max(1,K)\), let \(n\) be the order and \(h\) the height of the tree,
and write \(D_h=\sum_{j=0}^h d_j\). Then
\[
 |w_t-w_t^+|\le nM^{n-1}D_h.
\]
Consequently the denominator-cleared defect of a clipped order-\(p\)
tableau is at most \(t!\,nM^{n-1}D_h\) for \(|t|\le p\).
Unlike (2), this bound is proved over any linearly ordered commutative
ring, without division.

For the direct induction let \(g_k(i)=(|A|^k\mathbf1)_i-
(A^k\mathbf1)_i\). The elementary inequality
\[
 \max(a,0)(y-x)\le |a|y-ax\qquad (|x|\le y)
\]
implies \(A_+\mathbf g_k\le\mathbf g_{k+1}\) entrywise, so the
cumulative local gap through depth \(k\), transported by \(A_+\),
is bounded by the cumulative gap through depth \(k+1\). The triangle
inequality gives \(|\boldsymbol\Phi_t(A)_i|\le M^{n-1}\).
Splitting each product in the Butcher-product recursion into its two
differences and using the cumulative-gap transport gives
\[
 |\boldsymbol\Phi_t(A)_i-\boldsymbol\Phi_t(A_+)_i|
 \le (n-1)M^{n-1}\sum_{k=0}^h g_k(i).
\]
The same scalar inequality for the output coefficients gives the stated
elementary-weight bound. This proves robust clipping even if the
absolute tall-tree gaps are nonzero, using only the Butcher-product
recursion and ordered-ring arithmetic.

See [TallCancellationQuantitative.lean](../../lean/RKCert/ReviewedNative/TallCancellationQuantitative.lean),
particularly `phi_clip_bound`, `weight_clip_bound`, and
`order_clip_defect`. The sharper constants in (2) are formalized separately below.

All 23 named proof entries were checked on Lean 4.34.1, 4.36.0 and 4.37.1, with only the standard kernel axioms.

## Full sharp inequality certified

The cumulative estimate above is not needed for the constants in (2).
The depth-dependent sum has a direct recursion which avoids indexing
individual stage assignments and works over a linearly ordered
commutative ring. Retain the factor 2 on the left of the clipping
inequality so no division is needed.

For a sequence \(g\) and a rooted tree \(t\), let \(e(t)=|t|-1\).
The sum over its nonroot vertices, with the depth parameter shifted
by \(k\), is
\[
 B_t(g,k)\coloneqq
 \sum_{v\ne r} K^{e(t)-h(v)}g(k+h(v)).
\]
If \(t\triangleleft u\) is the Butcher product attaching the root of
\(u\) as a child of the root of \(t\), then
\[
 B_{t\triangleleft u}(g,k)
 =K^{e(u)+1}B_t(g,k)+K^{e(t)}
 \bigl(K^{e(u)}g(k+1)+B_u(g,k+1)\bigr).
\]
The leaf has an empty sum. This recursion is precisely the definition
of `depthBudget` in Lean. It is a positive linear expression in the
sequence when \(K\ge0\).

To prove the sharp bound, use the elementary inequalities
\[
 \begin{aligned}
 2|ab-cd|&\le 2|a-c||b|+|c|\,2|b-d|,\\
 2|a-a_+|&=2\bigl||a|-a_+\bigr|=|a|-a.
 \end{aligned}
\]
The first gives a common dot-product perturbation lemma. The second
handles the signed and absolute tableaux simultaneously in that lemma.
The local tall-gap transport from the preceding section, applied to
the positive linear depth-budget recursion, proves
\[
 2|\boldsymbol\Phi_t(X)_i-\boldsymbol\Phi_t(A_+)_i|
 \le B_t(g_{\cdot}(i),0),\qquad X\in\{A,|A|\}.
\]
Here the separate row bound \(|\boldsymbol\Phi_t(X)_i|\le K^{e(t)}\)
follows by induction. Applying the same dot-product inequality at the
output adds the root contribution \(K^{e(t)}d_0\) and transports the
remaining terms to the global gaps \(d_j\). The triangle inequality
between the signed and absolute weights through the clipped weights
gives the second estimate of (2). The nonnegativity of the absolute
gap also follows directly by induction on the Butcher product.

This proves both constants of (2), including the case \(K=0\).
In [TallCancellationSharp.lean](../../lean/RKCert/ReviewedNative/TallCancellationSharp.lean)
the entry points are `signed_clip_depth_bound` (twice the absolute
clipping error) and `weight_abs_gap` (nonnegativity and full sharp
bound). The right side is `paidBudget`, the sum over all vertices.
No field, division, triangularity, or order-condition hypothesis
is used.

All 14 named proof entries in the sharp module pass on Lean 4.34.1, 4.36.0 and 4.37.1 with only the standard kernel axioms.

The cumulative and sharp certificates now share one tree induction and
one dot-product perturbation lemma. The former cumulative estimates
are corollaries of the uniform upper bound on the sharp depth budget;
their original theorem names, and the sharp module import path, remain
available. Thus the weaker certificate is no longer maintained as a
second independent proof.

All 37 pre-existing named proof entries and the new uniform-budget lemma pass the same three Lean pins. The two source modules total 527 lines rather than 547.

A linear-length prefix of zero tall gaps already forces the same
cubic-logarithmic width. More generally, see the
[shallow cancellation packing tradeoff](SHALLOW-CANCELLATION-PACKING.md):
the lower bound is Ω(p q² log q) when the gaps vanish through length q
and q is sufficiently large, even if all later gaps are unrestricted.
