# A single quadratic-seed fibre must distinguish a tree at the next unpaid order

Let a real strictly explicit 25-stage tableau satisfy the ordinary rooted order conditions through order sixteen. Use the original full and pure spaces \(E_m,F_m\) in grade \(m\) (tree size minus one). Put
\[
 \mathbf c\coloneqq A\mathbf 1,\qquad
 Y\coloneqq I-\operatorname{diag}(\mathbf c),\qquad N\coloneqq A^{\mathsf T},
 \qquad \mathbf d\coloneqq 2N Y\mathbf b-Y^2\mathbf b.                       \tag{1}
\]
Assume \(f_8=9,\ N\mathbf b=Y\mathbf b,\ \dim L_6=7\), and that the nonzero entries of \(\mathbf d\) have a single reflected clock \(a=1-c_i\). Suppose each original \(E_7\) column is constant on those physical sites. The latter hypothesis is automatic in the [matched one-label case](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md), where the largest clock-invariant subspace of \(L_4\) has dimension one. We do not assume it for unmatched cases.

**Theorem.** The actual column \(N\mathbf d\) annihilates every original weight vector of a tree of size at most thirteen, but not all weight vectors of size fourteen. In particular \(\mathbf d\notin E_{14}^{\perp}\). Deleting the last physical site of this fibre and explicitly correcting the last stage gives a strict 24-stage method of order fifteen with the following property: among all size-sixteen trees its only possible nonzero elementary-weight errors come in opposite pairs on
\[
                           [[w]],\qquad [w]\mathbin{\#}[\bullet],
                              \qquad |w|=14.                                  \tag{2}
\]
At least one pair is nonzero. Thus the corrected tableau has order *exactly* fifteen. This excludes the chart with \(N\mathbf d\perp E_{13}\), not every 25-stage tableau in the matched one-label case.

## The corrected tableau

By the [original rank and terminal census](../erk16-width25-eighth-nine-backward-census/README.md) the actual terminal \(t=25\) has \(b_t\ne0,\ c_t=1,\ d_t=0\). The original order conditions pay \(\mathbf d\perp E_{13}\) (grade plus three is at most sixteen). Let \(j\) be the last site with \(d_j\ne0\). For every \(i>j\), the equality \(2[N Y\mathbf b]_i=[Y^2\mathbf b]_i\) and strict upper triangularity show by backward induction that \([Y\mathbf b]_i=0\). Consequently \(d_j=-a^2 b_j\ne0\); in particular \(a,b_j\ne0\) and \(j<t\).

Write \(\Pi\) for physical restriction deleting \(j\), and introduce the row
\[
                        \boldsymbol\lambda^{\mathsf T}
                                    \coloneqq \mathbf d^{\mathsf T}/d_j.       \tag{3}
\]
Let \(R\) be the unique linear reconstruction from the retained coordinates whose image has zero \(\boldsymbol\lambda^{\mathsf T}\)-read. Thus \(R\Pi=I-\mathbf e_j\boldsymbol\lambda^{\mathsf T}\). Its donors lie strictly before \(j\), and every donor has clock \(c_j\). In particular \(R\) preserves the constant column and commutes with multiplication by the respective physical clocks. In the retained coordinates put
\[
 \boldsymbol\beta\coloneqq R^{\mathsf T}\mathbf b,\qquad
 \mathbf h^{\mathsf T}\coloneqq \boldsymbol\lambda^{\mathsf T} A R,\qquad
 \mathbf v\coloneqq (b_j/b_t)\Pi\mathbf e_t,\qquad
 B\coloneqq\Pi A R+\mathbf v\mathbf h^{\mathsf T}.                             \tag{4}
\]
The extra term changes only the original terminal row and reads only sites strictly before \(j\): \(\boldsymbol\lambda^{\mathsf T}A\) is supported there. Thus \(B\) is strictly lower triangular. We have \(B\mathbf1=\Pi\mathbf c,\ R\mathbf v=(b_j/b_t)\mathbf e_t,\ \boldsymbol\beta^{\mathsf T}\mathbf v=b_j,\ A\mathbf e_t=0,\ \boldsymbol\lambda^{\mathsf T}A\mathbf e_j=0\).

## Which elementary weights change?

Below \(\boldsymbol\Phi_u(A)\) and \(\boldsymbol\Phi_u(B)\) denote the respective Butcher weight vectors. The relevant physical difference is
\[
             D_u\coloneqq\boldsymbol\lambda^{\mathsf T}\boldsymbol\Phi_u(A).
                                                                                \tag{5}
\]
It is zero when \(|u|\le14\). For any tree with at most sixteen vertices, at most one child of its root can have size greater than seven: the sum of the child sizes is at most fifteen. Every smaller child \(z\) contributes the factor \(A\boldsymbol\Phi_z(A)\in E_7\), constant on the support of \(\boldsymbol\lambda\). If there is a larger child and its size is at most thirteen, its extension still has size at most fourteen and hence zero \(D\). Consequently \(D_u=0\) whenever every child of \(u\) has size at most thirteen. This uses constancy only for the *other* factors, not for the large child.

If \(|u|\le14\), induction gives \(\boldsymbol\Phi_u(B)=\Pi\boldsymbol\Phi_u(A)\): each child is reconstructed exactly, and the extra term in (4) reads \(D_{[z]}=0\) for every such child \(z\). If \(|u|=15\), all children are still reconstructed exactly. The extra term can act only for a single size-fourteen child, that is, for a unary root. The preceding paragraph gives
\[
           \boldsymbol\Phi_u(B)=\Pi\boldsymbol\Phi_u(A)+\mathbf v D_u
                                      \qquad (|u|=15).                          \tag{6}
\]
Since \(\boldsymbol\beta^{\mathsf T}\Pi=\mathbf b^{\mathsf T}-b_j\boldsymbol\lambda^{\mathsf T}\), (6) proves equality of every elementary weight through size fifteen.

It remains to enumerate the roots of size-sixteen trees. For a unary root \([u]\), use (6). Its child reconstructs as
\(R\boldsymbol\Phi_u(B)=\boldsymbol\Phi_u(A)+(R\mathbf v-\mathbf e_j)D_u\).
The two vanishing matrix products after (4) therefore give, before multiplication by the output row,
\[
        \boldsymbol\Phi_{[u]}(B)=\Pi\boldsymbol\Phi_{[u]}(A)
                         -\Pi A\mathbf e_j D_u+\mathbf v D_{[u]}.               \tag{7}
\]
Multiplication by \(\boldsymbol\beta^{\mathsf T}\) leaves error \(-ab_jD_u\), because \(\boldsymbol\beta^{\mathsf T}\Pi A\mathbf e_j=\mathbf b^{\mathsf T}A\mathbf e_j=ab_j\). Formula (6) and the child-size observation give \(D_u=0\) unless \(u=[w]\) with \(|w|=14\).

A nonunary root with a size-fourteen child \(w\) has exactly one other child, the one-vertex tree. Its stage vector is consequently \(\mathbf c\odot A\boldsymbol\Phi_w(A)\) on the original tableau. The missing coordinate has clock \(c_j=1-a\), whereas the correction is at clock \(c_t=1\). The error is \(b_j(c_t-c_j)D_{[w]}=ab_jD_{[w]}\). At every other nonunary root all children have size at most thirteen, so neither the correction nor the \(\boldsymbol\lambda\)-read contributes. Equivalently the two errors in (2), in the indicated order, are
\[
                  -ab_jD_{[w]},\qquad +ab_jD_{[w]},\qquad
        D_{[w]}=\mathbf d^{\mathsf T} A\boldsymbol\Phi_w(A)/d_j.               \tag{8}
\]
These are differences from the *respective* required elementary weights, not an equality between their tree factorials.

If they all vanished, (4) would be a 24-stage order-sixteen explicit tableau, contradicting the [known 25-stage lower bound](../erk16-arbitrary-ring-floor25/README.md). On sizes less than fourteen, the read on the right of (8) vanishes already by \(\mathbf d\perp E_{13}\). This proves the theorem.

**Exact replay.** The standard-library `replay.py` enumerates all 235,381 rooted trees of size sixteen: 32,973 of each of the two exceptional shapes and 169,435 others. On a separate synthetic integer tableau satisfying the local fibre and terminal identities, it compares all elementary-weight differences directly and obtains a nonzero opposite pair. This checks the tree enumeration, signs and shape accounting, not the existence of an order-sixteen width-25 tableau. The mathematical argument above is written; no new Lean theorem is claimed.
