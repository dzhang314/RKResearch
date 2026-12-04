# Paired causal compression constrains the full-rank Lobatto chronology

In the [thirteen-coordinate Lobatto chart](../erk16-three-label-lobatto-thirteen-pure-geometry/README.md) with full weighted rank \(r=3\), there are ten nonorigin silent sites, three seed pairs, and nine individually live outside Lobatto sites. The earliest completed seed pair is preceded by at least six distinct live outside clocks. In addition, at the completion of each seed pair, at most one of the nonseed numerical clocks supporting the actual reverse head occurs later. This is a proper chronology restriction, not a proof that the chart is empty.

## 1. A paired pure-vector compression lemma

In an actual strictly explicit tableau, let \(i<j\) be two positions and
\(\lambda^{\mathsf T}\coloneqq\mathbf e_j^\mathsf T-\mathbf e_i^\mathsf T\).
Suppose \(\lambda^\mathsf T\) annihilates \(E_{k-1}\) and there is a pure vector \(\mathbf u\in F_k\) supported on the physical suffix at and after \(j\), with \(u_j=1\). This implies \(\lambda^\mathsf T\mathbf u=1\). Then one can delete the stage \(j\) preserving every elementary weight through the original paid order.

Indeed let \(\Pi\) discard \(j\), let \(R\) rebuild that coordinate as the coordinate at \(i\), and put
\[
          Q\coloneqq I-\mathbf u\lambda^\mathsf T,\qquad
          B\coloneqq\Pi Q A R,\qquad
          \boldsymbol\beta\coloneqq R^\mathsf T\mathbf b .
\tag{1}
\]
The operator \(Q\) is lower triangular, because its rank-one correction only reads at and before \(j\) and only writes at and after \(j\). The embedding \(R\) is causal in the retained order. Hence \(\Pi QAR\) is strictly lower triangular. Also \(\lambda^\mathsf T Q=0\), and \(\ker\lambda^\mathsf T\) is exactly the coordinate algebra of vectors whose entries at \(i,j\) agree. Thus a componentwise product of child vectors \(QA R\boldsymbol{\Phi}_\rho(B)\) is in \(\ker\lambda^\mathsf T\), where \(R\Pi\) acts as identity. The lifted recursion for \(R\boldsymbol{\Phi}_\tau(B)\) on the original positions consequently uses \(Q A\) at every child extension and the original pointwise product. Its one-vertex value is \(\mathbf1\), since \(R\) preserves the constant.

For trees of order at most \(k\), the lifted weight vectors equal the original ones: at every child extension the grade is at most \(k-1\), so the correction in \(Q\) vanishes by the assumed annihilation. In general their difference belongs to the original pure space of the corresponding grade, by induction. Advancing a lower difference by \(A\) raises its paid pure grade by one, and a new \(Q\)-correction is a multiple of \(\mathbf u\in F_k\) and occurs only from grade \(k\) onward. The componentwise product difference is then pure at the sum of the child-extension grades. Pairing with the original \(\mathbf b^\mathsf T\) annihilates every such difference at each paid order. Since the reduced output \(\boldsymbol\beta\) pairs with precisely this lifted vector, all paid elementary weights are preserved.

The compensating \(\mathbf u\) need not be a coordinate axis or supported on the pair's clock. The required equality of the two lifted coordinates, and hence the pointwise-product step, is enforced by the two-site functional itself.

## 2. Construct the compensating pure vector if a pair completes too early

Choose the seed pair whose later site \(j\) occurs first among the three later sites. Its normalized signed row is \(\lambda^\mathsf T\) from the lemma; it belongs to \(U\subset E_{11}^\perp\) since the actual two seed entries cancel. Suppose there are four later live outside sites at distinct clocks. Both other seed fibres have a later physical member after \(j\), with nonzero seed entries at two different numerical clocks.

Set \(u_j=1\) and allow \(\mathbf u\) to have more entries only at these two later seed sites and four later outside sites. By the [exact \(F_{12}\) characterization](../erk16-three-label-lobatto-thirteen-pure-geometry/README.md#2-exact-eighth-and-twelfth-pure-spaces), first choose the two seed entries to kill the pairings with \(\mathbf d,Y\mathbf d\). Their two-by-two matrix is invertible (nonzero seed entries at distinct clocks). The outside sites have zero quadratic seed, so they do not affect these two equations. On them choose the remaining four entries to kill the four moments \(\mathbf b^\mathsf T C^m\mathbf u\) for \(0\le m\le3\). The weighted Vandermonde matrix is invertible because the four clocks are distinct and the four individual weights are nonzero. The literal-origin constraint is automatic from support. Thus \(\mathbf u\in F_{12}\), with \(u_j=1\) and causal support.

Apply the lemma at \(k=12\). It would give a 24-stage order-sixteen method, contrary to the [known real 25-stage floor](../erk16-arbitrary-ring-floor25/README.md). Therefore at most three live outside clocks are later than the earliest completed seed pair. With nine distinct individual outside clocks in this full-rank face, at least six precede that completion.

## 3. Reverse head chronology at every pair

Write \(\mathbf d^{(\ell)}\) for the restriction of the actual quadratic seed to its \(\ell\)-th physical pair, and \(y_\ell\) for its reflected clock. The row \(N\mathbf d^{(\ell)}\) is supported strictly before that pair's later site. In the actual span \(L_4=U+\mathbf h\mathbb R[Y]_{\le1}\), write its quotient coefficients as \(\alpha_\ell+\gamma_\ell Y\). The genuine \(N\mathbf d\in L_2\subset U\) gives \(\sum_\ell\gamma_\ell=0\); \(N(Y\mathbf d)\in L_3=U+\mathbb R\mathbf h\) gives \(\sum_\ell y_\ell\gamma_\ell=0\). The [paid quadratic entry theorem](../erk16-width25-eighth-nine-three-quadratic-labels-entry-dispatch/README.md#1-the-quadratic-seeds-second-clock-mark-supplies-a-genuine-new-direction) gives \(N(Y^2\mathbf d)\notin L_3\), so \(\sum_\ell y_\ell^2\gamma_\ell\ne0\). In particular every \(\gamma_\ell\) is nonzero: if one vanished then the first two equations would force the other two to vanish at their distinct clocks.

For any nonseed numerical clock with an actual later \(\mathbf h\)-site, the causal support of \(N\mathbf d^{(\ell)}\) forces the linear coefficient function \(\alpha_\ell+\gamma_\ell Y\) to vanish at that clock, since the \(U\)-part has no physical entries there. There can be at most one such later numerical clock. This statement uses actual nonzero \(\mathbf h\)-entries, not a sign assumption on numerical pools.

Nothing here excludes the chronologies that satisfy both restrictions.
