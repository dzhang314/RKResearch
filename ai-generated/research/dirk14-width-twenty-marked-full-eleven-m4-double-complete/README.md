# Width twenty, original rank tuple (13,15,16,17,19,20): complete exclusion

**Theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen whose original rooted-weight spans have grade ranks
\[
             (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20).
\]
Here grade is rooted order minus one, \(E_j\) is the span of the actual Butcher weight vectors of grade at most \(j\), and \(e_j=\dim E_j\). The diagonal of the lower triangular tableau is unrestricted, including zero.

This statement concerns the given original rank tuple, not only a projected numerical array or a particular stage-order, coefficient-sign, or abscissa pattern.

## Exhaustive reverse-core dispatch

The [actual nonzero-reverse-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md) derives the true reverse flag \(M_j=\operatorname{Ann}E_{13-j}\) and proves that the maximal \(C\)-invariant subspace \(U_r\subset M_6\), where \(C=\operatorname{diag}(\mathbf c)\) is the original clock, has dimension \(k\le2\). For \(k=1,2\) it also derives the actual single escaping head \(q\).

* \(k=0\) is impossible by the [complete zero reverse-core theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-complete/README.md). This includes both \(C(2)\) and failure of \(C(2)\), both numerical-pool cases, and all forward invariant ranks.
* \(k=2\) is impossible by the [complete two reverse-core theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-complete/README.md), which uses the genuine sixth-row scalar and marked obstruction independently of numerical-pool status, stage order, or forward rank.

It remains \(k=1\). For each numerical clock \(x\) define \(Q_x=\sum_{i:\,c_i=x}q_i\). There are exactly two possibilities: every numerical pool is zero, or at least one is nonzero. This split addresses sums on the physical fibres, not individual entries of \(q\).

If all \(Q_x=0\), distinguish whether the actual stage-order relation \(C(2)\), namely \(A\mathbf c=\mathbf c^{\odot2}/2\), holds. The [complete one-core zero-pool C(2) theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-complete/README.md) excludes the first case, and the [complete one-core zero-pool non-C(2) theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-nonc2-zero-complete/README.md) excludes the second. Neither requires an additional assumed forward-core containment or physical multiplicity pattern.

If a numerical \(Q_x\ne0\), the [complete one-core live-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-complete/README.md) excludes every stage-order and forward-invariant-rank case. Its proof covers the ordinary-head coupling zero and nonzero, both positions of the actual reflected cubic, and the anchored and nonanchored moving fourths.

These cases exhaust \(k=0,1,2\), proving the theorem.

## Replay and scope

The direct manifest pins are the exactly scoped endpoint proofs. All their arithmetic validations are available through the dependency graph, with no new arithmetic search here. This is an exact mathematical exclusion, not an independent whole-tableau Lean formalization of the theorem. To raise the unrestricted real order-fourteen DIRK lower bound from twenty to twenty-one requires an exhaustive dispatch of every other possible original twenty-stage rank tuple as well; this theorem alone does not assert that increase.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
