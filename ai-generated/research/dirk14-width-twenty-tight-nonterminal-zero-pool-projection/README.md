# The same short zero-pool projection applies to tight nonterminal DIRK14

**Scoped result.** A real ordinary lower triangular order-14 method of width 20 with \(b_s\ne0\) and actual \(e_6=14\) must have at least thirteen distinct abscissae with nonzero pooled original second reflected adjoint defect. This is a short alternative to the earlier tight nonterminal zero-pool exclusion; it uses the same causal projection as the separate marked terminal-one proof, then earns one extra ghost from the nonzero forward quadratic. It is not an existence or unrestricted width-20 exclusion.

By the [sharpened terminal cap](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank), \(c_s\ne1\). The true [tight nonterminal rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#4-what-survives-at-the-two-tight-reflected-edges) gives original \(D_1=0\), \(C(2)\) failing, \(d=D_2\ne0\), and actual \(M_j=\operatorname{Ann}E_{13-j}=d\mathcal P_{j-2}(1-c)\) for \(2\le j\le7\), with at least six numerical \(d\)-support labels. The order-14 grade is again one less than rooted-tree order. In this case these are the **full** \(M_j\), not terminal-zero slices.

## 1. Projection: the same inequality without a zero terminal row

If all \(d\)-pools are zero, use the [causal same-clock projection](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md#1-causal-projection-over-zero-pools-needs-three-independent-errors), taking \(W\) to be the span of the successive clock-local restrictions of \(d\). Its proof needs only \(N\) lower triangular in reverse chronology, all pools of the local vectors zero, scalar discrepancies through degree six in \(d\mathcal P_5\subset W\), and \(N(d\mathcal P_4)\subset d\mathcal P_5\). All four hold here by the original exact adjoint bands; the terminal endpoint condition used to pay them in the other rank tuple is not needed by the projection. In particular the identity for the projected errors is exactly \(-\pi N P(vf)\), with \(P,\pi,N'=\pi N E\) defined there. It gives at least three independent errors while \(\dim\pi NW\le n-5\) for \(n\) supporting labels. Hence \(n\ge8\).

## 2. The nonzero forward quadratic restores the missing physical slot

There are twenty physical rows, so \(n\le10\), and at least seven distinct ordinary \(b\)-live numerical labels by the positive scalar square test. For \(2\le k\le5\), the genuine products and order pairings are
\[
                  d f=dR_k(1-c),\qquad b f=dS_{k-2}(1-c)
                         \quad(f\in F_k),
\]
with degrees bounded by their subscripts and pointwise products. These follow respectively from \(d\) annihilating \(F_kE_{11-k}\) and from the order pairing with \(E_{13-k}\). The same pool argument as in the marked proof shows \(F_k\) is supported just on joint-zero axes if at least \(k+1\) contributing labels retain nonzero \(b\)-mass on dirty physical rows. But here \(f_2\ge1\) by the original \(C(2)\) failure, and \(f_3,f_4,f_5\) are at least \(2,3,4\) by strict growth.

If \(n=9\) or 10, at most two rows are not dirty, hence the \(k=4\) test forces at least three genuine joint-zero axes, impossible. If \(n=8\), at most four rows are not dirty and at least three contributing labels keep \(b\)-mass on dirty rows. The \(k=2\) test pays one literal joint-zero axis, hence at most three weighted clean rows. Now \(k=3\) pays two such axes, \(k=4\) pays three, and \(k=5\) pays four. Thus \(F_5\) is the literal four-axis coordinate space and \(f_4=3\). The [same physical two-debut argument](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md#2-the-actual-ghost-count-excludes-eight-and-nine-labels-without-c2) then gives rank two on \(F_5\) by the two degree-four primitive reads, while its true \(AF_4\subset F_5\) makes them vanish on a three-dimensional subspace. This is impossible.

So the numerical \(d\)-pools are not all zero. Since the original \(d\mathcal P_5\) annihilates scalar \(\mathcal P_6(c)\), \(d\) kills scalar degree through eleven. Vandermonde on numerical pools gives at least thirteen nonzero ones. This proves only the claimed restriction on the original tight \(e_6=14\) chart.

## Replay

Both modes check the physical slot and successive ghost-rank calculations. The reusable projection and two-debut rank proof are pinned mathematical inputs. No new native Lean certificate or general real stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
