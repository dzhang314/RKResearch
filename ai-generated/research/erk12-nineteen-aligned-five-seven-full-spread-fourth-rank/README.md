# The entire aligned full-spread (5,7) ERK12 chart forces fourth adjoint rank three

**Theorem.** Suppose a real strictly explicit nineteen-stage tableau has ordinary order twelve and the true flags
\[
 \mathbf b^\top A=\mathbf b^\top(I-C),\qquad
 (f_5,f_6)=(5,7),\qquad F_6=F_5+CF_5 .
\]
Then
\[
                  (\dim L_2,\dim L_3,\dim L_4)=(1,2,3).
\]
In particular the entire rank-four alternative is excluded without presupposing a nonzero penultimate read, a fifth adjoint rank, either of the head lengths, weight signs, distinct abscissae or a fixed number of zero coefficients. Equivalently, if the same aligned \((5,7)\) data have fourth adjoint rank four, there must be an actual sixth-grade pure column outside \(F_5+CF_5\). This is a statement about original tableau flags, not an unrestricted stage lower bound.

## Why a two-index dispatch is exhaustive

Rooted grade is tree order minus one. Through grade six [ordinary anchored separation](../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps) gives \(\dim E_6=7+f_6=14\). True \(L_5\subseteq\operatorname{Ann}(E_6)\), so its dimension is at most five. Alignment gives \(L_1=0\); [strict backward growth at these paid grades](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md#upstream-equality-chart-and-payment) gives ranks at least \(1,2,3\) at grades 2,3,4. Consequently \(\dim L_4=3\) or \(4\). In the latter case \(\dim L_5=5\) automatically. The [original unprotected exit](../erk12-nineteen-aligned-five-seven-unprotected/README.md) then gives \((\mathbf b^\top A)_{18}\ne0\). Thus it suffices to join the *already protected* rank-four results; we have not assumed an extra outer case away.

Let \(U,K\) be the maximal clock-invariant subspaces of \(F_6,L_5\), respectively. The [original terminal/head ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four) puts \(2\le r=\dim(F_6/U)\le7\); its [reverse rank argument](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#2-actual-reverse-rank-consequences-at-grade-seven) gives \(1\le q=\dim(L_5/K)\le5\). In particular \(r=1\) is not an unexamined column, and noninvariance of \(L_5\) rules out \(q=0\).

| Actual primal length | All actual adjoint lengths \(1,2,3,4,5\) |
|---|---|
| \(r=2\) | [Complete two-head theorem](../erk12-nineteen-protected-two-head-complete/README.md). |
| \(r=3\) | [Complete three-head theorem](../erk12-nineteen-protected-three-head-complete/README.md). |
| \(r=4\) | [Single adjoint](../erk12-nineteen-single-adjoint-constant-tail/README.md); [neutral two](../erk12-nineteen-neutral-two-adjoint-affine-tail/README.md) and [nonneutral two](../erk12-nineteen-nonneutral-two-adjoint-cauchy-close/README.md); [neutral three](../erk12-nineteen-neutral-three-adjoint-comparison-complete/README.md) and [nonneutral four/three](../erk12-nineteen-nonneutral-four-three-complete/README.md); [neutral four/four](../erk12-nineteen-protected-four-four-neutral-complete/README.md) and [nonneutral four/four](../erk12-nineteen-protected-four-head-early-prefix-obstruction/README.md#application-the-entire-nonneutral-protected-fourfour-chart); [both four/five regimes](../erk12-nineteen-protected-four-five-complete/README.md). |
| \(r=5\) | [Complete five-head theorem](../erk12-nineteen-protected-five-head-complete/README.md). |
| \(r=6\) | [Complete six-head join](../erk12-nineteen-aligned-five-seven-six-head-solitary-first-five/README.md): original quadratic in or outside its core, and the independent \(q=5\) dispatch. |
| \(r=7\) | \(q=1,2\) by the same single/two-adjoint theorems above. At \(q=3\), [automatic neutrality for \(r\ge q+2\)](../erk12-nineteen-full-spread-neutral-head-census/README.md) supplies exactly the premise of the neutral-three theorem. At \(q=4,5\), the [maximal-primal many-head theorem](../erk12-nineteen-aligned-five-seven-maximal-primal-many-heads/README.md) explicitly excludes both values unconditionally in this protected chart. |

The table eliminates every pair, so fourth rank four is impossible. Fourth rank three and strict growth then force ranks \(1,2\) at grades 2,3. No part of the argument rules out fourth rank three itself, a genuine sixth-grade spill, nonalignment, or other forward ranks. In particular the unrestricted real ERK12 interval remains **19–20**.

This is an exact proof dependency join (with source hashes), not a fresh numerical parameter search or an end-to-end Lean certificate.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B check.py
