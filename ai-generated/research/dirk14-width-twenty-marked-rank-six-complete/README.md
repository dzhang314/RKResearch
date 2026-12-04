# The real width-20 DIRK14 marked rank-six flag is impossible

**Scoped theorem.** No real ordinary lower triangular 20-stage order-14 Runge–Kutta tableau satisfies
\[
              b_s\ne0,\qquad c_s=1,\qquad
              e_6=13,\qquad e_7=15,\qquad e_{11}=19 .
\]
Here \(e_j\) is the dimension of the genuine scalar-and-rooted stage space of grade \(j\), with grade equal to rooted-tree order minus one. Arbitrary signed weights and zero diagonal entries are allowed. The theorem excludes this entire original rank tuple, not width twenty in general; the unrestricted real stage interval remains 20–21.

## Original data and exhaustive branches

Take a nonzero generator \(q\) of the one-dimensional actual \(\operatorname{Ann}E_{11}\). A nonterminal physical row is weighted clean if \(b_i\ne0,\ q_i=0\), dirty if \(q_i\ne0\), and otherwise a literal joint-zero mask. Numerical pools sum \(q_i\) at each actual equal clock. The [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull) leaves the original abscissae, weights and all rooted stage data through grade twelve unchanged, as well as the original order. It therefore preserves the ranks, actual \(q\)-pools, physical clean status, chronological order and clock repetitions used below. It does not require an extra original diagonal hypothesis.

The following branches exhaust that original data:
\[
\begin{array}{l|l}
 \text{branch}&\text{exclusion}\\\hline
 \text{All numerical }q\text{ pools zero}&\text{causal zero-pool projection}\\
 \text{Live numerical pools, }C(2)\text{ fails}&\text{non-}C(2)\text{ marked exclusion}\\
 C(2)\text{ and at least two nonterminal weighted cleans}&\text{two-clean dispatcher}\\
 C(2)\text{ and one proper weighted clean}&\text{proper-clean dispatcher}\\
 C(2)\text{ and one weighted clean at zero}&\text{affine-}D\text{ sixth stop}\\
 C(2)\text{ and no weighted clean, dirty zero repeats}&\text{affine-}D\text{ sixth stop}\\
 C(2)\text{ and no weighted clean, dirty zero does not repeat}&\text{quadratic sixth stop}.
\end{array}
\]

* The [zero-pool projection](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md) excludes the first case irrespective of \(C(2)\) and the grade-seven allocation. Every remaining candidate satisfies \(C(2)\) by the [non-\(C(2)\) exclusion](../dirk14-width-twenty-marked-live-nonc2-complete/README.md).
* The [two-clean dispatcher](../dirk14-width-twenty-marked-two-clean-complete/README.md) allows at most one nonterminal weighted clean. The [proper-clean dispatcher](../dirk14-width-twenty-marked-proper-clean-complete/README.md) then excludes a nonzero clock for that row, including the repeated dirty case.
* Any nonterminal weighted clean at zero would have to be the literal first row. Indeed, the [actual clean cardinal](../dirk14-width-twenty-marked-live-q-label-cap/README.md#2-with-c2-fixed-proper-clean-pairs-and-the-same-terminal-guard) is a degree-six scalar polynomial \(H_i\) with \(H_i(c_i)=1\). For a clean row other than the literal first origin, its decomposition in \(E_6+\mathbb R\mathbf e_s\) has scalar part \(H_i\), and evaluation at the first origin gives \(H_i(0)=0\): all true \(F_6\) and the terminal axis vanish there. Hence a clean with \(c_i=0\) elsewhere is impossible. This pays the literal origin premise and does not assume numerical origins unique.
* The [affine-\(D\) sixth stop](../dirk14-width-twenty-marked-c2-affine-D-sixth-direct-exclusion/README.md) excludes the sole literal clean origin, and separately no-clean with repeated dirty zero. The [quadratic sixth stop](../dirk14-width-twenty-marked-c2-quadratic-sixth-direct-exclusion/README.md) excludes no-clean with no repeated dirty zero, including any proper repeats.

Thus all physical cases are excluded for the stated tuple; other ordinary rank flags remain open.

## Replay

Replay checks every invoked input manifest and independently enumerates the finite branch ledger. It does not relabel the conditioned endpoint theorems as unrestricted ones, claim native Lean verification, or rerun every nested arithmetic certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
