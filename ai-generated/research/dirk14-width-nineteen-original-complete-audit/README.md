# Original real ordinary DIRK14 width 19: complete mathematical dispatcher

**Statement checked by this dispatcher.** No real ordinary lower triangular Runge–Kutta tableau with 19 physical stages satisfies the order conditions through order 14. All coefficients are real. The diagonal may be arbitrary, including zero, and the individual weights may be negative or zero. No stage ordering by numerical clock, nonzero weights, repeated-clock restriction, stage-order premise or fixed terminal condition is imposed. This is a written mathematical join of exact parent proofs, not a Lean-native theorem. See the [dependency audit](DEPENDENCY-AUDIT.md) for the independent coverage and provenance checks.

## 1. Begin with any original real lower triangular tableau

Let \((A,\mathbf b)\) be the original real 19-row tableau and \(\mathbf c=A\mathbf1\). The only accuracy premise is the rooted-tree order conditions through order 14 at this tableau. Throughout a grade is tree size minus one; \(F_j\) and \(E_j\) are the actual pure and total grade-\(j\) spaces, and \(e_j=\dim E_j\). None of the following rank tests folds physical rows, identifies repeated clocks, or changes the order premise.

1. **Stage-order split.** If \(A\mathbf c-\mathbf c^{\odot2}/2\ne0\), use the [original non-\(C(2)\) exclusion](../dirk14-width-nineteen-nonc2-fifth-head-closure/README.md). Its scope is every real ordinary lower triangular order-14 width-19 tableau with this nonzero original defect; it accounts for its own full and non-full cases. Thus any remaining original tableau satisfies \(C(2)\).
2. **Full-rank split.** If \(e_{11}<19\), use the [actual non-full exclusion](../dirk14-width-nineteen-nonfull-closure/README.md). It starts without a terminal condition, sign condition, common diagonal or distinct clocks, and applies in particular after the original \(C(2)\) step. Since \(E_{11}\subseteq\mathbb R^{19}\), all remaining tableaux have \(E_{11}=\mathbb R^{19}\).
3. **Pay the marks and ranks at that same original tableau.** The [original rank ingress](../dirk14-width-nineteen-original-rank-ingress/README.md) uses the independent 19-stage floor to rule out trailing zero weight by literal trimming and pays strict ordinary growth. The [marked full-\(E_{11}\) result](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md) and [four-gain ingress](../dirk14-width-nineteen-full-eleven-dispatch/README.md#1-origin-and-terminal-marks-and-all-exact-integer-possibilities) give the literal original first row zero, \(b_s\ne0\), \(c_s=1,\ A\mathbf e_s=0,\ \mathbf e_s\in E_7\), true original adjoint \(D_1=D_2=0\), \(f_3=1,f_6=5,f_7=6,e_6=12,e_7=14\). Here the bold terminal coordinate \(\mathbf e_s\) is not a dimension. In particular the first and last diagonal entries are in fact zero on the remaining charts, rather than assumed nonzero. Every intermediate diagonal is the actual original one. The marked ingress, not an order-preserving change to a different marked method, is what licenses the subsequent chart arguments.

There are four positive increments from \(e_7=14\) to \(e_{11}=19\), hence exactly one of them is two and the other three are one. These are all the possible rank tuples:

| Actual double gain | Original \( (e_7,e_8,e_9,e_{10},e_{11})\) | Canonical original-tableau exit |
| :-- | :-- | :-- |
| \(M_3\), \(E_{10}\to E_{11}\) | \((14,15,16,17,19)\) | [Original M3 affine/core closure](../dirk14-m3-affine-cubic-closure/README.md) rules out the *whole* tuple, not only the core-free case. |
| \(M_4\), \(E_9\to E_{10}\) | \((14,15,16,18,19)\) | [Original M4 gain closure](../dirk14-m4-original-gain-complete/README.md), with no extra terminal or \(C(2)\) hypothesis. |
| \(M_5\), \(E_8\to E_9\) | \((14,15,17,18,19)\) | [Original M5 gain closure](../dirk14-m5-original-gain-complete/README.md), including all original core ranks and the corrected restored branch. This is the complete gain result, not the old snapshot ledger. |
| \(M_6\), \(E_7\to E_8\) | \((14,16,17,18,19)\) | The complete disjoint partition in §2. |

The bounds \(e_6=12,\ e_7=14\) and the strict gains used in this combinatorial split follow on the full branch; the argument did not assert them for the already dismissed non-full tableau.

## 2. Actual \(M_6\) partition: core ranks, signed pools, and head count

Fix the last rank tuple. In the actual spaces defined by the [original full-\(E_{11}\) dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md#2-the-shared-actual-strips-not-just-rank-counts), let \(U_f\) be the largest \(C\)-invariant subspace of \(F_6\), and \(U_r\) the largest inverse-clock-invariant subspace of \(M_6=\operatorname{Ann}E_7\). Put \(z=\dim U_f,\ k=\dim U_r\). These are not counts of distinct clocks or of individually nonzero weights. The [true M6 ingress/exits](../dirk14-m6-original-low-core-exits/README.md) give \(0\le k\le3,\ 0\le z\le2\) and exclude all \(k=3\) and all \(z=0\). Their actual \(C(2)\), endpoint and original rank premises are exactly those already paid above.

Let \(q\) be the actual reverse head in that ingress, rather than an arbitrary substitute folded covector. If every numerical pool of \(q\) is zero, the [original signed zero-pool join](../dirk14-m6-original-zero-numerical-pools-complete/README.md) excludes the case for the entire same \(M_6\) input. A pool is the signed sum of raw entries at one numerical clock; it is not the number of nonzero weights. Thus some numerical \(q\) pool is nonzero. The remaining original \((k,z)\) values are exactly the six in \(\{0,1,2\}\times\{1,2\}\).

| Actual \((k,z)\) | Exact original-tableau exit |
| :-- | :-- |
| \((0,1)\) | [Zero reverse, one forward original closure](../dirk14-m6-original-zero-reverse-one-forward-complete/README.md). |
| \((0,2)\) | [Zero reverse, two forward original closure](../dirk14-m6-original-zero-reverse-two-forward-complete/README.md). |
| \((1,1)\) | [One-one original closure](../dirk14-m6-original-one-one-complete/README.md), with both local/nonlocal and both numerical pool alternatives under these actual ranks. |
| \((1,2)\) | [Complete original one-two closure](../dirk14-m6-one-two-original-complete/README.md), neither a locality restriction nor a particular \(f_5\) assumption. |
| \((2,1)\) | [Complete original two-reverse/one-forward closure](../dirk14-m6-original-two-reverse-one-forward-complete/README.md), with no extra head-pool assumption. |
| \((2,2)\) | Split on the literal ordinary \(bw\) pools as below. |

Only \((2,2)\) remains here. If all numerical pools of the literal pointwise \(bw\) vanish, apply the [original zero-\(bw\) theorem](../dirk14-m6-two-two-original-zero-bw-complete/README.md) at the already paid nonzero numerical \(q\). Its scope includes saturated and unsaturated fourth/fifth geometries and both distinct and shared real reverse clocks. Otherwise both required numerical head pools are genuinely live. The [actual real signed Gram census](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md) now gives exactly 11, 12 or 13 head labels for these same original spaces. It is not a distinct-clock assumption on the raw stages. The three exact exits at precisely these inputs are:

| Number of true head labels | Original live-\((2,2)\) closing theorem |
| :-- | :-- |
| 11 | [Complete live eleven-head join](../dirk14-m6-two-two-live-bw-eleven-head-complete/README.md). |
| 12 | [Complete live twelve-head join](../dirk14-m6-two-two-live-bw-twelve-head-complete/README.md). |
| 13 | [Complete live thirteen-head join](../dirk14-m6-two-two-live-bw-thirteen-head-complete/README.md). |

Each protects the original signed pools and genuine chronology and requires no further forward fourth type or fifth rank. The finite prime reductions inside some leaves apply only to algebraic normalized parameters after their actual characteristic-zero equations and full leading-unit checks; there is no valuation premise on the original real tableau. In particular the final dispatcher places no restriction on signed weights, arbitrary zero diagonal entries, or numerical clock multiplicity or order. This exhausts \(M_6\), hence every original 19-row possibility.

## 3. Separate lower-width argument

Given any fewer than 19 real ordinary stages satisfying order through fourteen, pad to 19 with zero extra ordinary weights and a zero additional diagonal block, keeping the original \(A\) as the leading principal block and both cross blocks zero. This is a real lower triangular tableau. The first \(s\) coordinates of every Butcher weight vector agree with those of the original tableau, by recursion on rooted trees, and the additional weights are zero. Thus every elementary weight, hence every order condition, is unchanged. The width-19 contradiction rules out the padded tableau as well. Independently, the existing [paid DIRK14 order-fourteen result](../lower-bounds/paid-beta/DIRK-PAID-ORDER-FOURTEEN.md) already excludes widths below 19 under the relevant original hypotheses; it is also the floor used before any original terminal-weight deduction in §1. This argument says nothing about existence at width 20.

## Replay

Both modes check the canonical direct parent manifests, two paid lower-bound/ingress source hashes and the finite original-to-leaf case ledger by separate enumerations of the four integer gains and the \((k,z)\)/pool/head splits. The exact endpoint proofs remain the mathematical dependencies, rather than this finite ledger being a proof of their contents. The replay checks the dispatch; it does not independently prove the mathematical inputs.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
