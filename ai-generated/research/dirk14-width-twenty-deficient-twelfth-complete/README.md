# Every real order-fourteen twenty-stage DIRK candidate has full \(E_{12}\)

**Theorem.** Let \((A,b)\) be an original real ordinary lower triangular Runge–Kutta tableau with twenty stages satisfying the order-fourteen rooted-tree conditions. Let \(E_j\) be its genuine numerical stage space through grade \(j\), with grade equal to rooted order minus one. Then
\[
                            E_{12}=\mathbb R^{20}.
\]
In particular its **original** first reflected defect \(D_1=A^{\mathsf T}b-(I-C)b\) vanishes, without a normalization or terminal-clock premise. This excludes the whole deficient \(E_{12}\) envelope only; the full-\(E_{12}\) windows and the unrestricted real stage interval \(20\) to \(21\) remain separate.

## Exact original rank census

If \(E_{12}\) were deficient, the [deficient rank theorem](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md) forces original \(C(2)\) and \((e_6,e_7,e_{12})=(12,14,19)\). The four strict true gains from grade seven to eleven give \(e_{11}\ge18\). As \(E_{11}\subset E_{12}\), there are exactly two choices:

* \(e_{11}=18\). This is the [complete deficient nonplateau exclusion](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md), with precisely \((e_6,e_7,e_{11},e_{12})=(12,14,18,19)\).
* \(e_{11}=19\). Then \(E_{11}=E_{12}\) by inclusion and equality of ranks. The [deficient plateau rank theorem](../dirk14-width-twenty-deficient-twelfth-plateau/README.md) shows there is exactly one double increase, at \(7\to8\), \(8\to9\) or \(9\to10\); it separately rules out \(10\to11\).

Thus the only plateau choices are the three rows below, each of which has a complete original-tableau exclusion.

| Double step | \((e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})\) | Exact endpoint |
| --- | --- | --- |
| \(7\to8\) | \((12,14,16,17,18,19,19)\) | [Deficient \(M_6\) complete](../dirk14-width-twenty-deficient-twelfth-plateau-m6-complete/README.md) |
| \(8\to9\) | \((12,14,15,17,18,19,19)\) | [Deficient \(M_5\) complete](../dirk14-width-twenty-deficient-twelfth-plateau-m5-complete/README.md) |
| \(9\to10\) | \((12,14,15,16,18,19,19)\) | [Deficient \(M_4\) complete](../dirk14-width-twenty-deficient-twelfth-plateau-m4-complete/README.md) |

This is a disjoint join of all deficient possibilities. None of the endpoint proofs is used to establish the rank census. For the original unmodified tableau, the order-fourteen scalar adjoint identity is \(D_1\in\operatorname{Ann}E_{12}\): pair with any actual grade-twelve stage vector and its grade-thirteen unary extension. Full \(E_{12}\) now gives \(D_1=0\).

## Replay

The two modes verify all six direct mathematical source manifests and independently enumerate exactly the nonplateau and three plateau ranks. This is an exact written dependency join, without a new Lean-native certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
