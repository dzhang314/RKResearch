# Width-twenty full-eleven M4-double: complete exclusion of zero reverse invariant core

**Theorem.** There is no real ordinary lower-triangular width-twenty order-fourteen Runge--Kutta tableau with
\[
               (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
whose maximal reverse clock-invariant core is zero. In particular any surviving tableau in this original rank tuple must have nonzero reverse invariant core. This is not a proof excluding every width-twenty tableau.

Here \(E_j\) is the actual span of rooted weight vectors of grade at most \(j\), \(e_j=\dim E_j\), grades are tree order minus one, \(F_j\) is the actual pure discrepancy space, and \(M_j=\operatorname{Ann} E_{13-j}\). These are the original physical tableau flags. The reverse core is the maximal clock-invariant part of \(M_6\); the forward core \(U_f\) is the maximal clock-invariant part of \(F_6\).

## Exact dispatch

The [common flag and low-product proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), §1, derives the literal terminal conditions and the true reverse single escaping vector \(q\ne0\) in the zero reverse-core case. In particular \(M_j=q\mathcal P_{j-2}(C)\) for \(4\le j\le6\), \(M_7^0=q\mathcal P_5(C)\), and \(q,Cq,C^2q\) annihilate \(E_9\). We distinguish zero numerical \(q\)-pools (the sums of its coordinates at every clock are zero) from live pools (at least one is nonzero). This split is exhaustive and does not conflate a pooled sum with physical coordinate support.

There are two cases according to whether the actual tableau satisfies \(C(2): A\mathbf c=\mathbf c^{\odot2}/2\).

If \(C(2)\) fails, the [complete non-\(C(2)\) zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md) and the [complete non-\(C(2)\) live theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-complete/README.md) exclude the zero- and live-pool cases respectively. Neither endpoint requires the original literal first row to be zero as an additional premise.

If \(C(2)\) holds and all numerical \(q\)-pools vanish, the [complete \(C(2)\) zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md) excludes the entire case, including all allowable physical multiplicities and forward ranks. It includes the prior nine-label exclusion.

It remains \(C(2)\) with live numerical \(q\)-pools. Let \(z=\dim U_f\). The common flag, §2, derives \(z\le4\) by the actual outgoing three-detector rank and its one-exit compression, and §5 gives \(F_3\subset K\subset U_f\), where \(K\) is the literal joint-zero coordinate space. Since \(C(2)\) gives \(f_3=1\) in this tuple, \(z\ge1\). Thus the only four possibilities are \(z=1,2,3,4\), all excluded by the corresponding exact original-tuple endpoints:
- [complete forward rank one](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-one-complete/README.md);
- [complete forward rank two](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-complete/README.md);
- [complete forward rank three](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-complete/README.md);
- [complete forward rank four](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-four-complete/README.md).

These apply to the full live/core-free original rank tuple, not merely regular singletons or distinct-clock numerical projections. In particular no further condition about visibility of the fourth, full refund of the fifth, local mask count, zero-base residuals, or actual clean-row count is added to their premises.

This exhausts the zero reverse-core cases of the stated rank tuple.

## Replay and exact scope

This final dispatch is a mathematical exhaustion of the stated rank and pooled cases. It adds no new arithmetic implementation: the pinned complete endpoint manifests provide the subcase proofs and their exact arithmetic. The shared verifier checks the direct endpoints' manifests and all entries; their individual proof computations and transitive dependencies can be replayed from the endpoint packets.

No native Lean certificate and no unrestricted stage lower bound are asserted here. Other original rank tuples and nonzero reverse cores remain separate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
