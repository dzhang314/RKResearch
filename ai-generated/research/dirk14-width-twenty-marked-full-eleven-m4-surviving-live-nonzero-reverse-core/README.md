# Width-twenty full-eleven M4-double: only a nonzero reverse core with live pools can survive

**Theorem.** Let a real ordinary lower-triangular width-twenty order-fourteen Runge--Kutta tableau have the original rank tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})
                                =(13,15,16,17,19,20).
\]
Then its maximal reverse clock-invariant core \(U_r\subset M_6=\operatorname{Ann}E_7\) has dimension one or two, and the genuine escaping reverse head \(q\) has at least one nonzero numerical-clock pool. Equivalently the zero reverse-core and all-zero numerical-pool allocations of this tuple are impossible. Neither of the remaining live-pool nonzero-core cases nor all possible width-twenty rank tuples are excluded by this dispatch.

Here grades are rooted-tree order minus one; \(E_j\) is the actual span of Butcher weight vectors through grade \(j\). All rank cases refer to the original physical tableau, not to a projected or compressed numerical array.

## Exact dispatch

The [complete zero reverse-core theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-complete/README.md) excludes \(\dim U_r=0\) for this precise original tuple, for both \(C(2)\) and non-\(C(2)\), including both zero- and live-pool cases.

The [nonzero reverse-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md) gives the actual dimension cap \(k=\dim U_r\le2\) in this tuple. For \(k=1,2\) it earns a genuine nonzero escaping head \(q\), which can be chosen orthogonal to the local invariant core, with
\[
                        M_6=U_r+q\mathcal P_{4-k}(C).
\]
We call its numerical pool at a clock \(\xi\) the sum of its actual physical coordinates at \(\xi\), not the number of its nonzero entries.

Assume every numerical \(q\)-pool is zero. If \(k=2\), the [complete two-core zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-zero-complete/README.md) excludes this entire case regardless of \(C(2)\) or lower forward pure ranks. If \(k=1\), there are two cases:
- \(C(2)\) fails: the [completed one-core non-\(C(2)\) zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-nonc2-zero-complete/README.md) excludes it.
- \(C(2)\) holds: the [completed one-core \(C(2)\) zero-pool cubic-bank theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-complete/README.md) excludes it. Its actual six-grid chronology and six-live moment proof do not assume full forward refund or any other fourth/fifth forward rank allocation.

These exhaust \(k=1,2\) and prove the numerical pools cannot all vanish. Thus only nonzero reverse core with live numerical pools can survive, as asserted.

## Replay and scope

This is a concise exhaustive rank/pool dispatch of the precise original tuple. The pinned endpoint packets contain all the mathematical causal, rank and exact arithmetic proofs; the shared verifier checks their direct manifest entries. No new arithmetic implementation is needed.

No unrestricted width-twenty exclusion or native Lean certificate is claimed here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
