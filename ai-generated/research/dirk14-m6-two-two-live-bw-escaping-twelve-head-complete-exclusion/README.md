# Real DIRK14: the live twelve-head escaping-fourth chart is empty

**Theorem (scoped).** No original real ordinary lower triangular 19-stage Runge–Kutta tableau of order 14 has simultaneously full \(E_{11}\), actual \(M_6(2,2)\), both genuine numerical \(q,bw\) pools live, exactly twelve heads, and \(F_4\) escaping the actual forward core \(U_f\). This entails no exclusion of an invariant fourth, other head counts, different signed pool or gain cases, or the unrestricted real 19-stage problem.

**Proof.** The unique proper formal label \(a\) must be headed by the [unheaded formal exclusion](../dirk14-m6-two-two-live-bw-escaping-twelve-head-unheaded-formal-complete/README.md). Let \(\theta\) be the actual local clock of the other reverse axis \(e\) besides \(d\). If \(\theta\) is unheaded, the exact [nonzero](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-unheaded-nonzero-carrier-complete/README.md) and [origin](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-unheaded-origin-carrier/README.md) exclusions close its two placements. The remaining headed clocks are exhausted as follows.

| Actual headed \(\theta\) | Original proof of impossibility |
|:--|:--|
| \(\theta=a\) | The [genuine escaping-cube obstruction](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md) applies with its headed formal-root branch. The regular-origin premise holds since \(a\ne0\). |
| \(\theta=1\) | The [actual fifth-exterior cover](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-exclusion/README.md) excludes the inverse bank whose nonzero detections necessarily miss \(\theta\). |
| \(\theta=0\) | The [headed-origin transfer](../dirk14-m6-two-two-live-bw-twelve-head-headed-origin-complete-exclusion/README.md) includes the two true origin masks, both shared and isolated \(d\), and both allowed fifth grades. |
| \(\theta\ne0,1,a\) | The [complete shared proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-shared-paired-complete-exclusion/README.md) includes its earlier four-distinct branch and both paired cases. The [isolated \(d\) proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-isolated-d-complete-exclusion/README.md) handles every distinct \(d\)-clock placement. “Proper” means the exclusions of these named clocks, not an extra requirement that \(\theta\) lie in \([0,1]\). |

Each leaf uses the actual width-19 data in its stated scope. These are exhaustive alternatives for the two reverse axes in this live twelve-head chart, so the escaping fourth is impossible.

## Replay

Both stdlib modes verify the exact manifests of the branch endpoints and check the finite scope ledger. The constituent computational checks are independently replayable in their pinned packets. This is a join of written mathematical results, not a Lean-native theorem or a new overall interval bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
