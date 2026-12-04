# Real DIRK14: complete exclusion of the retained raw15 proper carrier case

**Theorem.** There is no original real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14 in the following chart: full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, an escaping fourth, a unique proper formal mark \(a\) headed, and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes and its unique weighted inverse retained carrier at physical raw15. No further fourth/fifth chronology, diagonal, tap, or nonzero third head-ratio assumption remains. Other retained-root positions and unrestricted width 19 are separate.

**Proof.** With raw19 retained and only raw18 compensated, the [original physical cut](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-raw14-interposition/README.md) forces actual raw14 to be either a pure occurrence of \(\theta\) or an additional literal unit \(c_{14}=1\). Its proof also excludes every possible raw13 when raw14 is a new proper fourth. These two remaining alternatives both fail:

* The [actual pure exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-raw14-pure-exclusion/README.md) uses the two true equal-clock carrier rows to fix the quadratic multiplier and force a nonzero residual at any distinct fourth. It needs no hypotheses on later physical rows or diagonal/tap values.
* The [actual literal-unit exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-raw14-unit-exclusion/README.md) pays the true fourth/fifth zero diagonals with the unit trace and excludes every marked/unmarked continuation using an exact integral lift. It covers all actual histories of the later fifth.

This exhausts the physical retained-root ordinal-three case. It does not exclude the still distinct actual weighted root at raw14. The unrestricted real interval does not change.

## Replay

Both modes verify all entries of the three pinned endpoint manifests and audit the two-case ledger. This is a written join of the exact proofs, not a new Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
