# Real DIRK14: complete exclusion of the retained raw14 proper carrier case

**Theorem.** There is no original real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14 with full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, an escaping fourth, a unique proper formal mark \(a\) headed, and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes and its unique weighted inverse retained carrier at physical raw14. There is no additional restriction on the fourth carrier's ratio, the subsequent chronology, or the diagonals and strict taps. This is not a width-19 exclusion outside the stated chart.

**Proof.** The [actual retained-root geometry](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) gives literal raw19 retained, only raw18 compensated, and the first four weighted nonzero distinct inverse clocks at physical raws \(17,16,15,14\). The last is the weighted carrier. On the next physical raw13:
* At \(\theta\) the raw must be pure: the only retained weighted occurrence is raw14 and the possible \(h\) singleton is raw2.
* Off \(\theta\), an oriented zero is an additional literal \(c_{13}=1\) unit. All such off-carrier raws here are weighted, since only raw2 and the weighted root itself may be ordinary-zero.
* An off-carrier repeat of a nonzero normalized clock can only be the true formal mark, by the original full traces. Original \(c=0\) cannot furnish a repeat in this prefix because it has at most one raw in addition to literal first raw1.
* Any remaining raw is a new nonzero exterior detection, hence the actual consecutive fifth.

The [pure/unit exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw14-pure-unit-raw13-exclusion/README.md) excludes the first two cases. The [proper/formal exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw14-proper-formal-raw13-exclusion/README.md) excludes the last two. None assumes a nonzero measured ratio on the weighted fourth carrier. Thus none of the physical cases can occur.

## Replay

Both modes check the three direct endpoint manifests and the exhaustive literal ledger. This is the written join of already independently replayable exact proofs, not a new Lean declaration.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
