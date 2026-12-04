# Real DIRK14: no inverse retained affine root in the shared four-amplitude chart

**Theorem.** In the original real order-14 width-19 ordinary lower triangular \(M_6(2,2)\) chart with full \(E_{11}\), both numerical \(q,bw\) pools live, twelve actual heads, an escaping fourth, a unique proper formal mark \(a\) headed, and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes, the unique affine root of \(F+Gv=0\) cannot occur on an **inverse retained** physical carrier row. Equivalently the actual one-weighted-two-pure inverse retained split is impossible in this chart. The all-three-retained-weighted alternative, including a possible affine root at the eliminated pivot rather than retained, is not addressed. No unrestricted width-19 claim is made.

**Proof.** The [retained-root ordinal theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) is specifically about this retained-root split. It gives literal raw18 as the earlier inverse pivot (only that coordinate is compensated), literal raw19 retained, and the one weighted retained carrier's ordinal among distinct nonzero weighted inverse detections as \(2,3,4\), with actual physical raws \(16,15,14\) respectively. The three exact cases are:
* [Original retained raw16 exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw16-complete-exclusion/README.md).
* [Original retained raw15 exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-complete-exclusion/README.md).
* [Original retained raw14 exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw14-complete-exclusion/README.md).

Each excludes the actual ordinal under exactly this shared four-distinct-amplitude real chart, without an assumed later position, diagonal, tap, or nonzero carrier head ratio. Therefore no inverse retained affine root is possible. The classification at the removed pivot and the other pool/rank configurations remain separate.

## Replay

Both modes check all four pinned inputs and the literal ordinal ledger. This is a join of written exact proofs, not a native Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
