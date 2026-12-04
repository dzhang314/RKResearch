# Real DIRK14: complete exclusion of the retained raw16 proper carrier case

**Theorem.** There is no original real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14 in the following chart: full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, an escaping fourth, a unique proper formal mark \(a\) headed, and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes and its unique weighted inverse retained carrier at physical raw16. No additional fifth-diagonal, fifth-tap, or raw12 hypotheses remain in this chart. This does not exclude other original carrier positions, other rank/pool cases, or unrestricted width 19.

**Proof.** Keep literal raw19, compensate only the earlier original pivot18, and use the [actual consecutive-fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md). The first distinct nonzero weighted inverse clocks occur precisely at raws \(17,16,15,14,13\), with their actual normalized labels \(1,x,y,u,v\). The [zero-fifth dispatcher](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-diagonal-nonzero/README.md) already forces \(A_{13,13}\ne0\), without either strict tap assumption. Consider the **next physical inverse row**, raw12, not an artificially chosen next weighted detection.

* **Same carrier \(\theta\):** raw16 was the only retained weighted occurrence, and the optional \(h\) singleton is raw2. By the [retained-root geometry](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md), raw12 would be pure. Its [actual two-row golden transfer](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-pure-unit-exclusion/README.md) excludes it with this nonzero diagonal.
* **Off the carrier, normalized inverse clock zero:** this is an additional literal \(c_{12}=1\), not physical raw19. The [literal unit transfer](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-pure-unit-exclusion/README.md) excludes it.
* **Off the carrier, a repeated nonzero normalized clock:** the original full traces in the retained-root theorem allow no prior repeat there other than the true formal mark. The optional \(h\) singleton does not occur here, and if the original clock is zero, literal first raw1 already occupies one of its two possible positions. Thus any such repeat would be of \(1,y,u,v\) at the formal mark. The [explicit actual formal-repeat exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-raw12-formal-repeat-exclusion/README.md) applies for every fifth diagonal and tap.
* **Off the carrier, a distinct nonzero normalized clock:** the only additional original ordinary-zero sites could be raw2 and raw16. Thus raw12 would be the actual consecutive new weighted exterior sixth, contradicted by the [nonzero-fifth direct exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-direct-exclusion/README.md).

Every possible actual raw12 is excluded. This proves the stated retained-raw16 chart impossible. The target real interval remains unchanged.

## Replay

Both modes check the manifests of all six inputs and the actual four-case join. Each arithmetic theorem is separately replayable. This is a written finite join of earlier exact proofs, not a native Lean declaration.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
