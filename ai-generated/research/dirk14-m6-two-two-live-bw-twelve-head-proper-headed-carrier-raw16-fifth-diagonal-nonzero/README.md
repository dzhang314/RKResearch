# Real DIRK14: the retained raw16 carrier forces a nonzero fifth diagonal

**Theorem.** Take an original real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14, with full \(E_{11}\), actual \(M_6(2,2)\), live numerical \(q,bw\) pools, twelve actual heads, an escaping fourth, and a unique proper formal headed mark \(a\). Suppose the proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) has four distinct amplitudes and its unique weighted retained inverse carrier is physical raw16. Then
\[
                              A_{13,13}\ne0.
\]
No assumption on \(A_{15,13}\), the sixth diagonal, or any other tap is imposed. Only the specified real width-19 branch is addressed.

**Proof.** By the [consecutive-fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md), keep literal raw19, compensate only raw18, and measure the first five distinct nonzero inverse weighted labels \(1,x,y,u,v\) at physical raws \(17,16,15,14,13\). Assume \(A_{13,13}=0\). To see why the exclusions below are exhaustive, consider the *next physical coordinate*, raw12.

* **At \(\theta\):** the sole weighted retained carrier is raw16, and the only possible \(h\) singleton is raw2. Any raw12 on \(\theta\) is therefore an actual pure carrier by the [retained-root tail](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md). The [two-row matching proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-zero-fifth-raw12-pure-exclusion/README.md) excludes it, for any \(A_{15,13}\).
* **Off \(\theta\), with normalized inverse clock zero:** the raw is an additional literal \(c_{12}=1\) row, not raw19. It is excluded by the [raw12 unit theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-zero-fifth-raw12-unit-exclusion/README.md).
* **Off \(\theta\), with a repeated nonzero normalized clock:** raw12 then has nonzero \(\beta=b\); only raw2 and potentially raw16 can be ordinary-zero in this part of the original array. An off-carrier unmarked proper clock has at most one live raw apart from the possible \(h\) singleton. Original clock zero already contains literal raw1 and has at most one other raw, so cannot contribute a repeat here. These are the literal trace bounds in the [retained-root tail](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md), also used in the [earlier next-row case split](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-consecutive-sixth-ingress/README.md#1-the-next-physical-raw-cannot-be-a-gap-in-this-two-zero-chart); they do not depend on a fifth tap. Only the formal clock \(a\) could repeat, at one of the normalized labels \(1,y,u,v\). All four are excluded by the [formal-repeat proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-raw12-formal-repeat-exclusion/README.md), which in fact needs no zero fifth diagonal.
* **Off \(\theta\), with a new nonzero normalized clock:** this is an actual weighted consecutive sixth exterior at raw12, not a later distinct detection with an interposed row. The [consecutive-sixth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md) excludes it whenever \(A_{13,13}=0\).

No placement remains. The zero-diagonal hypothesis is impossible, proving the claim. This does not exclude the retained raw16 branch with a nonzero fifth diagonal and does not raise the unrestricted real DIRK14 bound.

## Replay

The mathematics is the physical four-case partition and its four separately verified endpoints. The replay checks all entries of the seven pinned inputs and audits the ledger; it is not a new Lean declaration.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
