# Origin guard for the five-label ERK16 fourth-mask argument

The following scope correction applies to the written width-25 [lower-middle census, §4](../erk16-width25-full-eighth-lower-middle-census/README.md#4-a-five-physical-contrast-exit-when-the-blind-carrier-has-rank-three), [repeated stops](../erk16-width25-fourth-mask-repeated-contrast-stops/README.md), and [repeated-five join](../erk16-width25-fourth-mask-repeated-five-complete/README.md). The original packets are preserved at their published hashes.

The argument placing the physical origin in the contrast does not follow from the relaxed middle rank conditions alone. If there is no contrast there, the factor (X) in the forward fit follows when the physical origin is a seed row or has (y_ob_o\ne0). A physical origin with (d_o=b_o=0) need not give that factor. The forward stopping argument must not drop the original origin coordinate without this guard.

For the affected exclusions, impose the guard that the physical origin is a seed or (y_ob_o\ne0), or prove it by exhausting all 25 disjoint physical roles (seed rows, nonorigin blind rows, contrast rows, and the terminal). In particular:

- With (|S|\ge8), the census has at least 15 seed rows. The six-physical-contrast case with blind rank three exhausts all 25 roles, so the repeated-five proof remains valid in that case. For exactly five physical contrasts, the same count works with 16 seed rows. Without such a count or another origin argument, the five-physical-contrast case is not concluded.
- Thus the blanket statement in §4 of the repeated-five join for (|S|\ge8) must be read with this guard: 15 seed rows and five physical contrasts leave a possible unused origin. In the exactly-seven-seed case, the repeated-stop proof is also conditional on the origin guard when the physical count is not saturated.
- The [separate tuple ((6,7,8,10)) exclusion](../erk16-width25-f5-six-first-mark-refund/README.md) explicitly exhausts the 25 roles as (15+4+5+1), and is unchanged.

This correction does not affect the unconditional 25-stage lower bound or the separate maximal-middle-rank exclusion.
