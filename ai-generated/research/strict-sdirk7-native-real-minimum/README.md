# Native real strict SDIRK order-seven minimum

This packet assembles, rather than changes, the mathematical nine-stage
minimum. It stays in the literal physical-width problem: A is lower
triangular, its diagonal entries are all the same nonzero real number,
and the order definition is the reviewed ordinary `HasOrder`. There
are no additional restrictions on abscissae, signed weights, or
canceled columns.

The [existing quadratic witness](../strict-sdirk7-quadratic/README.md)
replays all 85 rooted conditions through seven and rejects the eighth
bush. Its standard-axiom theorem `exists_exact_of_root` accepts a root of
rho² = 432969, unit stage/weight scales and a nonzero defect norm. The
adapter `exists_real_strict_sdirk9_order7_exact` takes the nonnegative
real square root; the two fixed positive integer scales are real units
and the fixed positive integer norm is nonzero. The literal diagonal
is 1/4, and the resulting method satisfies `HasOrder 7` and not
`HasOrder 8`. The Lean witness uses only the standard axioms, and
its underlying certificates use kernel reduction. There is no
numerical root isolation or reconstruction assumption.

The lower input is the [complete width-eight proof](../strict-sdirk7-native-rank60-cache/README.md)
and its [same-diagonal padding](../strict-sdirk7-native-common-diagonal-floor/README.md).
The padding genuinely keeps the same nonzero diagonal; both the
lower proof and upper witness use the identical reviewed order
normalization. In the reverse direction of the exact-width theorem,
the padding reflects as well as preserves order, so it cannot
turn the known eighth-order failure into order eight.

- `SDIRKSevenRealNineWitness`: actual real upper, exact order seven,
  no coefficient or arithmetic premises, only standard axioms.
- `SDIRKSevenRealMinimumReplay`: standard-only `IsLeast` theorem over
  the actual real `HasOrder 7` widths, with an explicit
  `WidthEightCompleteReplays` input. It imports the standalone
  structural dispatcher, not the convenience lower wrapper.
- `SDIRKSevenRealMinimum`: compiler-filled `IsLeast` and exact-width
  equivalence: an actual exact-order-seven real strict SDIRK tableau at
  width s exists **if and only if 9 ≤ s**. Both inherit the same 86
  named finite compiler decision leaves of the audited lower proof,
  plus the three standard axioms. No new compiler leaf, `sorryAx`,
  or unchecked arithmetic fact is introduced by the upper adapter or
  the joins.

This certificate proves no rational nine-stage upper bound, statement
over arbitrary rings, diagonal sign constraint on the lower bound, or
improvement of the published mathematical stage count.

## Rebuild and independent check

Use the exact project Lean 4.36.0 and Mathlib pin from the rank-60
packet. Build the public project modules in `project-prerequisites.txt`
if absent; in a partial Mathlib overlay the eight missing dependencies
encountered privately can be built in the order of
`partial-Mathlib-dependencies.txt`. With the two earlier research
packets available on the import path, compile the new local modules in
`order.txt` using one thread. The three new modules took about
19, 23 and 18 seconds in the isolated pinned build; the original
public kernel witness rebuilt in about 26 seconds. Each new source
prints its exact axiom dependencies.

The independent standard-library quadratic replay is:

```sh
(cd ../strict-sdirk7-quadratic && python3 -B check-quadratic.py)
sha256sum -c manifest.sha256
```

The checked OLean artifacts are not included.
