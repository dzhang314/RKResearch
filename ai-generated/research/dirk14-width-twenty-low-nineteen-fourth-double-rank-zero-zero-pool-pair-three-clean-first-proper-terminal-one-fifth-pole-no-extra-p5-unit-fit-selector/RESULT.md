# The guarded fifth terminal-one pole is impossible

The exact replay closed the unit-fit case. The two independent padded
Sylvester determinant constructions gave the same degree-16 polynomial.
In characteristic five the monic determinant is
`u^8 (u-3)^3 (u-4)^5`. All its roots violate already proved guards.
There is no retained modulus, so the third polynomial and the
componentwise Euclidean fallback were not needed.

Together with the pinned explicitness and nonunit-fit arguments, this
excludes the fifth proper retained debut with no extra origin in the exact
real DIRK14 chart stated in the README. It is not an unrestricted
20-stage exclusion and does not exclude the sixth debut. This was an
exact arithmetic replay, not a Lean proof.

Replay once from the repository root and compare stdout to the receipt:

```sh
set -eu
packet=ai-generated/research/dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-terminal-one-fifth-pole-no-extra-p5-unit-fit-selector
out=$(mktemp)
bash "$packet/replay.sh" "$(pwd -P)" > "$out"
cmp "$packet/receipt.jsonl" "$out"
```
