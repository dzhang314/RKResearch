# Seventeen stages for explicit Runge–Kutta order eleven

This package checks two statements about ordinary explicit Runge–Kutta methods for first-order ODEs over the real numbers:

- `erk_order_eleven_lower`: Every explicit tableau satisfying the rooted-tree order conditions through eleven has at least seventeen stages.
- `erk_order_eleven_attained`: A strictly explicit seventeen-stage tableau satisfies the conditions through eleven and fails at least one condition of order twelve.

`Challenge.lean` gives the statements and the definitions needed to state them. `Solution.lean` supplies their proofs. The package contains the proof modules those proofs import. The [original proof index](https://github.com/dzhang314/RKResearch/tree/e01c37ab9d325d40dc39f12e70b7a9eabd234f7a/ai-generated/research/erk11-seventeen-native-audit-index) links to the separate lower and upper arguments.

## Reproduce the check

Run these commands in this directory with the toolchain pinned by `lean-toolchain`:

```sh
lake build +Challenge:olean +Solution:olean
lake comparator --config comparator.json
```

The second command requires Linux with Bubblewrap. Palomar configures its own Lean kernel and NanoDa checks; its submission configuration does not accept a user-supplied kernel command. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The certificate is covered by the repository's Apache-2.0 license.
