# The finite diagonal spectrum of an original one-sided vertical 9-edge chain

Let a lower-triangular tableau of at most ten stages have common diagonal `g ≠ 0` and satisfy the original order-eight equations, over any characteristic-zero field. Suppose there is a path of nine nonzero strict coefficients ending at an individually nonzero output weight. Its two chronological initial shifts are `t` (ordinary end) and `u` (signed end). The following necessary conditions follow in **one Lean theorem from precisely these tableau hypotheses**:

* If either initial shift is `g`, the diagonal is a root of the archived degree-96 polynomial, and the opposite shift divided by `g` is a common zero of its three sextics.
* If either initial shift is `2g`, the corresponding conclusions use the archived degree-84 polynomial and its three sextics.

No condition is stated when neither shift is special. The theorem does not assert existence at any polynomial root. It does not exclude all singly vertical tableaux, all nine-edge tableaux, or all ten-stage methods.

## The transfer

The input is the [original-tableau fourth-clock elimination](../sdirk-eight-nine-chain-one-sided-clock-eliminants-native/README.md), together with the independent native exclusion of two vertical ends. The latter and the nonzero original shifts ensure that the normalized opposite shift `v` is not 0, 1, or 2.

The two ends of the original tableau produce three two-by-two matrices: the strict step, the pairing without an insertion, and the pairing with the actual central clock. In the signed orientation replacing the central clock by its complement subtracts the original clock matrix from the pairing without an insertion. Simultaneously conjugating by the two parity signs leaves the determinant and its polarizations unchanged. These statements are proved on the original matrices; a time-reversed tableau is never assumed.

All 48 literal matrix entries (two phases, both orientations, three matrices, four cells) are calculated directly from the native order-condition word model. The ratio and fourth clock remain variables, and the common factor 40320 clears the integer factorial denominators. The phase tables are shared between the two orientations only after separate proofs of every entry on the signed and ordinary sides.

For each of the three gate pairs let Δ be the endpoint cross product at fourth marks zero and one. If the original eliminants vanish, so does Δ. In phase `x=1,2`, each of the six archived sextics `H` are recovered by exact bivariate identities
```
64 Δ = k[x] g^(20+2x) v^3 (v-1)^2 (v-2) H(g,v),
k[1]=688128, k[2]=462422016.
```
The independent generic grid checker derives a degree bound from an expression; a proved integer polynomial packing equality at each integer second coordinate establishes the identity universally. None of the arithmetic checks uses an unchecked native decision or a finite sample in the target field. The [scalar projection theorem](../sdirk-eight-single-vertical-scalar-diagonal-complete/README.md) now applies to the actual ratio and yields the diagonal equation.

The [whole-fibre arithmetic](../scalar-fibre-complete-reduction/README.md) finds obstructions at every candidate. This packet natively identifies the actual diagonal and all three sextics; reconstruction of the unique ratio/clocks and all 21 modular units in one Lean theorem from the original tableau is separate work.

## Reproduction

In a complete checkout, from this directory:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B generation.py | diff -u generation-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The generator and exact word crosswalk use only the Python standard library. The plan pins 1,595 project sources, including the consumer. All 41 new modules, including that consumer, were compiled incrementally with Lean 4.36.0 and matching Mathlib against the checked dependency build. The consumer prints 13 declarations, with only `propext`, `Classical.choice`, and `Quot.sound`. The cold replay command above checks the full closure from source and prints the consumer transcript; an independent cold rebuild is separate from the recorded incremental check. No compatibility claim for an untested installation is implied.
