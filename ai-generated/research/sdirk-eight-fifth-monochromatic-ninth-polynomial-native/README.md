# A fifth monochromatic interior height forces the ninth-degree diagonal factor

For an original order-eight tableau of width at most ten over a characteristic-zero
field, write $N=A-gI$ and suppose that no eight-edge walk in $N$ ends at an
individually nonzero output. Assume $g\ne0$. In a seven-height-step active
profile, suppose that five of the six interior heights have just one clock value
per height, and at least four of these five heights are occupied by singleton
stages. Then the actual diagonal $g$ is a root of the explicit degree-nine
polynomial `d9`. The clocks at different heights need not differ. A lower
triangular tableau with common diagonal $g$ has precisely the original strict
dependencies as its $N$-edges. No assumption concerns the signs or full support
of its output weights.

This theorem is a reduction to a **specified polynomial**, not a proof of
emptiness. The full exclusion of the marked layouts has a [separate number-field
proof](../sdirk-eight-depth-seven-two-distinct-interior-doubletons/README.md).
It is not part of this native proof. In particular this packet does not change
the 11-stage real minimum.

## Distinct roles for marks and cuts

A rank-one contraction needs a true singleton, whereas inserting $C-xI$
only requires all active stages of its height to have the same clock $x$.
`five_rows_at_marked` draws the three original bilinear and two trilinear rows
with these hypotheses separated explicitly. For four marked heights
$a<b<c<d$, it suffices to have a true singleton $s$ with $a<s<c$, and
a true singleton $t$ with $b<t<d$. The rank cuts need not be either of the
middle marks. Repeated clocks at different heights cause no division or loss.

The [preceding native factorization](../sdirk-eight-ten-original-cut-factors-native/README.md)
writes every corresponding integral determinant as a nonzero integer times
$g^{36}(-L(g))^6$ and powers of the listed positive-degree factors. Nonzero
$g$ is an explicit premise and $L(g)\ne0$ follows from the paid order and
absence of the stated eight-edge walk. Apart from `d9`, the possible residual
products split into four groups:

* A: `d39 · d42`
* B: `d81`
* C: `d24 · d33`
* D: `d5 · d7 · d17 · d28`

For each of the six pairs of groups an exact original integer Bézout identity
proves that they cannot vanish together over *any* characteristic-zero field.
No irreducibility assumption, specialization, norm transfer or numerical
test supplies this step. For every ordered choice of the omitted mark and
the remaining marked height not promised singleton, two four-height quartets
have valid true cuts and different factor groups. The 30 finite assignments are
checked in the kernel. If `d9` did not vanish, both distinct groups would vanish
at the original $g$, contradicting their Bézout identity.

`RKResearch.Certified.Graded.IntegralWord.PackedCuts.marked_forces_ninth`
takes a physical clock function for the marked heights and the actual singleton
stage witnesses. If all five marked heights are singletons, any one may be
designated as the extra mark. The theorem does not require the sixth height to
carry different clocks.

## Reproduce

Run in the canonical proof-packet directory on pinned Lean 4.36.0. The replay
builds the complete 84-source project closure using only the specified Mathlib
search path and an empty build directory. No previous RK project objects are
used.

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The independent standard-library arithmetic control multiplies every ordinary
integer coefficient of the six Bézout identities and checks the actual stored
cut witnesses against all eligible quartets in each of the 30 placements.
The optional coefficient/dispatch generators use python-flint and write Lean
source files, so run them only in a scratch checkout.
