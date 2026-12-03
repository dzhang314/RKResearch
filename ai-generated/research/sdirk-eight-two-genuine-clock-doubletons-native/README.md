# The exact depth-seven two-doubleton profile, in native Lean

For an ordinary order-eight, lower-triangular tableau of width at most ten
over any characteristic-zero field, with a common nonzero diagonal, one
of the following holds:

* An increasing path of eight nonzero strict coefficients ends at an
  individually nonzero original output weight.
* There are exactly ten physical stages, and **all ten** are ancestors
  of individually nonzero output weights. At their true forward
  dependency heights 0 through 7, exactly two **interior** heights
  each have two stages of **different numerical abscissae**. Every
  other height, including 0 and 7, has exactly one stage.

There are 15 choices of two interior heights; this theorem does not say
that any of them can occur. It does not impose inequalities on clocks in
different heights, or assert that each output weight is nonzero. The
endpoint, `RKResearch.Certified.Graded.IntegralWord.LocalRead.eight_or_two_distinct`,
is a formal step toward the depth-eight obstruction, not a new stage bound.

### From a genuine path to the exact row count

1. With no eight-edge path to an individually nonzero output, the earlier
   native tall-word result gives a seven-edge path. Its eight visited
   heights are all occupied. At width at most ten at least four interior
   height fibres must be singletons.
2. Mark those four singleton abscissae. If either remaining interior
   height were also monochromatic, it would supply a fifth mark, without
   having to supply a singleton cut. This contradicts the
   [native five-mark exclusion](../sdirk-eight-no-fifth-monochromatic-native/).
   Consequently each remaining interior height contains two physical
   stages with different abscissae. The argument uses existence of a
   common clock value at a fibre, not a prior count of clock values.
3. The eight occupied levels and the two required extra rows use all ten
   available rows. Summing the actual finite fibre cardinalities forces
   equality at every height, and excludes inactive rows. This part is
   available for **any** valid height cover, before specializing heights.
4. For the final physical statement construct the genuine forward height
   as the greatest length of an incoming walk. If its end can reach an
   individually nonzero output, adjoining the two walks bounds their total
   length by seven. Thus the truncated greatest incoming length is
   attained and equals the actual one; any strict incoming edge raises
   it. It is not necessary that the incoming and outgoing path lengths
   of every vertex add to seven.

### Replay

From the canonical packet directory, using the pinned Lean 4.36.0
Mathlib/package search path without project artifacts:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The separate standard-library arithmetic control enumerates all 45
eight-level occupancy vectors of total width at most ten and all 114
relevant choices of interior clock status. As a check on the two height
conventions, it independently enumerates all 31,744 strictly ordered
five-stage dependency graphs with a marked nonempty output support and
recovers longest paths by direct walk listing. In 12,038 examples at
least one active stage has noncomplementary incoming and outgoing
heights. Neither finite check replaces the general kernel proof.
