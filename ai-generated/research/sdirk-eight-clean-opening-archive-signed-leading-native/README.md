# Signed archive word at its prescribed opposite-degree cap (native)

This is a Lean 4.36.0, commutative-ring identity for the actual signed
archive word evaluator. For any polynomial-marked word whose assigned
local caps are paid, the signed tail has total cap equal to the sum of
those caps plus three. Its coefficient at that cap is twice the
integral word flow with two terminal strict hops and every original mark
replaced by its pair of coefficients at its assigned cap. In particular,
the one-mark signed-tail term cannot contribute at that cap.

No actual balanced-cell, raw-cofactor, incidence, elimination endpoint,
valuation, or stage-exclusion statement is asserted. Both printed
declarations have precisely the standard axioms in AXIOMS.out.

The two fresh source files reuse the generic fixed-cap packet pinned at
b967afbe03df8030dc7b5e0ee951acd98f193fab. No ancestor sources are copied.
First independently verify that generic packet and the original
archive-head dependency closure with the recorded stock Lean/mathlib.
Replay takes a verified object overlay (or multiple --ancestor overlays
in priority order) containing the generic output and archive ancestors:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$ARCHIVE_OBJECTS" --ancestor "$GENERIC_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Use --verify-only instead of --output to check all source/lock and exact
ancestor-object pins without launching Lean. Builds are serial, limited
to 30 seconds / 3 GiB per module; diagnostic output is rejected except
for the exact pinned standard-axiom audit. Historical public parents,
object digests, and expected outputs are committed as compact locks.
