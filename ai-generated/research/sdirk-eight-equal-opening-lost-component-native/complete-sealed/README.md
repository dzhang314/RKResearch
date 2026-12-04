# The six exceptional diagonal factors of the equal-opening component

**Checked scope.** In any characteristic-zero field, the original uncancelled fourth-stage norm is nonzero if the primitive carrier `D(g,u)` vanishes, `u(u-1)(u-2)` is nonzero, and `g` is a root of one of

```
4g−1, 6g−1, 12g−1, 210g³−1, 8g²−8g+1, 24g²−12g+1.
```

The six diagonal factors retain their degrees and split into ten full sections modulo 337. At every section the saturated opening polynomial has its original opening degree, and the norm has an explicit inverse modulo it. The fixed-size resultant transfer preserves this exclusion in characteristic zero, even if the mathematical degree of the norm drops on a section. No characteristic-zero point is reduced modulo 337. No main proof divides by a fourth-clock leading coefficient, assumes a squarefree opening polynomial, or uses positivity.

**Original-tableau application.** In `SDIRK8Split337Original.lean`, for an original ten-stage strict SDIRK tableau, assume order at least eight, lower-triangularity, common nonzero diagonal, a nine-edge path of nonzero strict entries ending at a nonzero output weight, every ordinary quadratic stage defect nonzero, and that the second and ninth abscissae sum to one. If additionally a listed diagonal factor vanishes and the primitive carrier vanishes at the common normalized opening, then there is a contradiction. The statement proves the actual norm identity and three opening nonvanishings internally from the corresponding original-tableau theorems. A `Frame` already owns its nine-edge path, so the framed result does not require a separate copy. The chart input that one of the six factors vanishes remains explicit; the earlier written and exact covering argument has not been imported as a Lean theorem. This is not an unconditional stage lower bound.

The saturation identities and the initial degree-three residue computation are in the separately verified P34 core. The continuation checks the remaining nine residues, collects all ten sections and all six diagonal factors, and proves the original-tableau application. The optional direct homogeneous calculation in `records/homogeneous-exact.txt` independently reproduces all ten residues but is not needed by the Lean proof. Its arithmetic counts are not Lean timings.

## Independent fresh continuation replay

First independently rebuild the P34 core over the verified P31 dependencies. Then, with `$CORE_OVERLAY` the fresh object overlay resulting from that P34 core replay, run:

```sh
python3 -B replay.py --packet . --core-packet "$CORE_PACKET" \
  --ancestor "$CORE_OVERLAY" --lean "$LEAN" \
  --library-root "$PACKAGES" --output "$UNUSED_NEW_OVERLAY"
```

`$CORE_PACKET` is the exact core source packet in `CORE-MANIFEST-LOCK`; `$PACKAGES` holds the Mathlib dependencies’ `.lake/build/lib/lean` directories. The recorded checker used Lean 4.36.0, with all 35 sources checked serially. The independent replay validates every source pin and compares the 27-declaration audit byte for byte. Non-audit files must have empty diagnostics. The replay bounds each source at 30 seconds and 3 GiB and avoids editing the shared ancestor overlay. Independent whole-continuation validation is intentionally distinct from the worker's accepted sequential run.
