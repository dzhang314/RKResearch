# Four original undivided clean-opening incidence rows

Take an order-eight tableau over a characteristic-zero field, with
lower triangular A, common nonzero diagonal g, and the chronological
nine-edge frame of width ten. The main endpoint additionally assumes:

1. the forward normalized quadratic opening factor beta(u) is zero;
2. the original ordinary quadratic defect is zero away from the
   literal source stage;
3. the opposite opening factor beta(v) is nonzero.

The forward hop equations recover the source tap at the first three
nonsource sites after multiplication by epsilon. At the fourth
nonsource site they give the corresponding multiplied equation from
the actual fifth-stage coupling, not a ratio assumed nonzero. Both
these local formulae and the normalized fifth coupling are checked.
The opposite incidence formula then makes the first column of the
four physical rows a single linear combination of the other two.
Every three-by-three minor vanishes, even after arbitrary row scalings.

This proves the actual undivided minors, not yet their identification
with the archived homogeneous polynomials. No distinct clocks,
calibration rank, nonzero nodal product or nonzero fifth numerator are
needed. The source-only and opposite-beta premises are not earned
here; no chart exclusion or new stage lower bound is asserted.

## Replay

Lean 4.36.0. Reuse P31 cold and the independently rebuilt previous
clean-opening ancestor packages. Build the two new modules fresh and
match all three standard-only axiom lines.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-four
