# The prescribed prime place extends to the original clean-opening field

The finite section distinguishes the residue of the first opening,
not merely the characteristic 1031. For the actual injective map
from B = ℤ[√2] to the coefficient field, choose the valuation
subring above the kernel of B → ℤ/1031ℤ selected by √2 ↦ 558.
The generic proof `ValuationChosenResidue.exists_domination` works
for any injected coefficient ring and prescribed surjective
residue map to a field. It uses a valuation ring dominating the
image of the coefficient ring and the universal property of
its residue quotient. It does not require an algebraic ambient
field.

The actual theorem `actual_archive_oriented_place` uses exactly the
same original frame, order-eight, strictness, clean-source defect
and opposite-opening hypotheses as the physical eliminant packet.
The first opening is integral at this place and reduces to 559.
The coefficient-map reduction factors through the finite section
and the same nonzero eliminant annihilates the original diagonal.

It does **not** say that the diagonal, its inverse or the opposite
opening is integral. No valuation boundary, local exclusion,
primitive integer norm or new stage bound is asserted.

Use the two previous published packets at pinned revision
`527ec8df37f4a57c81ae1639cd395b4e195b653e`. The physical eliminant
replay's verified output provides the five proof objects and
ancestors. Additional verified overlays can be supplied in
priority order.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_PHYSICAL" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_PHYSICAL" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output "$FRESH"

Only the generic place theorem, its physical adapter and four-name
audit are rebuilt. Prior sources, object tables and audits are
not duplicated. Lean 4.36.0 uses default settings with 30 seconds
and 3 GiB per module.
