# The original diagonal is a root of the clean-opening eliminant

Retain an original characteristic-zero field frame with order 8,
a lower-triangular tableau, nonzero common diagonal, first opening
with β(U)=0, no second-order defect away from the source node,
and β(V)≠0 at the opposite opening.

The original ingress earns the ratio guard and the two scalar
zeros. Evaluating the symbolic polynomial in the opposite opening
and diagonal gives those same zeros: evaluating the division-free
cofactor quotient commutes with the coefficient map. Thus the
same padded resultant from the preceding packet vanishes.
The first opening chooses the embedding √2 ↦ U−1. It is injective
because 2 is not an integer square (checked modulo 4).
Consequently the original diagonal is a root of the fixed
nonzero polynomial after applying this embedding.

The final theorem is `actual_archive_nonzero_eliminant_root`.
It retains every original chart assumption listed above. No
integer norm, valuation condition or unrestricted stage bound is
part of this packet.

Use the published eliminant packet at the pinned revision
`c2a5f0964ac2edf8bf4dc490c426ab3525e73a80`. The preceding replay's
verified output supplies its four proof objects and ancestors
(or use multiple `--ancestor` overlays in priority order).

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ELIMINANT" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ELIMINANT" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output "$FRESH"

No prior source or audit is copied. The replay verifies the
public input manifests and exact object bytes, then builds just
the new proof and three-name standard-only audit with Lean 4.36.0
defaults and the same 30-second / 3-GiB per-file caps.
