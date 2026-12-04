# Evaluating the four archive cofactors

The literal archived cofactors commute with any ring homomorphism
between commutative rings. Applying this statement to polynomial
evaluation gives the exact common factor
g^4 D(U) D(V), where D(t)=t^3(t-1)^2(t-2), and carries the already
constructed polynomial quotient to the target ring without
requiring that factor to be nonzero.

If the target ring is a field and its ratio guard is nonzero,
the same evaluated polynomial witness equals the field's
normalized archive cofactor. Only this comparison uses division.
No valuation, algebraicity, residue computation, or stage
exclusion is asserted.

The public parent 92c07a364756d4f51bf50291dc868f8ddc4de1ee
pins the recursive Lean dependencies, Lake locks and replay
engine. DIRECT-IMPORTS pins the checked closure and stock source
and artifact bytes. The fresh audit checks exactly the ring map,
the evaluated factor, and the guarded field comparison.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output "$FRESH"

Use a verified overlay containing RearClosure and the revised
rear-slot API. Repeat --ancestor for additional verified
overlays in priority order.
