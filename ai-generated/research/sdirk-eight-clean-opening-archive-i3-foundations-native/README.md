# Degree and finite-evaluation foundations for the actual incidence

The degree lane proves the word budget for any commutative
coefficient ring. With the diagonal and first opening in the
base ring, the opposite variable adds at most three degrees
in the signed tail. The three calibration tables therefore
have opposite degree at most three. This is not yet a degree
bound for the final incidence.

The separate point lane checks equality of the original
incidence and the finite receipt at the eight residues 3
through 10. It reads the actual primitive cofactors and the
original incidence formula; no table of sample values is copied.
It does not prove polynomial equality.

Use the pinned Lean 4.36.0 executable and verified ancestor
objects. Each lane can be verified and rebuilt independently:

    sha256sum -c SHA256SUMS
    python3 -B replay.py degree --repo "$MAIN" --ancestor "$DEG_ANCESTORS" \
      --lean "$LEAN" --verify-only
    python3 -B replay.py degree --repo "$MAIN" --ancestor "$DEG_ANCESTORS" \
      --lean "$LEAN" --output "$FRESH_DEGREE"
    python3 -B replay.py points --repo "$MAIN" --ancestor "$POINT_ANCESTORS" \
      --lean "$LEAN" --output "$FRESH_POINTS"
    python3 -B replay.py audit --repo "$MAIN" --ancestor "$FRESH_DEGREE" \
      --ancestor "$FRESH_POINTS" --lean "$LEAN" --output "$FRESH_AUDIT"

Supply additional verified ancestor overlays in priority order
if needed. The audit reproduces the six reported axioms lists for
the generic word budget and point lane; it does not name the
head-degree declarations. The main degree and point objects
are checked byte-for-byte. No projection or stage exclusion is
asserted.
