# Actual quadratic support and affine source-column relation

Let A and b be an ordinary order-eight Runge--Kutta tableau over a
characteristic-zero field, with lower-triangular A, common nonzero
diagonal g, and an actual nine-edge strict path to a nonzero individual
output weight. The frame is chronological and has exactly ten stages.
The statements below concern the original physical coordinates.

* If the first normalized forward opening factor vanishes, every
  nonzero ordinary quadratic defect has clock g. The first defect is
  g squared in the doubled convention and the next two vanish. This
  does not exclude another physical stage at clock g.
* If the opposite normalized opening factor vanishes, some other stage
  shares the actual sink clock 1-g and has a nonzero signed quadratic
  defect. No assertion about that stage's individual output weight is
  made. The signed result comes from the original terminal pivot and
  the exact zero sum, not from reversing an artificial uniform row.
* Suppose separately that the ordinary quadratic defect is supported
  at the single literal source. Then its individual output weight is
  zero, and the normalized source column of A-gI has a cubic zero
  profile. Weighted annihilation puts this column in the same
  two-dimensional row space as the actual signed defect and its first
  strict step. If the opposite opening factor is also nonzero, the
  latter step is a clock multiple of the signed defect. Consequently
  the actual weighted source tap at every stage is the normalized
  signed defect times one affine polynomial in the opposite clock.

Source-only support and the opposite nonzero factor are separate
premises of the last result. The existing written defect-count and
both-clean-end exclusion are not native endpoints of this packet.
Uniqueness of the corresponding physical clock is a sufficient
condition for each, but is not assumed for the general support results.
No calibration, weight-support, other-clock distinctness, strict SDIRK8
lower bound, or valuation exclusion is proved here.

## Replay

Lean 4.36.0; reuse the source-hash-checked P31 cold object tree. Both
sources are compiled fresh, and the new eight-declaration exact audit
must match the saved standard-only output.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --source-checkout "$MAIN/ai-generated/lean" \
        --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-support
