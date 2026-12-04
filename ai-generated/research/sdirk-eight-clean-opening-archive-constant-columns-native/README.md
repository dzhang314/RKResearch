# Common constant direction of the SDIRK8 archive columns

After factoring the visible powers and rear guards out of the
four columns, all four constant terms lie on one line. The
generic cofactor lemma then gives, for each literal archive
cofactor over any commutative ring's polynomial ring, the
common factor X^4 D(U) D(V), with D(t)=t^3(t-1)^2(t-2).
The quotients are defined by coefficient shifts, without
division or nonzero assumptions.

The cofactor identity retains `RearSlots X (C u) (C v)` as an
explicit premise: the reflected rear row identities must be
provided. This packet does not discharge that premise, specialize
to the clean tableau chart, or invoke any valuation or stage
exclusion.

Parent de20f5a20734a94723b6e1ef9b99fefd65bba883 pins the source
closure, Lake locks, and replay engine. DIRECT-IMPORTS records
the checked normalized-column and stock dependencies. The audit
imports the newly rebuilt leaf and verifies precisely two
declarations against the standard axiom set.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output /tmp/fresh-archive-constant-columns

Use a verified ancestor overlay containing the normalized columns.
Repeat --ancestor for additional overlays in priority order.
