# Clean-opening SDIRK8 scalar archive normalization

Four new Lean modules, no copied ancestor list or full audit logs.
The public parent d4b35e23349e7005bc168e6b7a2ca777b3624440 pins the
recursive imported source bytes and Lake locks. The compact lock pins
the exact verified RK ancestor artifact bytes in aggregate, and each
audit line gives the expected whole transcript hash and record count.

The incidence endpoint now uses pure functions of g,u,v with the
original explicit clean, source-only D2 and opposite nonclean
hypotheses; the physical frame pays its nonzero ratio guard. The
ring-level row constructor uses supplied coefficient and pair data.
Separately, over characteristic-zero fields, the archived guard-cleared
clock curve equals the checked symmetric clock tensor times 2^46*7^4
when g and the ratio guard are nonzero. No specialized valuation,
polynomial incidence deflation, or new exclusion is asserted.

## Independent replay

Use the exact previously checked original-archive overlay followed by
the P31 projection overlay containing the 39 universal-clock modules.
The overlays may move paths; the aggregate file bytes must match.
Reuse the Lean 4.36.0 executable and stock Lake dependencies.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ARCHIVE_ORIGINAL" \
        --ancestor "$VERIFIED_P31_PROJECTION" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ARCHIVE_ORIGINAL" \
        --ancestor "$VERIFIED_P31_PROJECTION" --lean "$LEAN" \
        --library-root "$MAIN/.lake/packages" --output /tmp/fresh-archive-scalar-normalization

The first command checks hashes only; the build starts at the second
replay invocation. The parameter and scalar-S audit consumers expect
five and two declarations respectively, using only propext,
Classical.choice, and Quot.sound. The build stops on the first error,
warning, unexpected axiom, or resource limit.
