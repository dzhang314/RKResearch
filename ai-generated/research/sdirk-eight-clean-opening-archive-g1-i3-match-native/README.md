# Coprimality of the actual finite SDIRK8 section

This packet identifies the original omitted-row incidence
with the independently checked receipt at g=1 and U=559,
over the polynomial ring (Z/1031Z)[V].

1. The actual incidence and the receipt have degree at most
   252. Thus 253 distinct evaluations can determine whether
   they are equal. The residues 3 through 255 are distinct
   units and avoid 0, 1 and 2.
2. The sample checks evaluate the original homogeneous
   incidence using the actual primitive cofactors. They
   compare with the independently supplied receipt, not with
   another copy of the incidence formula. Only the interval
   starts and sizes are generated; no table of sampled values
   or additional coefficient table is stored.
3. The structural coverage proof joins the adjacent ranges
   and applies the degree rule to get polynomial equality.
   Together with the previous actual S match, the previously
   verified Bézout combination proves the actual S and I3
   coprime at this fixed finite section.

This is a modular statement. It does not prove a
characteristic-zero resultant is nonzero, algebraicity,
valuation constraints, or exclusion of a tableau.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --lean "$LEAN" --library-root "$MAIN/.lake/packages" --output "$FRESH"

Additional verified ancestor overlays may be supplied in
priority order. Replay checks the Lean 4.36.0 executable,
source and object ancestry, all exact generated sources, the
new proof objects and the nine-name standard-only audit.
The numerical capsules use a local recursion depth only;
default heartbeat and the per-module wall and RSS caps are
not changed.
