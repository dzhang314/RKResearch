# Actual signed clock-product reads and their support

On the original order-eight, strict diagonal, nine-edge frame, E is
the actual signed accelerator divided by its known common power of
the diagonal and O is one actual normalized strict step of E.
Chronology confines E to zero-based sites at most six and O to sites
at most five. If the ordinary quadratic defect is supported only at
the original source, both E and O have zero value at that source:
the source singleton is then a genuine pure input, and its signed
read and first strict advance are both paid by the ordinary order.

Independently of the source-only premise, an arbitrary product of
clock factors of length at most five for E, or four for O, pairs with
the actual signed feature exactly as its paid scalar rooted-word
value, after multiplying by the known g^5 or g^6. A product vanishes
when one of its factors is a repeated target clock. No division by an
individual clock difference or by either quadratic opening factor
occurs here.

This packet does not interpolate the nodal products on selected
stages, identify whole archived polynomials, or exclude the chart.

## Replay

Lean 4.36.0; use the pinned P31 object tree and independently rebuilt
clean-opening support, quadratic-hop and signed-incidence packets.
The three new sources are fresh and the seven-declaration exact axiom
output is compared with the saved receipt.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-signed-words
