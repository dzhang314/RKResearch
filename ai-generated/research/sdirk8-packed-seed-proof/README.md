# One packed exact product for the SDIRK8 certificate

The active Lean library's
[packed product theorem](../../lean/RKCert/ReviewedNative/PackedResidueProduct.lean)
checks an integer equality at a packing base and a strict coefficient
norm bound. Together they prove the required product equality at
every root of the selector polynomial. Neither the quotient candidate
nor a single numerical evaluation is trusted.

The [fixture](src/AuditSDIRK8PackedSeedProduct.lean) verifies one
actual cleared seed product, at base $2^{1536}$, for the
[ten-stage SDIRK8 tableau](../sdirk8-linear-order-witness/README.md).
It also checks that a wrong remainder can pass the packed
equality but is rejected by the norm bound. The two pinned Lean
versions, 4.34.1 and 4.36.0, compiled and kernel-replayed the fixture
under the memory cap; see [the replay receipt](REPLAY.json).
The fixture does not establish the full inverse, root existence,
row sums, or word order.

## Reproducing the inputs

From the repository root, use Python with SymPy 1.14.0 and
python-flint 0.9.0 (do not use Python's optimized mode):

    TOP=$PWD
    PACKET=$TOP/ai-generated/research/sdirk8-packed-seed-proof
    WORK=$(mktemp -d)
    cp -R "$PACKET/src" "$WORK/src"
    DATA="$WORK/src/RKCert/ReviewedNative/SDIRK8ACWordWitnessData.lean"
    python "$PACKET/export-sdirk8-lean.py" --repo "$TOP" > "$DATA"
    echo "c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c  $DATA" | sha256sum -c -
    python "$PACKET/export-sdirk8-lean.py" --repo "$TOP" --audit "$DATA"

This generates, rather than tracks, the 137,965-byte coefficient
packet. The exporter reads and authenticates the original exact
witness source at a pinned Git revision. The Lean source in
this packet is an overlay, with its displayed module-relative
paths preserved.

With the selected Lean version and the corresponding built dependency
paths on LEAN_PATH, add the isolated output directory and compile
the overlay in dependency order:

    mkdir -p "$WORK/lib/RKCert/ReviewedNative"
    export LEAN_PATH="$WORK/lib:$LEAN_PATH"
    for MODULE in \
        RKCert/ReviewedNative/SDIRK8ACWordWitnessData \
        RKCert/ReviewedNative/SDIRK8ACWordWitnessIntegerGuard \
        AuditSDIRK8PackedSeedProduct
    do
        lean -M 2048 -j1 --root="$WORK/src" \
            -o "$WORK/lib/$MODULE.olean" "$WORK/src/$MODULE.lean" || break
    done

The dependency paths must include the active
[integer observation](../../lean/RKCert/ReviewedNative/IntegerPolyClearedObservation.lean)
and packed product modules compiled with that same Lean version.
