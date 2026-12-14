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

## Checked affine minimum

The [real minimum theorem](src/AuditSDIRK8RealMinimal.lean) proves that
ten stages are necessary and sufficient for real strict SDIRK
at affine word order eight. Its witness has a positive common
diagonal and fails affine order nine. The [actual tableau theorem](src/AuditSDIRK8AffineOrderEight.lean)
checks the word conditions at any selector root over a
characteristic-zero field. It no longer assumes a moment or center
identity.

Both endpoints compiled with axiom checks on Lean 4.34.1 and 4.36.0;
see [the source manifest and replay](WORD-ORDER-REPLAY.md). The separate
[exact-orders theorem](src/AuditSDIRK8ExactOrders.lean) also checks
ordinary order four and failure of ordinary order five for this
same tableau. This is not an ordinary order-eight method.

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

## The three a-centered factors

The [shared readout](src/RKCert/ReviewedNative/SDIRK8CenterAProduct.lean)
checks the factors with indices $k=1,4,7$ using the same generated
coefficient data and the same packed product theorem. The three small
audits verify one square and then two products at bases $2^{1536}$,
$2^{3072}$, and $2^{4608}$, respectively. Their conclusions verify
both the integer equality and the strict coefficient bound.

The four files compiled warning-free and passed kernel replay on Lean
4.34.1 and 4.36.0. The [center-A receipt](CENTER-A-REPLAY.json) records
the source hashes, exact package revisions, input closure, and checks.
For each pin, use a separate work directory with that pin's compiled
dependencies and the generated overlay from the preceding instructions.
Only the ten providers listed first in the receipt's topological
order are needed. Eight are active library sources at the recorded
revision; the last two are the previously generated Data module and
the existing IntegerGuard module.

From the same shell, after building those providers with the chosen pin:

```bash
replay_modules () (
    set -eu
    (cd "$PACKET" && sha256sum -c SHA256SUMS)
    cd "$WORK"
    export LEAN_PATH="$WORK/lib${LEAN_PATH:+:$LEAN_PATH}"
    for MODULE
    do
        timeout 90s lean -M 2048 -j1 -DwarningAsError=true --root="$WORK/src" \
            -o "$WORK/lib/$MODULE.olean" "$WORK/src/$MODULE.lean"
        timeout 90s leanchecker --verbose "${MODULE//\//.}"
    done
)
replay_center () {
    local CENTER=$1
    replay_modules \
        "RKCert/ReviewedNative/SDIRK8Center${CENTER}Product" \
        "AuditSDIRK8Center${CENTER}Square" "AuditSDIRK8Center${CENTER}Pair" \
        "AuditSDIRK8Center${CENTER}Triple"
}
replay_center A
```

The recorded runs also monitored resident memory and free space; these
limits are in the receipt. No generated coefficient file or build
output is checked into this packet.

## The three m-centered factors

The [m-centered readout](src/RKCert/ReviewedNative/SDIRK8CenterMProduct.lean)
reuses the a-centered provider's fixed clock squares and its packed
product readout, with the same generated data. The three m-centered
audits check the corresponding square, pair, and triple at the same
bases. All four sources compiled warning-free and passed kernel
replay on Lean 4.34.1 and 4.36.0; see the
[center-M receipt](CENTER-M-REPLAY.json).

After building the a-centered provider with the chosen pin, run
`replay_center M` in the same shell. The m-centered modules
do not import the a-centered audits. These are separate factor
checks, not a verification of the full determinant, its inverse,
or the tableau's order.

## Joining the centered factors symbolically

The [symbolic join](src/AuditSDIRK8CenterJoin.lean) combines the six
checked factors with the difference of the two centered squares.
It assumes a root of the selector polynomial and the three scaled
clock equalities. There is no new packed arithmetic, normalized
joint residue, or claim about the full determinant or its inverse.

After replaying both sets with the same pin, run
`replay_modules AuditSDIRK8CenterJoin`. The one-file join compiled
warning-free and passed kernel replay on both Lean versions. See
the [join receipt](CENTER-JOIN-REPLAY.json).

## The reflected nodal-product identity

The [standalone orbital lemma](src/AuditSDIRK8OrbitalDenominatorProduct.lean)
groups the five leading nodal rows of a reflected ten-clock list.
The twenty ordered pairs give the factor $4^{20}$, and the ten
reversed pairs give a positive sign. The fixed-head factors and the
seven centered factors stay visible. The identity is division-free
and needs neither distinct clocks nor a field.

This standalone module does not use the cleared polynomial
evaluations or certify the inverse. The one source
compiled warning-free and passed kernel replay on both pins; see the
[orbital receipt](ORBITAL-REPLAY.json). It imports only Mathlib.
With `PACKET`, `WORK`, and the pinned Mathlib paths set as above, place the
one source in `$WORK/src`, create `$WORK/lib`, and run
`replay_modules AuditSDIRK8OrbitalDenominatorProduct`. No data generation
or other packet module is needed for this check.

## Reading the first five cleared nodal factors

The [evaluation bridge](src/AuditSDIRK8OrbitalEval.lean) reads the
five existing nodal factors at any root of the selector polynomial.
It preserves the factor $4^{20}$ and needs no distinctness or
nonvanishing premise. It only expands finite index lists, not the
concrete coefficient residues.

With the chosen pin's IntegerGuard providers and the standalone
orbital module already built, run `replay_modules AuditSDIRK8OrbitalEval`.
The [provider receipt](CENTER-A-REPLAY.json) and [orbital receipt](ORBITAL-REPLAY.json)
identify the dependencies. No A/M factor checks or join are needed.

Both pins compiled warning-free and passed kernel replay. On 4.36.0
the first kernel run hit the local 1.55 GiB watcher after compilation.
A separate kernel-only replay of the identical artifact passed under
a local 1.75 GiB watcher, without recompiling or changing any OS limit.
See the [evaluation receipt](ORBITAL-EVAL-REPLAY.json). This does not
establish the full determinant, inverse, or order.

## The selected rear action without a fit assumption

The [final typed bridge](src/AuditSDIRK8RearAction.lean) verifies the four
selected actions on the actual rear five rows at a characteristic-zero
selector root. The [decoder](src/AuditSDIRK8ActualDecodeAction.lean)
recovers an arbitrary four-entry row using three cardinals and one pivot.
The [actual left inverse](src/AuditSDIRK8ActualBasisInverse.lean) applies
the [same bordered-matrix identity](src/RKCert/ReviewedNative/LowerBorderMatrix.lean)
to the selected basis. Square-matrix direct finiteness gives the right
inverse, so the older conditional middle-block fit is now a theorem.

With the same-pin providers of `AuditSDIRK8RearActionJoin` on `LEAN_PATH`,
stage the six sources in [the receipt's order](REAR-ACTION-ACTUAL-REPLAY.json)
and run `replay_modules` on that list in the existing overlay. Mathlib's
`Matrix.SemiringInverse` supplies direct finiteness. The typed axiom checks
and independent kernel replay of the final module passed on Lean 4.34.1
and 4.36.0, with the separate 1.75 GiB kernel replay budget. The 4.34.1
compiler completed the decoder despite internal simplifier diagnostics;
those did not occur in its independent final kernel replay or on 4.36.0.

This does not yet verify the front action, full symmetry, selector-root
existence, or word order for the actual tableau.

## The selected action on all ten physical rows

The [front scalar compatibility](src/AuditSDIRK8FrontProfiles.lean)
uses the paid opening cancellation to make the fourth row's fourth
interpolation correction zero. The [three-tap lemma](src/AuditSDIRK8ThreeTapFront.lean)
then reuses the existing decoder; the first three rows use their
literal taps and the fifth uses the unmodified decoder. The
[stored prefix calculation](src/AuditSDIRK8FrontPrefix.lean) joins
those five cases. The [physical bridge](src/AuditSDIRK8JoinedAction.lean)
reads the front block through triangular clipping, splits the stage sum
once, and dispatches to that calculation or the already verified rear.

With the same-pin rear-action overlay available, stage the four sources
in the [joined-action receipt](JOINED-ACTION-REPLAY.json) and use its
order with `replay_modules`. Strict compilation, typed axiom checks and
independent final kernel replay passed on both Lean 4.34.1 and 4.36.0,
with the same bounded 1.75 GiB kernel replay. This verifies the four
selected actions on every actual row at a characteristic-zero selector
root. It does not assert symmetry, existence of a real selector root,
or affine-test order for the whole tableau.

## A real selector root

The [selector bracket](src/AuditSDIRK8SelectorReal.lean) proves existence
of a real root with (400205/1000<y<400218/1000). Equivalently,
(30.785<y/13<30.786). It evaluates two rational Horner signs by the
kernel, then applies the existing
[polynomial bracket](../../lean/RKCert/ReviewedNative/PolynomialBracket.lean)
to the negated selector. No numerical interval enclosure or
`native_decide` axiom is used.

With the same-pin generated Data and the active polynomial bracket
compiled, run `replay_modules AuditSDIRK8SelectorReal`. The
[selector receipt](SELECTOR-REAL-REPLAY.json) records the strict compile,
typed axiom check, and independent final kernel replay on Lean 4.34.1
and 4.36.0. This supplies a real root for the selected-action theorem.
It does not give uniqueness, reflected symmetry, or full affine-test
order for the physical tableau.

## Pure and single-defect moments of the physical tableau

One [Lagrange coefficient identity](../../lean/RKCert/ReviewedNative/LagrangeNodalCorrection.lean)
recovers both sets of moments. The physical weights are the cardinal
quadrature weights plus an affine correction in nodal-derivative
coordinates. The products of weights and selected defects are a single
cubic in the same coordinates. In each case the correction has no
degree-nine coefficient in the required range. This proves the pure
moments through clock degree seven and the vanishing single-defect
moments through degree five at a characteristic-zero selector root.

The concrete reads use the existing [legacy divisor](LEGACY-DIVISORS.md)
and [nodal numerator](NODAL-MOMENTS.md) proofs rather than rechecking their
coefficient tables. The signed tail factors follow from the same clock
and weight reflection, without a positivity assumption. The final
[weight](src/AuditSDIRK8ActualNodalWeight.lean) and
[defect](src/AuditSDIRK8ActualNodalDefect.lean) modules apply these reads.

With their same-pin providers built, stage the shared Lagrange source
under `RKCert/ReviewedNative` in the overlay. Use the Lean compile command
from the example above in the order recorded in
[the receipt](ACTUAL-NODAL-MOMENTS-REPLAY.json). The historical
`SHA256SUMS` file authenticates the original packet revision
`c30632ed80ea224f8230fded4861af0f121db7fb`, not these later additions.
Retain the provider private object companions for the nonpublic
`import all` proof dependencies. The historical provider sources are
unchanged. Targeted strict compilation and five typed axiom checks
passed on Lean 4.34.1 and 4.36.0; both independent `leanchecker` runs
stopped at the memory limit. This is not a proof of the two-defect moments,
the weighted adjoint, or affine-test order eight.

The [condensed word proof](CONDENSED-WORD-PROOF.md) combines these verified
reads with the exact double-defect and rank-one checks to recover the
affine order eight without enumerating the words. The full implication
is now Lean-checked in the [reflected overlay](WORD-ORDER-REPLAY.md).
The older complete replay remains available.

## The reflected adjoint, conditional on one moment

The [actual adjoint](src/AuditSDIRK8ActualAdjoint.lean) now pulls the
normalized primitive across the reflected pairing assuming only the
constant reflected double-defect moment at the selector root. The
clock pulls across to multiplication by the terminal clock minus the
stage clock without this assumption.

The proof starts with a [generic scalar symmetry calculation](../../lean/RKCert/ReviewedNative/SDIRK8LowSkew.lean)
on the four low profiles. The actual pure and single-defect moments
supply its other premises. The leading corner follows by splitting
the low pairing into a corner and a pair of transposed cross terms.
The literal last row and column complete symmetry, and the existing
clipped physical reads transfer it to the actual primitive. The
weighted-entry proof uses the stored basis factor only to transport
symmetry; it does not use its correctness as an inverse.

Use the source order in the [receipt](REFLECTED-ADJOINT-REPLAY.json)
with the previously authenticated same-pin providers (including their
private object companions). Strict builds and the typed adjoint checks
passed on Lean 4.34.1 and 4.36.0; the separate kernel replays hit the
memory cap. The constant double-defect equality is discharged by the
[reflected quadratic fit](src/AuditQuadraticFit.lean) in the final
overlay.
