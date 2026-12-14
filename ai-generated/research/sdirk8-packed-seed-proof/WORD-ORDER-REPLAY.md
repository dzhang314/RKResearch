# Lean replay: the strict real SDIRK affine minimum

The [real theorem](src/AuditSDIRK8RealMinimal.lean) proves that
ten stages are necessary and sufficient for strict real SDIRK
at affine word order eight. The witness has a positive common
diagonal and fails affine order nine. The [actual tableau theorem](src/AuditSDIRK8AffineOrderEight.lean)
checks the word conditions at any selector root in a characteristic-zero
field. There is no remaining center, packet, or moment hypothesis.

The [reflected proof](CONDENSED-WORD-PROOF.md) pays for the two end
spaces and the one middle operation. The verified sources reuse the
same selector and normalized tableau as the original exact replay.
The [exact-orders theorem](src/AuditSDIRK8ExactOrders.lean) gives
ordinary order four and failure at order five for the same tableau.
This is not an ordinary order-eight upper bound.

## Source reproduction

Start at the repository root in a Git checkout containing the full
revision history. Use Python without -O, SymPy 1.14.0 and
python-flint 0.9.0. A single driver stages and authenticates every
local source in the exact-orders import closure (226 modules). It checks the
[manifest](word-order.tsv), regenerates 45 modules, and prints a
dependency-first build order.

```bash
set -eu
PACKET="$PWD/ai-generated/research/sdirk8-packed-seed-proof"
WORK=$(mktemp -d)
python3 -B "$PACKET/word-order.py" "$WORK/src" > "$WORK/order"
python3 -B "$PACKET/word-order.py" --check "$WORK/src" | cmp - "$WORK/order"
```

This command only prepares sources. It neither installs Lean nor
downloads Mathlib. The historical packet and its SHA-256 manifests
are unchanged. No generated coefficient tables or compiled objects
are checked into this overlay.

## Compile on either pin

Use the selected compiler and build the packages in its matching
Mathlib environment. The Mathlib revisions are
`d13f23b723b8a846827a245b89c10fc7d3f11612` for Lean 4.34.1 and
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for Lean 4.36.0.
Set LEAN_PATH to the compiled library paths of those external
packages, not to an older RKCert overlay. Use a separate work
directory for each Lean pin.

```bash
mkdir -p "$WORK/lib"
export LEAN_PATH="$WORK/lib:$LEAN_PATH"
while IFS= read -r mod; do
    stem=$(printf '%s' "$mod" | tr '.' '/')
    mkdir -p "$WORK/lib/$(dirname "$stem")"
    lean -M2048 -j1 -DwarningAsError=true --root="$WORK/src" \
        -o "$WORK/lib/$stem.olean" "$WORK/src/$stem.lean"
done < "$WORK/order"
```

Keep the private companions produced by Lean: some proof modules use
nonpublic imports. The [receipt](AFFINE-ORDER-REPLAY.json) records the
strict final checks and the source hashes. Both pins report only
propext, Classical.choice and Quot.sound for the endpoint theorems.
The full staged source list regenerates byte-for-byte; the final
compile receipts used authenticated same-pin dependency overlays.
The separate Lean checker replayed the modulus-19 arithmetic gate on
both pins, not the full endpoints. The archived ordinary proof uses
the [shared nonvanishing transfer](../../lean/RKCert/ReviewedNative/MonicHornerModularNonzero.lean).
The predecessor of the [shared integral reduction provider](../../lean/RKCert/ReviewedNative/NativeModularRootLift.lean)
is preserved at the manifest's base revision; the new proof uses ideal
lying-over with the same public interface.
Both existing direct clients of the shared reduction provider were
also rebuilt on both pins. The factor-lift client passed with warnings
as errors; the Lobatto client passed normally with its existing local
style warnings. On 4.36.0 those warnings were byte-identical before
and after the amendment.
