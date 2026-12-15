### Small two-pin replay

This checks `RKCert.ReviewedNative.{AugmentedPacketPivots,UnitSpine,ComplementaryMoments}`
and their imports. It also caches four ring-theory modules for the local-spine
work. It does **not** build the whole package, run downstream audits, or prove
anything about a concrete tableau.

Use Python 3.9+, Git, curl and the official Lean 4.34.1 and 4.36.0 distributions.
From the repository root, set `LEAN434` and `LEAN436` to their installation
directories, and `SCRATCH` to a fresh absolute path outside the checkout:

```sh
python3 ai-generated/tools/rk-verify-bootstrap.py 434 "$PWD" "$SCRATCH" --bin "$LEAN434/bin"
python3 ai-generated/tools/rk-verify-bootstrap.py 436 "$PWD" "$SCRATCH" --bin "$LEAN436/bin"
```

The script checks the compiler and Mathlib commits. It shallow-fetches the revisions
from the 4.34.1 release lock or the 4.36.0 root manifest, reconstructs the local
`RKResearch` dependency in the scratch project, and uses `lake exe cache get` on
selected Mathlib imports. No `lake update` is needed. Add `--extra RKCert.…` for
another module; its import closure can be considerably larger.

For subsequent checks use the matching compiler from
`$SCRATCH/rk-verify-434/ai-generated/lean` or its `436` counterpart.
For example, this checks existing artifacts without rebuilding them:

```sh
(cd "$SCRATCH/rk-verify-434/ai-generated/lean" &&
  PATH="$LEAN434/bin:$PATH" lake --no-build build RKCert.ReviewedNative.UnitSpine)
```

A bootstrap rerun refreshes source copies unless given `--keep-source`. Use a
fresh scratch directory for an independent replay.
