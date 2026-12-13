# Optional ERK10 source projection

The existing ERK10 dimension-zero certificate **built successfully on Lean/Mathlib 4.36.0** after regenerating all 456 generated Lean modules byte-for-byte. All 471 first-party modules built; the seven-query axiom audit and the target Lean kernel replay passed. This is a packaging check on an existing theorem, not a new bound, a publication, or a compatibility result for other Lean versions.

This bundle contains instructions, a local assembly tool, and a relative result receipt. It contains no generated Lean sources, toolchain archives, dependency caches, or compiled artifacts. Check the bundle with `sha256sum -c MANIFEST.sha256` (or `shasum -a 256 -c MANIFEST.sha256`). See [RESULT.json](RESULT.json) for the compiler, lock and source hashes.

## Assemble from the immutable source revision

Use Python 3.11+, Git 2.45+, and an RKResearch checkout containing commit `36ad56189fda821fb0972ff0d20b4e52755d668b` and its input blobs. The setup reads that Git tree, not the checkout's active branch or worktree. It neither fetches nor modifies the checkout. If a partial clone lacks inputs, a previously verified retained input directory can be supplied with `--seed`; each file is still checked against the pinned Git blob.

Set these local variables yourself:

- `RK_CHECKOUT`: the checkout above.
- `LEAN_BIN`: the absolute bin directory of the already installed Lean 4.36.0 release, containing lean, lake and leanchecker. Do not use an Elan shim directory.
- `PINNED_PACKAGE_CACHE`: an existing exact 4.36 dependency cache directory containing the nine package checkouts named in the pinned manifest, with appropriate compiled external artifacts. Use official pinned Mathlib cache output or the same exact packages built locally. This is an explicit external dependency trust input, not a first-party cache or a cross-version cache.

From the bundle directory:

```sh
BUNDLE=$(pwd -P)
WORK=$(mktemp -d)/projection
python3 -I -B -S "$BUNDLE/prepare.py" \
  --repo "$RK_CHECKOUT" --out "$WORK" --packages "$PINNED_PACKAGE_CACHE"
python3 -I -B -S "$BUNDLE/prepare.py" --verify "$WORK"
```

Omit `--packages` for a lightweight source-only preflight. Assembly then needs no Lean installation. The script checks the exact 444 arithmetic filenames, the 12 generated companions, and the four retained hand-authored scaffolds against the pinned manifests. It checks each regenerated source against its Git blob and SHA-256 and verifies the 505 assembled source files. The separate generated layer and build-root preserve the existing module names and both original package configurations. The certificate package's `../..` dependency resolves to the isolated RKResearch root.

With `--packages`, the tool checks every package revision and tracked worktree, checks for the directly imported Mathlib artifacts, and copies only those external package directories into the new scratch workspace. It rejects first-party oleans and escaping or absolute symlinks in the cache input. It does not symlink or hard-link to the dependency fixture, and it refuses to write into a pre-existing output workspace. Successful offline source-only assembly of this portable tool was checked separately; the result receipt comes from the actual 4.36 build of the same byte-identified projection.

## Build the specific target and audit it

Run the following in a POSIX shell after staging the exact dependencies. Keep builds in the new scratch workspace. The environment is isolated from ambient Lean search paths and caches, and Git network protocols and Lake cache downloads are disabled. The commands intentionally select one module, not the unrelated default `RKCert` umbrella.

```sh
mkdir -p "$WORK/home" "$WORK/tmp"
run_locked() {
  env -i HOME="$WORK/home" TMPDIR="$WORK/tmp" \
    PATH="$LEAN_BIN:/usr/bin:/bin" LANG=C.UTF-8 \
    LEAN_NUM_THREADS=2 LAKE_CACHE_DIR= LAKE_NO_CACHE=1 MATHLIB_NO_CACHE_ON_UPDATE=1 \
    GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null \
    GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=protocol.allow GIT_CONFIG_VALUE_0=never \
    GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0 GIT_TERMINAL_PROMPT=0 "$@"
}
(
  set -eu
  cd "$WORK/build-root/ai-generated/lean"
  case "$(run_locked "$LEAN_BIN/lean" --version)" in
    *611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9*) ;;
    *) printf '%s\n' 'Wrong Lean compiler for this projection.' >&2; exit 1 ;;
  esac
  run_locked "$LEAN_BIN/lake" --rehash --no-cache --fail-fast --no-ansi build \
    '+RKCert.ReviewedNative.ERK10DimensionZeroPortfolio:olean'
  run_locked "$LEAN_BIN/lake" --no-cache --no-ansi env \
    "$LEAN_BIN/lean" AuditGeneratedOverlay.lean
  run_locked "$LEAN_BIN/lake" --no-cache --no-ansi env \
    "$LEAN_BIN/leanchecker" -v RKCert.ReviewedNative.ERK10DimensionZeroPortfolio
) && python3 -I -B -S "$BUNDLE/prepare.py" --verify "$WORK"
```

On Linux the recorded run also limited CPU affinity to two CPUs. It began with zero first-party oleans, reached the 180-second limit, then completed in another 499.246 seconds in the same isolated workspace. Cumulative build time was 679.295 seconds. The regenerated sources, all 505 source-file hashes and timestamps, the direct external artifact hashes, and the 486 original manifest checks stayed unchanged. Each of the seven audited declarations depends only on `propext`, `Classical.choice`, and `Quot.sound`. The `leanchecker` command checks the target declarations against their imported environment; it does not recheck all Mathlib from a fresh environment. Copies of the exact logs and the trace checksums are preserved separately from this source-only bundle.

## Compatibility matrix and scratch retention

Test the **oldest supported** version, 4.34.1, and the **newest requested** version, 4.37.0-rc1, first, then 4.35.0. Use a new scratch view for each and the matching pinned Lean/Mathlib locks (see the version-hash table in the receipt). The 4.36 script deliberately rejects a different lock. In a distinct matrix harness, changing the scratch lockfiles for a new version must not change any proof module hash. Recompile all first-party sources and rerun the seven axiom queries and target kernel replay. Do not reuse any OLean across toolchains.

Planning basis from 4.36: about 3.1 GiB for the expanded compiler, 3.2 GiB for the external dependency cache, 0.8 GiB for proof build outputs, and about 55 MiB for the two source layers. The confirmed Linux toolchain archives are about 554 MiB (4.34.1), 567 MiB (4.35.0), and 629 MiB (4.37.0-rc1). Budget approximately 7–8 GiB per new version if exact dependencies are prepared directly in its workspace; budget 11–12 GiB peak if keeping a separate fixture and its independent copy on the same volume. These are planning estimates, not measurements of the other versions. Use sequential runs or separate storage rather than relying on cross-version caches.

If space is needed, first preserve the complete original 4.36 logs, both receipt manifests and every file they index, the portable bundle, and the small verified retained inputs. Verify both receipt manifests again. Reclaim only an explicitly identified optional scratch build's generated-source layers, compiler output directories, and duplicated external package cache. Don't touch the original dependency fixture, tracked sources, source manifests, release snapshots, or Palomar package. No cleanup is required to use this bundle.

Making this an **optional generator/build workflow** is distinct from removing tracked sources. Adoption of the optional workflow leaves the current checkout and every published pin intact. Removing checked-in modules would require a separate compatibility and reproducibility decision, including the rest of the Lean matrix and all downstream consumers. Nothing here authorizes that change.
