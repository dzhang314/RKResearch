# Strict SDIRK7 all-live source release and cold runner

`release.json` names the 36 research package manifests in source-topological
order, with SHA-256 and counts. All 36 are additional relative to published
baseline `3975ccbf806b54f57e6abd7d2cd1a2b057f3173c`; the `baseline` object
separates the already-published `RKResearch`, `RKCert`, and native
finite-free lifting sources. The independent exact one-exceptional
Python packet is pinned separately and is not a Lean import.

`cold-build.py` verifies each manifest byte-for-byte, all manifest
members and all inter-package imports, then determines the literal
source-level topological closure of the two all-live endpoints.
Observed plan from the pinned published baseline: 248 research source
modules in 36 source packets and 25 already-published source modules.
The program ignores generated build artifacts from the work area. It never
copies candidate research into the published baseline or writes into Git.
The full pinned toolchain and Mathlib revision are in `release.json`.

## Cold independent command

Use a clean worktree at the published baseline for `repo`; use an
absolute directory containing the 36 signed-by-hash research source
packages and the independent arithmetic packet for `stage`. Put `out`
outside both; it must be empty or absent. `runner` is this packet's
absolute directory. Initialize the normal pinned dependencies and their
public Mathlib artifact cache once (`lake -d ai-generated/lean exe cache get`)
if the checkout has no dependency artifacts yet. No experimental local
Lean objects should be provided.

```sh
(
  cd "$repo"
  test "$(git rev-parse HEAD)" = 3975ccbf806b54f57e6abd7d2cd1a2b057f3173c
  export LEAN_NUM_THREADS=1
  env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ai-generated/lean build \
    '@mathlib/+Mathlib.Algebra.Field.ZMod:olean'
  env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ai-generated/lean build \
    '@mathlib/+Mathlib.Algebra.QuadraticAlgebra.Defs:olean'
  env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ai-generated/lean env \
    python3 -B "$runner/cold-build.py" --repo "$repo" --stage "$stage" \
    --out "$out" --build
)
```

The two targeted Mathlib builds ensure both modules coexist in a single
ordinary Mathlib search root. After that every reachable published-project
and research module is compiled in topological order into `out`, one
`lean -j1` process at a time. Optional `--max-mem` and `--timeout`
control per-file MiB and seconds. `--show-plan` prints the compiler order;
without `--build` no Lean objects are written and no pin is acquired.
The source, hash and import plan was replayed from the actual baseline;
the two final native endpoints were previously kernel-checked against
its pinned objects. This bundle does not assert that the full fresh
273-module build has already finished in a new checkout.

`SDIRKSevenAllLiveEight` has the standard-only conditional endpoint.
`SDIRKSevenAllLiveEightCompiled` discharges its exact arithmetic
premises with the prior 42 isolated compiler leaves, and still requires
all eight actual nonzero weights. The independent mathematical
real stage minimum is not duplicated here.
