# Source-only replay of the actual width-18 sharp remaining census

This receipt is the minimal source delta from the published guarded Newton endpoint (exact baseline in REPLAY-DAG.json) to the two original, all-raw sharp census endpoints: literal living origin and unique physically living equal-clock pair. Because the two endpoints have a special F5⊂ker diag(b) premise, their conclusions do not eliminate the general sharp spill chart. The native f5=5 theorem for every original, strict Fin18/HasOrder 12 and the ≤10 actual zero-weight theorem for f6=7 appear earlier in the same dependency order.

The exact eligible source inputs and direct baseline import hashes are in the JSON. Each source is separately frozen with local manifest and doc. Reconstruct the dependency ordering by running the included script on a published baseline checkout and the root of the frozen research packages:

    python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH BASELINE

Use the stated Lean and Mathlib pins. Build the recorded published baseline packages first into their own output directory or use a separately checked baseline overlay. Add a fresh output directory FIRST to LEAN_PATH, along with that baseline output and the pinned library paths. For each module, cd into its source directory, check its SHA256, and run a direct one-thread invocation:

    lean -j1 -M2200 -o "$FRESH/MODULE.olean" MODULE.lean

No archived OLean or separate runtime arithmetic is needed for this delta. Every displayed endpoint reported only propext, Classical.choice and Quot.sound. This receipt does not include the separately developing late-spill chronological branch.
