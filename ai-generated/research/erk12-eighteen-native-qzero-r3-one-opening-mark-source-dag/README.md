# Source-only cold replay graph for the literal one-mark exit

The baseline and exact source hashes are in `ordered-sources.json`.
The graph visits all project imports before each new source,
stopping at already published modules. It does not add generated
compiler files, broad Lake builds, or unreviewed dependencies.

Regenerate from a clean checkout and the directory of verified
worker research packets using:

```sh
python make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH b8ff9e658f2f094bab1b6ff3cb43cb11a391e67a
```

Replay in the listed order inside a fresh private OLean output
overlay on the pinned Lean 4.36.0/Mathlib environment, placing its
fresh path before the verified baseline and Mathlib-only imports:

```sh
lean -j1 -M2200 -o FRESH/ModuleName.olean ModuleName.lean
```

The new endpoints have only the standard Lean axioms. This is
the original one-mark chart, not a complete rank-three or
width-eighteen floor.
