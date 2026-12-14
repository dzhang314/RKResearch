# Lean source policy

Use Lean’s module system for all new and modified Lean source in RKResearch,
including examples, audit files, and generated certificates. Put `module`
before imports and module documentation. Use explicit `public` imports, public
declarations, and `@[expose]` where clients need them.
A Lake configuration named `lakefile.lean` is exempt from the module header.

Keep Lean sources within 10,000 physical lines per file. Generators must emit
module-style Lean, including source packaged into archives. Check exported
interfaces and proof entry points on the pinned toolchain before publishing.
Run `python3 ai-generated/tools/check-lean-modules.py` from the repository root.
The checker recognizes a closed list of 28 historical standalone audit
inputs in `tools/legacy-lean-module-headers.tsv`. Only their module headers are
grandfathered, against the exact source and bundle checksum bytes. Do not
extend the list for new source or rewrite the sealed replay inputs in place.

# Proof-bundle dependency verification

For new bundles with the standard `PINNED.tsv` format, use the versioned
shared verifier `python3 ../../tools/verify-inputs-v1.py .` from a bundle
under `ai-generated/research/`. Preserve the original environment variable
`RK_M5_INPUT_ROOTS` and verifier output. Pin the versioned verifier at the
relevant Git revision in replay instructions; do not change this version
in place. Existing checksummed bundles and release snapshots stay intact.
