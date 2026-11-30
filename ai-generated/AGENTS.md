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
