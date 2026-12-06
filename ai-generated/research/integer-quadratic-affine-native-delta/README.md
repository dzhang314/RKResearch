# Quadratic affine Horner signed prefixes

These reusable Lean definitions represent a polynomial over Z[sqrt(2)] by
two ordinary integer coefficient lists. They reuse the existing integer list
operations and the separately audited signed-radix prefix theorem.

The word theorem identifies their scalar read, including a read through any
commutative-ring homomorphism from the quadratic base, with the nested affine
Horner expression. The envelope theorem bounds the actual coefficient norm
by a nonnegative scalar Horner computation. Two signed congruences and that
strict bound then determine every coefficient through a prescribed degree.
No dense polynomial need be expanded for the three numerical checks.

The new generic declarations make no assertion about a particular RK tensor,
physical tableau, valuation, or stage-count bound.

## Replay

The two public integer-polynomial ancestors are pinned at commit 2485ab5e.
The separately checked IntegerPackedPrefix source and artifact family are
reused from its audited delta (the exact source and predecessor-manifest
hashes are in ANCESTOR-LOCK.json). The manifest lists only these 15 ancestor
artifacts, the eight directly used stock families, and the three new modules.

Use a previously verified ancestor overlay containing those three families,
the exact stock Lean 4.36.0 executable and its restored Mathlib dependencies:

    python replay.py --repo REPO --lean LEAN --library-root PACKAGES \
      --ancestor PREFIX_OVERLAY --prefix-source PREFIX_LEAN_SOURCE --verify-only

Remove --verify-only and supply --output FRESH_DIRECTORY for one fresh
serial replay of all three new modules. The compiler is capped at 30 seconds
and 3 GiB per module. The replay verifies all object bytes and the exact
four-declaration standard-only audit. It does not rebuild any unrelated
legacy physical proof or copy a historical coefficient table.

Local accepted build measurements (seconds / peak KiB): Word 6.942 /
1,089,888; Envelope 1.447 / 1,188,112; audit 7.126 / 1,051,572.
