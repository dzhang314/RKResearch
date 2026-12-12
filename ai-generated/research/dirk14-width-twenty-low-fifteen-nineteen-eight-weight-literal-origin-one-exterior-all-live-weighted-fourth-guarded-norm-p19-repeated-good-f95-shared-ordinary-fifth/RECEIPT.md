# Exact fifth test excludes the last good residue component

The ordinary fifth companion has unit gcd with the shared quadratic
from the three surviving roles. The early trace agrees with its
fixed-linear plus quadratic decomposition. The norm over the entire
omitted cubic agrees with the independent Newton trace formula.

This removes the degree-95 factor of multiplicity six. The raw
residue polynomial still has degree 24. Its three prime-field
roots were ruled out by the separate pinned theorem, so the
joined support is empty. This excludes the exact real width-20
chart specified in the proof, not all real 20-stage DIRK methods
of order 14. The unrestricted bound stays 20–21 stages.

The source-only draft needed two name-resolution fixes: the
existing hash helper comes from the pinned module, and the
returned raw/joined ledger uses the variable validated above.
No test condition changed.

Reproduce with `sha256sum -c SHA256SUMS` and `bash fifth95.sh`
using python-flint 0.9.0. Compare literal stdout and stderr.
