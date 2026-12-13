# Shared Cauchy and coordinate tests

One shifted Cauchy calculation now handles the anchored and unanchored
endpoint tests. A second lemma shares the actual-coordinate argument
between the explicit endpoint, the lower triangular endpoint with a
specified zero row, and the constant-probe defect criterion. Their
hypotheses, theorem statements, and public imports are unchanged. The
two refactors together remove 30 net Lean lines in four files.

The local proofs and the active one-gap certificate passed on Lean
4.34.1 and 4.36.0. The [receipt](receipt.json) records the four source
hashes and distinguishes the local checks from the 71-module build.
In the latter, only `EndpointCauchy` changed: it and its ten downstream
modules rebuilt, and the other 60 artifacts were verified against the
unchanged, same-version sources. The field and ring audit output was
byte-identical. This is not a new Lean certificate for the written
ordinary DIRK bound.

For a fresh certificate replay, use the earlier
[71-module source projection](../field-transfer/README.md) at its
published revision `ede33561555f287f2aca6366cd0ebe6ccf785790`.
Replace only the source and SHA-256 for `EndpointCauchy` with the
values in this receipt, retaining the module order and the previous
one-line wrapper projection excluding `ERKUniform`. The old ledger
and receipts still describe their original source revisions.
