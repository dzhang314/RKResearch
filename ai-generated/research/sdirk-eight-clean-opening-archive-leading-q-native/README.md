# Native four-cofactor interpolation for the opposite-opening top coefficient

This is the audited completion of the four-point pilot, with **all
43 distinct diagonal values** 0 through 42 in F1031 checked. The
actual raw opposite-leading cofactors, read at cap 18 in the opposite
opening, have diagonal degree at most 42 by the public parent ledger.
The supplied four coefficient lists (degrees 27,28,28,29) are generated
from the already-published exact full-H arithmetic receipt. All four
actual polynomials agree with these receipts by interpolation.

The main statements are `LeadingQSection.leading_q_eq_receipt_1031`,
`leading_q_eval_receipt_1031`, `leading_I3_diagonal_degree_1031` and
`leading_I3_eval_1031` in the existing CleanOpening namespace. For U=559
and F1031, the actual raw omitted-row V^348 coefficient now has diagonal
degree at most **577** and can be evaluated using the four verified
cofactor Horner inputs. No leading coefficient nonvanishing is assumed
in this process. This is not yet a native match to the raw I3 leading
coefficient receipt (the polynomial H), a common-root exclusion, or a
valuation/integrality theorem.

Public parent 829520b596858d8c833821510a765a829fb55c59. The complete
packet carries eight new module-style files and an exact ten-declaration
axiom audit; only propext, Classical.choice and Quot.sound occur.
All eight checked on stock Lean 4.36.0 without diagnostics, default
recursion/heartbeat, bounded serial builds. The numerical modules use
kernel `decide`, not `native_decide`.

The short generated Q lists are checked against pinned public
arithmetic; neither the old receipt nor ancestor manifests are duplicated.
Replay needs a byte-identical validated diagonal proof overlay, the
stock libraries, and a fresh output directory:

```sh
python -B replay.py --repo "$REPO" --ancestor "$DIAGONAL_OVERLAY" \
  --lean "$LEAN" --library-root "$REPO/.lake/packages" \
  --output "$FRESH"
```

Use `--verify-only` instead of `--output` for read-only validation of
the source, receipt regeneration and exact 10,445 ancestor-object pins.
