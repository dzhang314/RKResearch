# Actual common-fibre reads on the original minimum prefix

For any cut at most 12, `actual_minimum_block_match_iff_exterior_zeros`
shows that matching an original clock block in the literal invariant
mask space is exactly vanishing at its exterior rows. The converse
uses the checked original prefix mask bank, not an arbitrary independent
row projection or a reduced tableau.

An actual nonzero common clock has physically ordered exterior
constraints. The first raw row reads `u + v*w(i)` on `u + v*w`.
A later same-clock living row has zero head and reads `u`. At any
cut, `actual_minimum_common_fibre_two_literal_reads` characterizes
block matching by only those reached constraints. Its explicit first
and later hypotheses are earned by the separate actual CommonFirstOpening
theorem; no generic first-tie or completed-fibre axiom is assumed.

Native check: pinned Lean 4.36.0 / Mathlib fc4f59e, single direct thread.
Compile LiteralBlockMatch after the exact MinimumLiteralMaskPrefixPayment;
compile CommonFibreReads after LiteralBlockMatch and the exact
MinimumCommonFirstOpening. Actual scope is the original real Fin18
pre-marker prefix of the sharp minimum aligned three-unit chart;
this is **not** a final nonzero-numerator contradiction.

Worker checks: LiteralBlockMatch 3.62s; CommonFibreReads 1.18s. Both
axiom reports are exactly propext, Classical.choice, Quot.sound.
