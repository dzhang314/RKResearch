# Unit check for the scaled center-one minor candidate

The candidate polynomial is a unit modulo the original complement
over the field of 1031 elements. Polynomial Euclid produces a
Bézout identity, which is checked at 65 scalar points and by a
separate companion-recurrence inverse calculation. This audit
checks the candidate, not the value of the actual minor in Lean.

Pass the absolute repository path, the absolute path to the
[independent candidate receipt](../sdirk8-center-one-scaled-target-audit/receipt.json),
and an absent absolute output path outside the checkout to the
enclosed Python script. The output should match this receipt.
