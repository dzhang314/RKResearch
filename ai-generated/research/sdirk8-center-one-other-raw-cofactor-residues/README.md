# The remaining two actual center-one cofactors at residue 1031

Two stock Lean proofs identify the actual cofactor residues from the
already-checked columns. R1 is the negative determinant of columns
0, 2, 3; R2 is the positive determinant of columns 0, 1, 3.
There is no assumption on the complement modulus or any cofactor pivot.

Run the included generator separately with selector `r1` or `r2`,
followed by the absolute repository path and a nonexistent absolute output
directory outside the checkout. Compare with the corresponding receipt.
Scalar determinants at 27 and 29 distinct points independently check
the two polynomial lists. Lean checks the two packed carry identities.
