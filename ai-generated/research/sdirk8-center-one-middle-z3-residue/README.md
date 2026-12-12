# Actual center-one Z3 residue modulo 1031

The Lean proof reads the actual third middle denominator from the
already checked signed cofactors. It does not assume a root of the
complement modulus. The generator independently checks the 33-term
list at 33 scalar points; Lean checks its packed carry identity.

Pass the absolute repository path and an absent absolute output
directory outside the checkout to the included Python generator.
Compare the coefficient, carry and Lean hashes to the included receipt.
