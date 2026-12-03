# The original first mismatch with joint coordinate labels

Chronologically seek the first physical coordinate at which a vector
outside a mask-stable subspace cannot be matched. All earlier coordinates
admit one common subspace witness. At the first failure, even its own
label block cannot match: any supposed independent block witness could
be patched over the common earlier match by the coordinate mask.

The label type is arbitrary. In particular, the pair of a numerical
clock and a multiplier value is retained as a pair, and its mask is the
composition of the two individual masks. This avoids an injective cast
of arbitrarily many physical labels into the coefficient field. Neither
the characteristic nor the field cardinality is restricted.

Replay the source followed by the fresh audit on Lean 4.36.0. Both
ran warning-clean; all four exports depend only on the standard axioms.
