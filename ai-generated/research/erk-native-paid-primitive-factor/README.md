# Paid primitive factor obstruction

Suppose a nonzero polynomial g divides the zero-constant primitive
of Xg with quotient h of degree at most two. The true trailing
degree goes up by two because its coefficient has a nonzero paid
denominator. Therefore h is a multiple of X squared. Every
nonzero coefficient at degree j of g then requires the same
reciprocal of j+2. The reciprocals are distinct in the paid
range, so g is a single monomial. In particular that primitive
cannot vanish at a nonzero clock.

Only the units through deg(g)+2 are used. This works over fields
of finite characteristic, with no positivity or splitting-field
argument; g need not be quadratic. Replay the source and its
fresh import on Lean 4.36.0. Both passed warning-clean, and the
export uses only the standard axioms.
