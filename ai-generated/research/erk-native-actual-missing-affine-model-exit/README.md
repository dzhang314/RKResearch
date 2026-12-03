# The actual fixed-grid primitive cannot preserve a missing affine model read

Over a characteristic-zero field, let the literal sampled derivative
of the doubly anchored interpolation operator be evaluated on distinct
nonzero model nodes. It is impossible for this actual operator, after
the same specified clock shift, to map both generators of the stipulated
affine line back to that affine line if the profile has one missing
simple model site and at least three distinct model sites of nonzero
support. The abstract rank-one commutator forces the weighted read and
slope to vanish, giving a nonzero eigenline. The actual zero-read theorem
then forces a monomial, which cannot vanish at the missing nonzero
clock. No additional physical chronology or RK stage exclusion is
claimed.

Compile the local dependencies, then the two files in source order.
Lean 4.36.0 checked both warning-free, in 1.053 s and 0.881 s.
The fresh theorem audit uses only propext, Classical.choice, Quot.sound.
