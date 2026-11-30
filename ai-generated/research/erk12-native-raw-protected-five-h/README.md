# Two true h-reads suffice for the localized reciprocal obstruction

For a top-visible length-five trace on a strict six-slot slice,
suppose the indicated ordinary one-clock and commutator reads
are paid, the \(h\)-row kills the first four cyclic columns
and both specified commutators, and its penultimate coefficient
is nonzero while its terminal coefficient is zero.

The first commutator's reciprocal remainder may be supported
at terminal; the second remainder is even later. Their true
\(h\)-reads nevertheless vanish. The nonzero \(H=hA^4v\)
then gives
\[
        (y_0-y_1)r_3 H=(y_1-y_2)r_2 H=0.
\]
If both \(r_2,r_3\) were nonzero, both adjacent gaps would
vanish. The independently paid one-clock laws would then
force \(5\mu_5=4\mu_5\), contrary to top visibility.
Thus \(r_2=0\) or \(r_3=0\).

No \(hY\) condition is needed for this shorter disjunction.
It is enough for the localized alternative, where the paid
scalar model makes both reciprocal coefficients nonzero.
It is not the general top-visible geometric equality, nor
does it assert that the shortened slice has ordinary rooted order.

## Replay

Direct public import: `ERK12RawProtectedReadBase`. With pinned deps:

    lean -j1 -M2200 -o ERK12RawProtectedFiveHReads.olean ERK12RawProtectedFiveHReads.lean

Verified in 1.434 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One harmless
unused-instance lint. Both printed endpoints use only `propext`,
`Classical.choice` and `Quot.sound`.
