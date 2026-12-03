# The genuine inverse of the anchored scalar model integral

On \(n+1\) prescribed nonzero pairwise distinct model clocks,
a polynomial of degree at most \(n+1\) is uniquely determined by its
values on these clocks and its value at zero, over any field.
In characteristic zero the true scalar integral, which first
interpolates the degree-\((n+1)\) singly anchored input, is a left
inverse of the differentiator obtained by first fitting the doubly
anchored model. In particular that exact sampled differentiator is
injective. The clock list is a scalar model, not a physical RK tableau.

Compile the local dependency first, then the two files in source
order on Lean 4.36.0. The source and fresh importer passed cleanly
in 1.794 s and 1.094 s. The audited uniqueness, left-inverse, and
injectivity endpoints use only propext, Classical.choice, Quot.sound.
