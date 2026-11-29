# Native actual fourth ordinary column and sparse ghost completion

A polynomial extension of the five square weighted solves applies
them to the ordinary quartic X S. The error coefficient has degree
at most two. Its values at the first three ordinary nodes identify
it with the actual quadratic K0. The fourth ordinary site then
forces the exact zero diagonal, and the first two ghost rows get
their normalized stage-4 contributions from K0.

The remaining reverse V columns are supplied by 1-, 2-, and 3-tap
Vandermonde solves. The two short compatibility rules are abstract
here, to be paid by the already checked literal first/second
surplus markers. A last-row completion prescribes exactly the
five ghost column sums without changing a weighted moment or a
pre-origin V moment. The final physical guard and concrete scalar
mass distribution are separate from this packet.

Checked on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib 4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Build DIRK11ReverseFourthColumn then DIRK11ReverseGhostProducer
after DIRK11ReverseWeightedProducer.
