# Native physical rescaling and weighted reverse construction

The thirteen-stage weighted skeleton is constructed by one-, two-,
three-, and four-point Vandermonde solves. The early residuals
calibrate a constant, linear, and quadratic correction. The moment
identity for each of k=0,...,4 uses one polynomial across all rows.
The zeroth solve adds only the X=0 column. The designated a column is
fixed separately and all other nonweighted entries are zero. The
result is lower triangular in reverse indexing.

The physical scale module transports the weighted and signed moment
reads to A=z Nᵀ at clocks U=z X, including the actual antiderivatives
and the single origin exception. This checkpoint supplies no
unweighted reverse ghost correction or complete tableau.

Checked on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib 4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Build DIRK11PhysicalScale then DIRK11ReverseWeightedProducer.
