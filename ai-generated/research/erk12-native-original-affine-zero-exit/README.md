# Literal original strict propagation in the zero affine-pivot branch

For the full original strict transpose \(N=A^\top\), set
\(G=h+bY^2\). Suppose the genuine equations
\[
       3NG=YG,\qquad
       4N(YG)=Y^2G+hD(Y)
\]
hold and the degree-at-most-two correction \(D\) has two
distinct nonzero roots. If \(G\ne0\), the largest actual
physical nonzero \(G\)-coordinate is at clock zero:
its strict reverse advance is zero. At that same position
\(h=G\ne0\) and the advance of \(YG\) is zero, so \(D(0)=0\).
The true three distinct roots force \(D=0\). Then \(YG=0\)
by the original reverse support-ceiling lemma. If \(G=0\)
that conclusion already holds.

The vanishing \(YG=0\) is inconsistent with simultaneously
zero actual \(hY\)-mass and nonzero actual \(bY^3\)-mass.
The original maximal coordinate was not assumed living
or even retained by any paid compression. The paired
row laws and the two nonzero roots are explicit hypotheses
of this generic calculation, not supplied by assumption
about ordinary order of a quotient.

## Replay

Direct public imports: `ERK12OriginalTransposeMaximum` and
reviewed `WeightedClockBand`. With pinned deps:

    lean -j1 -M2200 -o ERK12OriginalAffineZeroExit.olean ERK12OriginalAffineZeroExit.lean

Verified in 4.845 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with only a
harmless sequencing lint. Both endpoints print only
`propext`, `Classical.choice` and `Quot.sound`.
