# Actual two-donor calibration of the zero affine branch

On a strict six-position linear slice, the silent true last
\(Y,h\) entries and the nonzero protected penultimate \(h\)
make a vanishing affine \(h\)-advance force zero tap from the
first reverse donor to the second. At the latter, the literal
first \(bY\) row then gives \(G=h+bY^2=0\). Because its h is
active, its numerical clock is nonzero. Reading the next
\(bY^2\) row at this genuine position calibrates the affine
residual \(P\) to its clock there; the protected penultimate
pays the other distinct read. Thus \(P=X\). The transported
degree-two correction \(D\) also vanishes at the second donor.

The source explicitly assumes the exact paired row equations,
not ordinary order on the slice. This calibration is separate
from the global original-pivot contradiction, which uses the
full original reverse support, not just these retained positions.
The finite donor theorem retains the characteristic-zero
instance inherited from its strict transpose-ordinal support lemma.

## Replay

Direct public imports: `ERK12RawNewtonNoLoss` and
`ERK12OriginalAffineZeroExit`. With pinned deps:

    lean -j1 -M2200 -o ERK12RawAffineZeroCalibration.olean ERK12RawAffineZeroCalibration.lean

Verified without diagnostics in 1.819 seconds on exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both endpoints
use only `propext`, `Classical.choice` and `Quot.sound`.
