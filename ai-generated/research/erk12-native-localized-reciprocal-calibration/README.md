# Exact reciprocal coefficients of the localized five-tap trace

Let the ordinary read \(w\) and the reflected clock \(y\) be
nonzero in characteristic zero. If the actual unary responses
are \(\mu_j=wy^j/j!\) for \(j=2,3,4,5\), the penultimate-to-top
ratio is \(5/y\), and the two actual reciprocal coefficients
are
\[
                 r_2=5/y^2,\qquad r_3=15/y^3.
\]
Both coefficients are genuinely nonzero. The proof is exact
field clearing; the only variable pivots are the explicitly
nonzero \(w,y\). No assertion about an original tableau or
roots of a shortened system is built into this scalar receipt.

## Replay

Direct public import: `ERK12RawProtectedCyclicCut`. Private
field-simp and ring tactics are loaded in the source. Compile
with pinned dependencies on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12LocalizedReciprocalCalibration.olean ERK12LocalizedReciprocalCalibration.lean

Verified in 2.189 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Only harmless
sequencing lints are present. The printed endpoint uses only
`propext`, `Classical.choice` and `Quot.sound`.
