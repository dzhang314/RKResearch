# Raw protected reciprocal support with a separately supplied diagonal

Let \(A\) be any strict advance matrix of the indicated finite
width; let \(y\) be an **independently supplied** clock diagonal.
This is the data of a physical slice of a paid quotient, not an
assumption about row sums or ordinary rooted order of that slice.

The native module proves the first coefficient of
\(D=AY-YA-A^2\) at every paid cyclic cut, and the exact
adjacent-clock equation from a paid one-clock trace. For a
top-visible length-\(L\) suffix it also proves that
\[
 D A^{i-1}v - (y_{i-1}-y_i)
       (A^iv-aA^{i+1}v+r_2A^{i+2}v+r_3A^{i+3}v)
\]
is zero on all physical ordinals below \(i+4\), provided the
three indicated actual commutator tap tests are zero and
\(i+k+3=L\). Three successive one-dimensional causal
promotions use the same nonzero top tap; no pivot on the
clock gap, penultimate tap, or any individual weight is
needed. The terminal-supported residual at \(L=5,i=1\) is
not set to zero: its h-test is a separate terminal-silence
step. The source does not claim the true original grade
joins for the three commutator reads; those are separate.

## Replay

Direct public imports: `RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock`
and `RKCert.ReviewedNative.ERK11BudgetFiveNativeCut`. With their
pinned artifacts on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12RawProtectedCyclicCut.olean ERK12RawProtectedCyclicCut.lean

Verified in 5.955 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One adjacent theorem
has a harmless unused section-instance lint. The three public
endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
