# Literal paid words and the actual sharp projected grade-six bank

On the true last-six raw projection \(\pi\), the operator
\(A'=\pi A\pi\) is strictly causal in the original physical order.
For an actual strict eighteen-row `HasOrder 12` tableau with
\(f_6=7\), either the no-living-spill guard or injectivity of the
living clocks gives exact intertwining of every finite paid linear
word in \(A\) and diagonal \(Y\). The numerical support is still
viewed in the original coordinate type. In particular, an
original constant is transported as \(\pi\mathbf 1\), not as
an assumed new tableau constant.

Independently of those two optional stability guards, on the
image of \(\pi\) the exact image of original \(E_6\) is the
annihilator of all four original \(hY^k\) marks (\(0\leq k<4\)).
A test outside the image is not asserted. Preservation of
the genuine signed \(h\)-moments, not a new reverse order
assumption, identifies this image.

The module does not claim general coordinatewise multiplication
of transported vectors or ordinary rooted order after folding.

## Replay

Direct public imports: `ERK12WidthEighteenSharpLatestProjection`
and `ERK12LatestPaidProjection`. With these compiled dependencies
on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12WidthEighteenSharpLatestPaidFold.olean ERK12WidthEighteenSharpLatestPaidFold.lean

Verified without diagnostics in 12.978 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The three public
endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
