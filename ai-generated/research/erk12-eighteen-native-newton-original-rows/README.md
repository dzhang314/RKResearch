# Original sharp backward polynomial rows for the distinct Newton tail

Under actual strict width-eighteen ordinary `HasOrder 12`
and \(f_6=7\), put \(t=Y_{17}\ne0\). For each \(1\leq j\leq4\)
there is a genuine polynomial \(P\) of degree \(<j\) with
\[
   (j+1)(bY^j)A=bY^{j+1}+hP(Y),\qquad P(t)=t^{j-1}.
\]
The native proof uses the indicated monomial residual credit and
the equality of the actual primitive and pair backward flags.
The displayed formulas are denominator-cleared. Terminal
\(Y=0\) and the true penultimate value \(h_{17}=-b_{17}t^2\)
calibrate the penultimate evaluation.

For each \(0\leq k\leq2\), the literal original row
\((hY^k)A\) equals \(hL(Y)\) for a polynomial \(L\) of
degree \(<k+2\), with \(L(t)=0\). The physical penultimate
root follows from strictness and actual terminal \(h=0\).
The module proves neither nonzero leading coefficients nor
a contradiction for the distinct retained Newton tail.
These equalities concern the original tableau; their transfer
as row identities to a shorter paid coordinate support is
separate, and ordinary order is not transferred.

## Replay

Direct public import: `ERK12WidthEighteenSixSlice`. With pinned deps:

    lean -j1 -M2200 -o ERK12WidthEighteenNewtonOriginalRows.olean ERK12WidthEighteenNewtonOriginalRows.lean

Verified without diagnostics in 3.228 seconds on the exact
Lean 4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Both endpoints print only `propext`, `Classical.choice`
and `Quot.sound`.
