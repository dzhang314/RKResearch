# Native scalar gates for the true two-ended arithmetic gap proofs

The standalone source `../../lean/RKCert/Research/SDIRKEightAsymmetricArithmeticGaps.lean` uses only Lean's default core, with no Mathlib or repository import. Its ring structure is the standard core `Lean.Grind.CommRing`, and where cancellation is needed the no-zero-divisors hypothesis is passed explicitly. The source was replayed with stock Lean **4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1**, using `lean -j 1` and no external library path. Each of its eleven audited statements reports only `propext`, `Classical.choice`, and `Quot.sound`.

The declarations check:

* The two no-division reflection identities yield the zero product for the residual scale.
* In a domain the scale is \(1\) or \(-1\), or the negated reflected fit follows. The positive and negative coefficient parity gates are cleared by \(2\).
* The product of a quadratic and its reflected polynomial is even, with the displayed three powers; a quadratic with three distinct read arguments and zero evaluations has zero coefficients in any domain. These give the algebra for the even-quartic identity at three distinct squared clocks.
* Equality or opposite sign of the normalized second residuals gives the stated linear factor alternatives or conic. Equality of squares splits into those two cases in a domain.
* The conic chord-line calculation gives the cleared denominator identity and the two rational chart numerators, without assuming positive elements or silently discarding a zero denominator.

The user-facing stage exclusions use these gates within the explicit physical polynomial ingress and independently certified resultants in the accompanying source proofs. Neither the full tableau-to-chart transfer nor the large resultants are claimed to be kernelized by this scalar module.

See the [equal-gap](ARITHMETIC-EQUAL-GAP.md), [signed offset](ARITHMETIC-OFFSET-MATCH.md), [same-second-defect](ARITHMETIC-SECOND-DEFECT-SAME.md), and [opposite-second-defect](ARITHMETIC-SECOND-DEFECT-OPPOSITE.md) exact packets. Generic affine rear arithmetic and the [high/high reflected-star intersection](FRONT-OTHER-LEDGER.md) remain open.
