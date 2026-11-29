# Native literal reverse prefix and physical-copy scalar budgets

The first six literal reversed rows of the exact real DIRK13
construction are now bound to the Lean matrix API. The module
[`DIRK13HermiteReversePrefix.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermiteReversePrefix.lean)
checks lower-triangular shape and all nine actual reads for the
specified six-by-six coefficients. The top three quadratic residuals
are discharged by the single selected real `zHead` polynomial. The
same module gives an unconditional explicit smaller real `zHead`
root with a tight rational bracket, and proves the next nested
`vHead` real radical, its quadratic equation and a strict bracket
`1.21194076 < vHead < 1.21194080`. The latter is an ingress to the
fifth proper clock; the exact bridge from that quadratic to the
seventh physical row is not being claimed here.

To regenerate the literal source, run `python3 -B
generate_native_prefix.py` with SymPy from this directory and compare
stdout to the Lean file. The generator checks the rational residual
multipliers and reads the exact data of the already established
mathematical construction. It is not invoked by Lean; the kernel
verifies the literal matrix equalities, arithmetic and real bounds.

[`DIRK13HermitePolynomial.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermitePolynomial.lean)
proves the other needed coefficient-independent ingress. A real
polynomial vanishing at the three *actual old copy clocks* is the
cubic copy hull times a polynomial of the appropriate smaller
degree. `CopyPay.kill` proves all four changing scalar probe budgets
from the local zero-pooled G and the seven signed B-moments of H.
`scalarPrimitiveIBP` proves the degree-five decoder's reflected
integration-by-parts law on the full physical array from genuine
quadrature through degree twelve. The copy algebra assumes no
positivity of any output weight or distinctness of the new clocks.

These kernels build on [the native folded order theorem](NATIVE-FOLD.md),
but do not yet bind its complete physical data or two-variable real
root. The separately established exact real mathematical tableau
and all-tree proof are unchanged.

Pinned Lean and Mathlib are the same 4.36.0 releases as the native
fold. See `native-ingress-replay.txt` for the checked axiom report.
