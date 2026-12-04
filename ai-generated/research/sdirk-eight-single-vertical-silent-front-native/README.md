# A forward-vertical chart has a detected ordinary defect

Consider a lower-triangular Runge–Kutta tableau of order eight over a characteristic-zero field, with at most ten stages and a common nonzero diagonal g. Suppose its strictly lower-triangular part has a nine-edge path ending at a nonzero output weight. The path visits all ten stages; number them 0 through 9 along the path. If the second stage's abscissa minus g equals g or 2g, not all of the first three output weights vanish. Moreover the pointwise product of the output weights with the stage-order-two defect 2Ac−c² is nonzero.

## Why seven nodes suffice

Suppose those three output weights vanish. The remaining seven physical abscissae are roots of a product of seven affine factors. Order eight integrates that product exactly; at every stage either its value or the output weight is zero, so its integral must vanish. The two central factors use the actual middle cofactors; no division is necessary. The other five factors use the known endpoint abscissae. Multiplying the integral by 840 clears the first eight ordinary moments.

The two central cofactors and the regular fourth abscissa make the cleared integral quadratic in that abscissa. Eliminate it against the affine strict-pencil identity. The resulting integer forms have bidegrees (87,26) and (88,26) in the diagonal and the regular opening ratio. A homogeneous numerator with the 27th power of the verified ratio slope is nonzero on both complete characteristic-zero diagonal loci. The intermediate three tail moments, three quadratic coefficients and final polynomial identity have separate Lean proofs. The last identity is checked on 32 complete integer grid rows in eight blocks. The independently checked normalization is exactly 840 times the squared strict slope times the two ordinary mass cofactors times the original seven-node integral. The protected projective factor is ordinal 20 (zero-based), with no choice of one root from either fibre.

On the two vertical loci the first three original defect values are respectively (g², 2g², 3g²) and (g², g², g²). Together with the preceding quadrature obstruction this proves the claimed weighted defect is nonzero.

This excludes the silent forward-vertical alternative. It does not exclude all tableaux on the forward-vertical locus, settle the opposite orientation, or raise the unrestricted real stage lower bound. The remaining detected case needs separate order conditions.

The forty-five new modules passed on Lean 4.36.0. The ten audited declarations are listed with their exact axiom dependencies in consumer-exact.txt. The source plan, complete original arithmetic, and byte-exact consumer transcript are provided for independent replay.
