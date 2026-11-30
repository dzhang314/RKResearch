# Native strict SDIRK7 A/A: literal joint F/H resultant ingress

From the actual spectral state and the checked
[cubic-leader exclusion](../strict-sdirk7-native-aa-q-leader/README.md),
`aa_actual_joint_resultant_of_spectral_read` proves that the true
\(S=u+v\) annihilates the nominal integral polynomial
\(R(S)=\operatorname{Res}_z(F,H)\). The exact coefficient arrays used by
`aaProjectionF` and `aaProjectionH` are transposed into polynomial
columns in \(\mathbb{Z}[S]\). Their evaluation in the original field is
proved by an explicit finite-sum/Horner identity. The fixed Sylvester
matrix has 122 rows; its common-root theorem never expands the concrete
determinant, and needs no leading coefficient to stay nonzero at the
actual point.

`aaJointResultant_degree_le` kernel-checks the nominal degree bound
\(92\cdot9+30\cdot33=1818\). It uses the true per-row bound in the
Leibniz product, not an interpolation or a residue degree assertion.

The exact guard polynomial is
\[
G(S)=S^{40}(S-1)^6(S-3)^{10}(S-4)^5.
\]
`aaJointQuotient` is the literal integral monic quotient \(R/_{m}G\).
`aaJointQuotient_map` proves that this quotient is compatible with any
coefficient reduction: compute the resultant in the residue ring and
then do monic division there. It does **not** use or prove exact
divisibility. The separate `aa_actual_joint_quotient_of_spectral_read`
applies to the actual sum only **after** exact \(G\mid R\) is supplied;
the previously paid actual four-sum exclusion legitimizes cancellation.
A modular degree or multiplicity computation is not substituted for that
exact hypothesis.

## What is still arithmetic

The [complete mathematical receipt](../strict-sdirk7-eight-complete/README.md)
already checks exact \(G\)-divisibility by four rational Hensel jet norms
(ranks 4, 2, 1, 2, at lengths 40, 6, 10, 5). It separately checks the
full degree-1757 residue quotient and the actual geometric pencil rank
in all the joint fibers over \(\mathbf F_{101}\). Those computations
are not natively re-proved here. A compact next step is to bind the four
small exact jet norms rather than reconstruct a high-degree integer
resultant. For the subsequent residue audit, the proof should retain
joint `F,H,Q,P,D` selection and both spacing orientations, and should
transfer a checked unit ideal, not just count rational residue points.

## Replay

With `SDIRKSevenAALeaderActual`, the earlier `SDIRKSevenCoefficientResultant`,
and their dependency libraries on `LEAN_PATH`, run:

```sh
sha256sum -c manifest.sha256
lean -j1 -o /tmp/SDIRKSevenAAJointProjection.olean SDIRKSevenAAJointProjection.lean
```

Verified at Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The module
contains no compiler receipts; every theorem here reports only standard
axioms. Earlier literal Booleans remain explicit in the actual ingress.
