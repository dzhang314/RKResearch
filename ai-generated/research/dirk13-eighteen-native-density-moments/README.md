# Native real quartic density, cardinal quadrature and order-fourteen bush scalar

This companion starts at the
[actual selected real Jacobi root](../dirk13-eighteen-native-selected-root/README.md).
It recovers the polynomial mass step of the
[eighteen-stage real DIRK13 construction](../dirk13-eighteen-repeated-pair-real/README.md).
There is no numerical quadrature approximation, positivity
assumption on individual weights, or higher rooted identity
among its premises.

1. Use the actual six prescribed abscissae `t_i=sY_i`
   and the original signed weights `ell_i` in the two
   Jacobi equations. The quartic density here is the one
   in the mathematical construction rescaled by `s^4`.
   Its coefficients are defined by the explicitly checked
   five-dimensional inverse of the Beta moment matrix
   with entries `1/[(i+j+2)(i+j+3)]`. This pays all
   polynomial tests through degree four. The exact native
   theorem `actual_density_through_six` brings in the
   two actual Jacobi sums, verifies the degree-five and
   degree-six orthogonality, and pays every polynomial
   test through degree six.
2. If a literal array of twelve *distinct* nodes has
   the correct monic hull
   `Omega = gamma^-1 X(X-1) hull(t) density`,
   the degree-six density test automatically gives
   `integral(Omega)=0`. The Lagrange cardinal weights
   of the twelve nodes therefore integrate every polynomial
   through degree twelve. This is
   `analytic_scalar_from_density`; no quadrature moment
   is assumed. The node factorization remains an explicit
   premise at this stage.
3. The exact normalized reflected order-fourteen bush
   equals
   `14 sum_i ell_i J7(t_i) / (11440 gamma)`.
   This follows from the degree-seven density gap and the
   leading coefficient 11440 of the next integer Jacobi
   polynomial. The formula is independent of which
   brackets are used to isolate the four density roots.
   The accompanying strict sign is not asserted natively
   until the actual density arithmetic and guards are bound.

Thus the remaining upper steps include the actual four real
density-root enclosures and factorization, nonzero coefficient
and physical guard binding, the true restored reverse operator,
and the literal old/new matrix fold. This is not yet a recovered
end-to-end native physical order-thirteen tableau.

## Replay

Use the same pinned Lean/Mathlib and `LEAN_PATH` as in the
[selected-root replay](../dirk13-eighteen-native-selected-root/README.md).
Run:

```sh
python3 -B build.py /tmp/dirk13-density-build --lean /path/to/lean
```

Alternatively pass `--root-cache /path/to/checked/olean` to reuse
a previously checked selected-root build. The new standard axiom
receipts are in [native-replay.txt](native-replay.txt).
