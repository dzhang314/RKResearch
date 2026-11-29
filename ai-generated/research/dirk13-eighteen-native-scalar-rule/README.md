# Actual native real scalar rule for the eighteen-stage DIRK13 construction

The theorem `RKResearch.Certified.Graded.DIRK13Density.exists_actual_scalar_rule`
recovers the actual scalar data of the
[eighteen-stage real DIRK13 construction](../dirk13-eighteen-repeated-pair-real/README.md),
under **no mathematical assumptions**. It provides the selected
real parameters and all four roots of their literal quartic density
in separate intervals contained in (0,1). The twelve nodes are
0, 1, the six prescribed reflected abscissae, and these four roots.
They are distinct. Their actual signed Lagrange cardinal weights
integrate every polynomial of degree at most 12 exactly. With these
same literal weights and nodes the normalized next bush satisfies
`14 Q((1−X)^13) < 1`. No order-fourteen moment is assumed.

The first-passage logic is not needed for this scalar upper proof.
It starts from the
[selected real common root](../dirk13-eighteen-native-selected-root/README.md)
and the
[exact degree-six density and cardinal-hull lemmas](../dirk13-eighteen-native-density-moments/README.md).
There are 306 additional outward rational range records; each
new operation is checked and interpreted in the reals. The
actual density coefficient and fence bindings, the six live
clock separations, the positive leading coefficient, and the
strict next-bush sign all follow from these records. The sign
uses the exact Jacobi-seven quotient, not differences of nearly
equal floating approximations or intervals at the unknown roots.

Two strict opposite-sign endpoint values give a real polynomial
root in each open bracket by the intermediate value theorem.
The brackets are disjoint. The quartic leading coefficient
matches its four-factor polynomial; a lower-degree difference
with four distinct roots vanishes. The twelve-node monic hull
therefore has the known density factor without assumption.
The final theorem then applies the exact polynomial moment
and strict-defect identities to the original cardinal weights.

This packet is a scalar quadrature theorem. Individual nonzero
weight/restore and physical late-row solve guards, thirteen
physical weights after splitting the repeated label, and the
native eighteen-stage matrix/ordinary rooted order theorem are
still separate. The published mathematical construction is not
changed.

## Replay

Use the pinned Lean/Mathlib roots and `LEAN_PATH` of the
[selected-root replay](../dirk13-eighteen-native-selected-root/README.md).
From here:

```sh
python3 -B build.py /tmp/dirk13-actual-scalar-build --lean /path/to/lean
```

Pass `--density-cache /path/to/checked/olean` to reuse the already
checked selected-root and density modules in one directory. All
sixteen generated source files were byte-compared against the
verified pinned run. See [native-replay.txt](native-replay.txt)
and [generated-source.sha256](generated-source.sha256).
