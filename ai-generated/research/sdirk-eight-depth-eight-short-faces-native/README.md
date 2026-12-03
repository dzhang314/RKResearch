# The short opening ratio is neither 1 nor 2 at either off-centre placement

**Lean theorem.** Let \(A,b\) have rooted-tree order eight over a characteristic-zero field. Suppose \(A\) is lower triangular with common nonzero diagonal \(g\), there are at most ten stages, and no strict nine-edge path ends at an individually nonzero weight. Then there is an actual eight-edge spine such that, whenever an additional row admits placement 3, the ordinary opening ratio of the spine is neither 1 nor 2. Whenever it admits placement 5, the reflected opening ratio is neither 1 nor 2. Both statements hold if both placements are attained. The theorem is `physical_short_faces` in `SDIRK8ActualShortFaces.lean`.

This specializes the [two genuine homogeneous physical flags](../sdirk-eight-depth-eight-physical-five-flags-native/README.md) to the [original integer witness, commit 089f5998](../sdirk-eight-depth-eight-short-head-direct-trilinears/README.md). The physical proof and the polynomial arithmetic are now connected in the Lean kernel. No central placement, opposite long-end opening, or nine-edge branch is excluded by this result.

## Steps from the physical flags to the contradiction

1. Reverse each of the four terms of the true two-ended clock reading. Reversal preserves the unmarked two-hop and three-hop readings and turns the first local numerator into \(D\) minus the last opposite numerator. Thus either physical orientation supplies \(M=F=H=0\) in the common short/long coordinates. Reversal uses the original signed row; the conversion remains an identity when \(D=0\).
2. For short ratio \(s=1\) or \(2\), the actual one-head reading on each of the six required words has normalization \(80640\) on the physical side and \(g^3\) on the coefficient side. The two measured clocks and the three-hop reading use \(161280\) and \(g^6\). All these identities are proved as polynomial identities before any input-specific division. Each one-sided determinant is trilinear in eight fitted entries of free-ratio degree at most three. Its degree is at most nine, so ten exact original field evaluations identify it with the integer coefficient bank even at degree drops.
3. Multiply the three original integer polynomials by their original \(U,V,W\) and check all twelve coefficients in the opposite ratio. The targets are positive integer multiples of \(g^{30}\) or \(g^{45}\), respectively, with the original integer scales of 709 or 400 bits. Kernel-checked signed integer packing is injective under a checked norm bound, not a modular calculation. Since \(g\ne0\), neither short ratio can occur. The independent coefficient reading and all of the stated bounds are uniform under characteristic-zero field extension.

## Replay

From this packet, with python-flint for deterministic source regeneration:
~~~
python3 -B generate.py --out ../../lean/RKCert/ReviewedNative --check | cmp - generator-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The independent standard-library replay parses the actual Lean integer arrays, integrates the literal rooted-word operations in the ordinary monomial basis, and multiplies every coefficient of the three archived products. The archive and its complete original-field generator can also be replayed independently from the linked parent packet. Physical consequences and numerical point fitting are not assumptions of the endpoint theorem.
