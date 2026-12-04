# A nine-edge original tableau cannot have a vertical end

Fix a lower-triangular order-eight Runge–Kutta tableau over a characteristic-zero field, with at most ten stages and common nonzero diagonal. Assume a path of nine strict edges ends at an individually nonzero output weight; it visits all ten stages. At either end of that path the respective opening increment cannot equal the common diagonal or twice the diagonal. The terminal direction uses the signed reverse normalization, not an assumption of positive weights.

The earlier order-conditions theorem forces the determinant of the actual five-by-five commutator-and-squared-defect matrix to be zero. Conversely, in each of the two possible singly vertical fibres, all 25 original coefficients of the normalized strict block and its abscissae have common rational polynomial representatives with denominators that are invertible throughout the appropriate finite quotient. The new certificate constructs an explicit five-by-five **right inverse** of the commutator-and-defect matrix in that quotient. Each entry and each of the 25 products giving the identity is reduced modulo the whole degree-96 or degree-84 diagonal polynomial over the field with 1009 elements.

The determinant is a unit because determinants multiply. Its representation and the leading-coefficient transfer force the actual determinant to be nonzero at every characteristic-zero diagonal root, contradicting the order conditions. This step requires neither a homomorphism from the coefficient field to a finite field nor irreducibility of the reduced polynomial. The native proof does not rely on the old cofactor convention; separate arithmetic verifies that multiplying this determinant by the archived unit denominator gives four times the protected numerator 19 (the defect vector used by that archive was half the present one).

This native theorem treats the nine-edge case in which an opening equals the diagonal or twice the diagonal. It does not exclude a chain with two other openings or treat shorter chains. The [published depth classification](../sdirk-eight-width-ten-full-active-chain/README.md) excludes shorter chains by a written proof with exact arithmetic. The [full written lower bound](../sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md), together with the [Lean-verified eleven-stage real tableau](../../lean/evidence/reviewed-native-sdirk118-witness-20261125/README.md), already gives a real minimum of **11**. What remains incomplete is the end-to-end Lean proof of that lower bound.

With Python and python-flint:
```sh
python3 -B reproduce.py | diff -u inverse-exact.txt -
```
