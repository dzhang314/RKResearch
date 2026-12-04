# The whole diagonal fibre: determinant transport and the first guarded division

A nonzero modular value at a sample root does not establish nonvanishing for every physical diagonal. This packet instead works in the full quotient of the polynomial ring over the 1,009-element field by the reduced diagonal polynomial. It may have zero divisors. Only a **unit** in this full quotient certifies nonvanishing at every characteristic-zero physical root, under the degree and leading-coefficient conditions recorded in Lean.

A physical value and its represented quotient value are related by a common fraction of two integer polynomials, with a denominator that is a unit throughout the quotient. These pairs form a subring of the product. Hence polynomial expressions, finite sums and finite determinants preserve the relation. In particular the original local matrix of commutator columns and squared defect is a polynomial expression over any commutative ring, and its determinant is represented whenever its diagonal, clocks, and strict entries are represented. There is no homomorphism from the physical field to a finite field in this argument.

An individual division requires two separate checked integer polynomial identities: a witness for an inverse of the modular denominator, and a cross-product test for the claimed modular output. These identities are checked by Lean's kernel after exact integer packing, before being evaluated in the quotient. The characteristic-zero field value and the quotient value are never equated.

## Two certified opposite-ratio values

For each of the two singly vertical branches the earlier native ratio theorem identifies the physical opposite opening ratio with the negative intercept over the slope. The present two concrete certificates verify its normalized residue at every point of the respective full diagonal fibre (degrees 96 and 84). Each contains both the slope inverse and the output cross-product certificate.

The square determinant transport is general. **Its concrete inputs have not all been supplied yet**: these two certificates cover the opposite ratio, not all the pencil entries, abscissae or strict-matrix coefficients. Thus the field-level nonvanishing of the determinant in the preceding packet, and the corresponding chart exclusion, are not conclusions of this packet. There is no new global stage-count bound.

With Python and python-flint installed:
```sh
python3 -B reproduce.py | diff -u ratio-exact.txt -
```
