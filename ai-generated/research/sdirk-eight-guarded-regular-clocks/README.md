# Two regular clocks on both singly vertical diagonal fibres

Start with an order-eight lower-triangular tableau over a characteristic-zero field, of width at most ten and common nonzero diagonal. Assume a path of nine strict dependency edges to a nonzero output weight. If one end opening equals the diagonal or twice the diagonal, the opposite end is regular. In the forward orientation the two abscissae below are those of stages four and five; in the reflected orientation they are one minus the abscissae of the corresponding reverse stages (original sites six and five in zero-based indexing).

The original order conditions imply pencil equations for the two regular abscissae. Write the ten relevant pencil coefficients in the order used by `FibreClock.source`; call the resulting array `z`. The fourth abscissa is the solution of
```
(z0 z5 − z1 z3) a = −(z0 z4 − z1 z2).
```
The fifth is the solution of
```
(z0 z7 − z1 z6) x = (z0 z7 − z1 z6) − (z0 z9 − z1 z8).
```
Only eight of the ten original bivariate coefficient polynomials are distinct in each phase. The proofs use literal equality for the duplicated inputs, not a numerical test. They evaluate all eight polynomials at the already certified regular-end opening ratio, then certify the denominator inverse and cross-product in each clock equation.

The modulus is 1009 and the complete diagonal polynomials have degrees 96 and 84. A represented value means a common fraction of integer polynomials in the diagonal, with denominator a unit in the entire finite quotient, not a map from the characteristic-zero field to a finite ring. All four branch orientations are included in `FibreClock.original_guarded_clocks`; the displayed pencil, clock, and frame hypotheses are derived from the original tableau and path. No leading-minor or sign assumption is added.

This proves the modular representations of the regular opening ratio and both abscissae of the actual tableau. It does not yet supply all strict stage coefficients to the commutator-and-defect determinant, prove its nonvanishing on the physical tableau, exclude these branches, or change the global 10–11 stage interval.

With Python and python-flint:
```sh
python3 -B reproduce.py | diff -u clocks-exact.txt -
```
