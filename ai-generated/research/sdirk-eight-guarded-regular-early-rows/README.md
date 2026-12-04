# The first four physical strict rows on the two singly vertical diagonal fibres

For a lower-triangular order-eight Runge–Kutta tableau over a characteristic-zero field, with at most ten stages, common nonzero diagonal, and a strict nine-edge path to a nonzero output weight, the earlier matrix reconstruction applies when one of the two end openings equals the common diagonal or twice the diagonal. This packet represents the first four rows of the *actual* ordinary (or signed reverse) normalized matrix in the finite diagonal algebra. All four orientations are covered.

The first four rows have six potentially nonzero entries. The consecutive opening determines the second row. The third row is obtained by solving once for its last tap and subtracting from its row sum. The fourth row requires two cofactors of a two-by-two linear system and its row sum. The Lean checks verify twelve successive polynomial evaluations or divisions per fibre; each division includes both the denominator's inverse and the output's cross-product. The two full quotients modulo 1009 have degrees 96 and 84. A represented field entry and finite-ring entry are a common integer-polynomial fraction at the diagonal; there is no specialization map from a characteristic-zero field to a finite field.

The 4-by-5 block includes the structural upper zeros. No sign assumption or separately assumed nonzero cofactor has been imposed. A second exact calculation compares every entry against the independent normalized-matrix model on the two complete fibres. This does not identify the fifth row with its modular residues, establish the square determinant's nonvanishing on the physical tableau, or alter the unrestricted 10–11 stage interval.

With Python and python-flint:
```sh
python3 -B reproduce.py | diff -u rows-exact.txt -
```
