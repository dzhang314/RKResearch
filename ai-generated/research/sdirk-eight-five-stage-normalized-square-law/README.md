# Determinant law on the literal five-stage prefix

Let a characteristic-zero order-eight lower-triangular Runge–Kutta tableau have at most ten stages, a common nonzero diagonal, and an active path of nine strict edges. Consider the leading five stages in path order. Write N for their strict stage matrix and c for their abscissae. The fourth-grade determinant law from the preceding packet holds for the matrix computed **entirely on this five-stage prefix**. In the opposite chronology, when the forward increase is g or 2g, it holds for the same expression with reflected abscissae and signed normalized strict matrix. All five weights inverted there have independently been proved nonzero; weights outside the prefix need not be inverted.

Concretely, form J=N+gI, C=diag(c), and apply CJ−JC−J² to the four columns 1, c, c², N²1. Take (2Jc−c²)² as the fifth column, with powers of vectors entrywise. The resulting five-by-five matrix has determinant zero. In reverse, the entry in position (i,j) of N is the corresponding transposed strict coefficient times the original weight at j divided by the original weight at i. This is a statement about the **original tableau**, not the result of testing candidate matrices.

## Fifth-row identities (separate)

Two exact Cramer formulas now specify the actual moments N²z and N(h²z) at any original site where the opening, spectral, and nonzero-determinant hypotheses hold. Here h is the abscissa minus g, z the unnormalized seed, and N the corresponding strict operator. No inversion of z is required for the formulas. Their proof uses a weighted ordinary stage-order identity and a genuine marked stage identity. A separate division-free Newton interpolation lemma reconstructs an arbitrary four-entry row action from its four scalar measurements; the fourth abscissa need not be distinct from the first three.

The native theorem in this packet does not yet identify all four entries of the original fifth row with the arithmetic reconstruction. Nor does it identify the original determinant with a nonzero projective factor or exclude a width-ten tableau. The real stage-count interval remains 10–11.

## Exact calculation on the archived candidates

`newton.py` compares the four interpolation coefficients and both Cramer moments with the archived reconstructed row over each full modular diagonal algebra, not just a sample of its roots. It performs all six comparisons (two cases, primes 1009, 1013, 1033). This is a consistency check on the reconstructed candidates, not a substitute for the missing native identification.

With Python and python-flint available, run from this directory:
```sh
python3 -B newton.py | diff -u newton-exact.txt -
```
