# Exact two-resultant support and clock-fibre coverage

The earlier pointwise arithmetic programme is strengthened by a complete finite algebraic implication for the two deflated polynomials D3 and D2, with numerical arithmetic independently replayed below. This does not establish the physical or native Lean linkage of D3/D2 to the original tableau.

The exact Taylor-ring resultant algorithm restores leading-coefficient powers, verifies each unit inverse and Euclidean quotient identity, and compares nine direct padded Sylvester determinants. Degrees 14,026 and 16,252 are below the proven caps 15,780 and 18,246. Their powers of g are 1,410 and 1,674. The exact extended gcd and root-factor decomposition after removing those powers give a squarefree support of degree 489. All factors are contained in the earlier larger support, with no extra roots. The leading coefficient of S has an exact inverse on this support. All 35 clock-fibre gcds are then verified by Bézout and full division identities: 258 regular base degrees, 222 singular ones and nine vertical ones. All 328 previously enumerated regular base degrees also pass the ordinary three-row determinant check.

The exact characteristic-zero vertical guard replay proves the common V³(V−1)²(V−2) factor of all twelve raw row entries by coefficientwise vanishing at the three vertical centres. In the physical field the original nonzero guard allows cancellation before residue reduction. In particular the 87 complementary vertical roots from the larger support do not need separate determinant tests once this linkage is formalized.

Run `bash replay-support.sh | diff -u support.expected.txt -` from this directory. The checker regenerates the needed coefficient tapes in a temporary directory, verifies their exact hashes, and removes them on exit. The repository stores only the source and deterministic status hashes, not repeated dense bivariate or resultant tables.

The remaining work is native proof of the physical row, polynomial and residue transformations, the finite support identity, and the final punctured vertical and gamma-small transports. Neither the unrestricted SDIRK8 lower bound nor the stronger native theorem is claimed here.

The supplementary infinity-chart checker explicitly verifies a unit determinant for all ten rejected charts, including limiting T at degree 42. This avoids relying on irreducibility or treating nonzero elements of a coefficient quotient as automatically invertible. Its receipt is c3df193e308d6b9f1ec9d32cfc501eba228e99fe53cfaeaaa28b715211c007c3.
