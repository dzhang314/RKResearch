# The same fifteen-stage ERK10 literal at both 2 and 3

The fixed [dyadic literal](README.md) has an additional embedding of its degree-twelve coefficient field into the 3-adics. This uses the same matrix and weights over the same number field, not a second choice of rational anchors or of the defining polynomials. At the chosen 3-adic place, the outer cubic has simple finite roots reducing to 1 and 2 and one simple reciprocal root reducing to 0. Assign the two finite roots to \(R,g\), respectively. The actual head discriminant over these roots is a 3-adic unit of residue 1, so it has a simple square-root lift. The resulting three literal monic equations define the embedding.

The verified all-tree equalities transfer through this embedding. The normalized eleventh-order bush defect at this place has valuation −5 with unit residue 1, so the method has exact order ten here too. The negative defect valuation rules out integral coefficients at the chosen place. This is separate from the [earlier fifteen-stage 3-adic literal](../erk10-fifteen-q3/README.md), whose generated field and certificate differ.

Since this one point of the defining algebraic system is soluble at both places, the mere local-solubility requirements at 2 and 3 cannot rule out the whole origin-root chart over the rationals. The tableau is not rational and no assertion is made about other primes.

This is exact arithmetic, not a native Lean embedding proof. From this directory, replay with:

    python3 -B embedding-at-3.py literal-q2.json | diff -u embedding-at-3-exact.txt -
