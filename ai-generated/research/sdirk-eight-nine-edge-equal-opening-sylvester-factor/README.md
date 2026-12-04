# Why the equal-opening carrier appears twice

**Status.** The following polynomial identities were checked exactly over ℤ; the two Lean drafts have not yet run in the compiler. No stage count is changed here.

Write the fourth-abscissa bilinear form with coefficients (constant, forward, reverse, product). Under equal opening ratios the strict row has coefficients (a,b,b,c). Write the marked clock row as (A,P,Q,C). The mass row is its sum with its reflection: (2A,P+Q,P+Q,2C). Put Δ=P−Q and use the original column order for the three-by-four complementary minors. Their values are exactly

    M₀ = Δ (2bA−a(P+Q))
    M₁ = Δ (aC−cA)
    M₂ = Δ (aC−cA)
    M₃ = Δ (c(P+Q)−2bC).

This immediately explains the square in the original Segre compatibility equation M₀M₃−M₁M₂=0: each minor contains Δ once. What remains, up to sign, is exactly the fixed (2,2) Sylvester determinant of the two quadratics obtained by setting the fourth abscissae equal. Those quadratics have ascending coefficients (a,2b,c) and (A,P+Q,C). Explicitly their determinant is

    (aC−cA)² − (c(P+Q)−2bC)(2bA−a(P+Q)).

These identities hold even on rank-loss loci, do not divide by any coefficient, and apply over every commutative ring, including characteristic two. The packet checks the free seven-variable identities and the 24 signed terms of the Sylvester determinant before substituting the physical coefficient expressions.

For the actual integral rows, Δ = −112 m D, with m=g²u³(u−1)²(u−2) and D the primitive (7,6) carrier. Let S denote the original primitive symmetric clock tensor restricted to equal openings. Independently using every one of its 19 native layers, exact division gives S=D²E, with E primitive of bidegree (28,24), and gcd(D,E)=1. The quadratic resultant above is −802816 m⁴ E. The scale factors multiply as 112²·802816=10070523904, recovering the independently published integral normalization. The primitive (7,6) and (28,24) factors were already known; what is established here is their short cofactor/Sylvester explanation.

Under the physical nonzero multiplier assumptions from the reflection note, D=0 is equivalent to the signed marked clock bilinear form being fixed by reflection. The difference of the two fourth abscissae then disappears from the antisymmetric equation; those abscissae have not been proved equal on this component. On D≠0 the physical clocks do reflect, and their common fourth coordinate is a root of the two displayed quadratics. If their leading-coefficient minor vanishes, no rational formula for that coordinate is being assumed. Neither branch is excluded by these statements.

To replay, run structure.py with RK_REFLECTION_EXACT pointing to the independently sealed reflection.py, and RK_NATIVE_DIR pointing to ai-generated/lean/RKCert/ReviewedNative. Compare the complete stdout to exact.txt.
