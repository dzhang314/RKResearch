# The symmetric clock equation on the nine-edge chart

For a characteristic-zero field, consider an order-eight lower triangular tableau of width at most ten with common diagonal `g≠0` and nine strict nonzero entries on an increasing path ending at a nonzero output weight. Number the ten stages from zero, and use the forward and reverse ratios `u=(c₁−g)/g` and `v=(1−g−c₈)/g`.

The [native integral-cofactor theorem](../sdirk-eight-nine-edge-integral-clock-cofactor/README.md) gives a vanishing integer cofactor and a nonzero guard
`h=g⁴u³(u−1)²(u−2)v³(v−1)²(v−2)`. The identity checked here is

    integralCofactor(g,u,v) = 10070523904 × h³ × S(g,u+v,uv).

The polynomial on the right is literally the first primitive input used by the [six-projective-obstructions valuation calculation](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md). The checker reads the fifteen native word tables, expands the reflected and unreflected two-by-two matrices, forms the signed maximal minors, and verifies the identity in the integer polynomial ring. Independently it computes the symmetric polynomial again from the valuation calculation's own fourth-clock code and compares every integer coefficient, not just evaluation samples. There are 6,610 nonzero coefficients; the degrees in the diagonal, sum, and product are respectively 42, 18, and 18, and the **total** degree in the sum and product is 18. The coefficient content is one.

For a physical tableau on this chart, both the nonzero integer and the guard can be cancelled **in the original field**, giving `S(g,u+v,uv)=0`. No unequal-ratio, rank, sign, or Legendre hypothesis is needed. This cancellation does not assume the guard or any denominator is a unit after passage to a residue field. In symmetric coordinates the same guard is `g⁴π³(π−σ+1)²(π−2σ+4)`.

**Proof status.** The preceding physical vanishing and guard are Lean theorems. The full tensor identity in this packet is an independently reproducible exact arithmetic result, not yet a Lean theorem. It does not prove the further valuation equations or change the real stage bound.

From this directory in the canonical checkout, with Python and python-flint:

    sha256sum -c INPUT-SHA256SUMS
    python3 -B symmetric.py | cmp - full-exact.txt
