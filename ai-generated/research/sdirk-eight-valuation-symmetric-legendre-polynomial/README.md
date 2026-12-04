# The second symmetric polynomial in the strict SDIRK8 valuation calculation

This is a coefficientwise identity over the integers, not a tableau exclusion or a claim that a valuation argument has been formalized. It identifies the polynomial produced by the Legendre interpolation with the second input of the [six-projective-obstructions certificate](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md).

Let H be the cleared determinant expression from the three forward and three reverse quadratic samples. Both orientations interpolate in the *original* stage clock; the reverse uses the points 1−g, 1−g(1+v), 1−g(1+2v). The compact formula uses the quadratic interpolant multiplied by twice the squared spacing. After inserting the three common-scale-adjusted samples, the twelve coefficients and two physical scale factors match the [original interpolation](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) exactly. The four signed maximal minors use column order xx, xz, zx, zz; reversing the two exterior columns leaves both cofactor products unchanged.

For β(x)=1+2x−x², k(x)=4x−β(x)(2−x), j(x)=4x³−12x²+3x+2 and D(x)=x⁸β(x)⁶k(x)²j(x)², the integral polynomial identity is

    H(g,u,v)=1024 g⁶ (u−v) D(u) D(v) G(g,u+v,uv).

The factor after division is primitive over the integers. It agrees coefficient by coefficient (4,199 terms) with an independent reconstruction by original-clock Lagrange interpolation at seventeen diagonal samples. The symmetric form agrees in every one of its 2,219 nonzero terms with the historical valuation input and reconstructs the unsymmetrized polynomial after substitution. Its three degrees are (16,15,14), and its total degree in its last two variables is 15.

Neither rank three nor a nonzero cofactor is required for the polynomial identity. Deducing the primitive equation from H=0 is a different step: every cancelled factor, in particular u−v, must be nonzero in the original coefficient field. Nothing here asserts that these factors are units after reduction, or that the nine-edge nonexistence proof is complete in Lean.

## Replay

Use Python with python-flint, in a checkout containing the pinned inputs:

    sha256sum -c SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    python3 -B legendre.py | cmp - full-exact.txt
