# Rational local rank jets for the paid zero-affine projection at 47

**Scope.** Keep the characteristic-zero guards of the [paid zero-affine projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart) in the regular nineteen-stage \(F\) chart. Among the joint affine residue pairs with both coordinates in \(\mathbb F_{47}\), six smooth rank-zero pairs have uniquely determined first \(47\)-adic digits. In each the rescaled matrix is still zero at those digits. This is a finite restriction, not a tableau exclusion. The other rational pairs and points of higher residue degree are not excluded. No change to the unrestricted real ERK12 interval, **19–20**. Written valuation argument with exact arithmetic replay, not native Lean.

## 1. Integer normalization and its limits

Use the primitive integer \(F\) and the common-factor-reduced \(4\times3\) polynomial matrix from the parent. Give **all twelve entries together** one primitive integer scalar normalization, and call the result \(M\). This does not change its characteristic-zero rank. The parent earns rank **exactly two**, not by choosing a surviving minor: on a genuine zero-affine solution the unprojected multiplication by \(L\) is invertible in the fixed quintic algebra, and projection can lose at most one of three independent input directions. The zero-affine quadratic kernel gives the reverse inequality.

The replay checks that each row, column and maximal minor of this same integer matrix has a coefficient that is a unit at 47 and at 101. It also flattens the four rows as vectors of polynomial coefficients and checks independence at each prime. This rules out a global saturation obtained only from constant row combinations: after dividing a coefficient vector by a scalar of minimal valuation, a nonzero reduced combination of the coefficient rows is still nonzero. In particular one cannot manufacture an additional integral polynomial row by taking a constant combination with some nonintegral coefficient. The claim is only about polynomial coefficients globally. At a particular solution place, a rational combination can have an integral value after genuine vanishing or cancellation; its denominator and the claimed integral value must be proved there. No such local division is assumed here.

## 2. Use the first nonvanishing minor before passing to digits

The parent proves \(t\) integral at every place over 47 by its exact top resultant degree and unit leader. Where the *evaluated* \(r\)-leader of \(F\) is a unit, the true \(r\) is integral as well. Consider a place with a rational pair of residues \(t_0,r_0\), represented by integers in \([0,46]\). The replay enumerates \(F=0\) and the four primitive maximal minors modulo 47 at all such affine pairs; it reports leader drops separately. In every remaining rational pair the actual reduction of \(M\) is zero, not just rank at most one. No rank-zero premise is made for residue pairs over extension fields.

At a smooth residue choose the free coordinate so the other partial derivative of \(F\) is a unit; write the differences from the chosen integer representatives as \(\delta,\epsilon\), with \(\delta\) the free coordinate. For example if \(F_r\) is a unit, the tangent matrix is
\[
 D \coloneqq M_t(t_0,r_0)-\frac{F_t(t_0,r_0)}{F_r(t_0,r_0)}M_r(t_0,r_0)
                   \pmod{47}.
\]
Suppose this has rank three. Normalize the valuation by \(v(47)=1\), also in ramified extensions. If the minimum of the difference valuations were less than 1, the Taylor expansion of \(F=0\) would force that minimum to equal \(v(\delta)>0\): the unit partial makes an isolated leading \(\epsilon\)-term impossible. Both the constant term of \(F\) and terms of degree at least two have larger valuation. Consequently \(\epsilon/\delta\) reduces to the negative tangent slope \( -F_t/F_r\) (or the interchanged slope). The constant terms of \(M\) are divisible by 47, so \(M/\delta\) reduces to \(D\). Choose a \(3\times3\) minor of \(D\) that is nonzero. The corresponding actual minor of \(M\) has valuation exactly \(3v(\delta)\), contradicting its vanishing. Thus both differences are divisible by 47 in the valuation ring; the argument does not require an unramified extension.

All six rank-three tangents in the census use \(t\) as the free coordinate. Write \(\xi=(t-t_0)/47,\ \zeta=(r-r_0)/47\). Reducing \(F/47\) gives
\[
 \overline\zeta=-\frac{\overline{F(t_0,r_0)/47}
                              +\overline{F_t}\,\overline\xi}{\overline{F_r}} .
\]
The reduced matrix \(M/47\) is affine in \(\overline\xi\) after this substitution. Take the monic gcd of its four maximal minors. This tests possible roots in any residue extension, not only rational lifts. In each of the six pairs the gcd is the cube of the linear polynomial for the listed value. Direct integer evaluation modulo \(47^2\) at the resulting representatives also makes \(F\) and **all twelve entries** of \(M\) zero. Thus dividing by 47 gives no rank-two unit kernel at these first digits; further work is required.

| \((t_0,r_0)\) | \(\overline\xi\) | \(\overline\zeta\) |
|---|---:|---:|
| \((3,2)\) | 12 | 0 |
| \((9,23)\) | 14 | 36 |
| \((36,42)\) | 3 | 25 |
| \((37,15)\) | 42 | 46 |
| \((37,18)\) | 8 | 25 |
| \((41,43)\) | 14 | 1 |

There are 32 affine rational pairs in the joint census: nine evaluated-\(r\)-leader drops, fourteen singular \(F\) points, three smooth points whose tangent matrix is zero, and the six pairs in the table. The nine entries at leader-drop \(t_0\)'s count only pairs with an *affine rational* \(r_0\); they make no statement about nonintegral \(r\). None of the 32 pairs is excluded here, and neither a zero residue matrix nor a repeated gcd factor alone asserts an exact common zero.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
