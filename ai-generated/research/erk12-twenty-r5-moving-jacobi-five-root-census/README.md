# Five additional exact moving Jacobi roots and thirty true tail exclusions

This concerns five *specified* positive real meshes of the
[\(F_8/R_5/S_8-1\) three-gate chart](../erk12-twenty-r5-moving-jacobi-depth-four/README.md).
They are different from the already
[certified literal order-eleven root](../erk12-twenty-r5-moving-jacobi-real-eleven/README.md).
We certify the roots of all their actual compatibility
equations, then rule out ordinary order twelve for all
thirty actual continuations of their fixed first four labels.
This is not a complete enumeration of gate roots in the
three-parameter family, nor an unrestricted stage bound.

Each center is a list of ten explicit rational numbers.
The physical root equations are the seven values
\(Q(y_i)=0\) and the three original unnormalized depth-four
compatibility minors. The checker evaluates the complete
ten-dimensional Jacobian outward using the
[exact root arithmetic](../erk12-twenty-r5-moving-jacobi-real-eleven/root_cert.py).
For each center it constructs a rational midpoint
preconditioner and verifies on the radius \(10^{-35}\)
box a derivative contraction norm \(<10^{-10}\) and
center displacement \(<10^{-55}\). These give a unique real
common root there, not just an approximate solution.

All seven physical interior labels are in strict disjoint
subintervals of \((0,1)\). All eight true scalar cardinal
masses exceed \(1/100\). The Jacobi derivatives, first cubic
defect and evaluation, ordered donor pivots, \(J_2(r)\),
the stated old rough-cardinal guard, and the literal
four-row old quadratic frame determinant are all checked
nonzero. Hence the actual depth-four row systems exist,
with the same three late freedoms as in the fixed-fibre
proof. No actual 20-stage literal rooted census is claimed
here for these five meshes.

| Center | First four incoming scalar labels | Genuine old horizons \((\rho,r)\) | Minimum determinant magnitude reported over six tails |
|---|---|---|---|
| 0 | \(7,4,1,6\) | \(5,2\) | \(1.20125\cdot10^{-13}\) |
| 1 | \(6,4,5,7\) | \(5,2\) | \(1.24795\cdot10^{-11}\) |
| 2 | \(7,2,4,3\) | \(6,5\) | \(4.69915\cdot10^{-11}\) |
| 4 | \(5,2,3,7\) | \(6,4\) | \(6.64701\cdot10^{-13}\) |
| 5 | \(6,4,5,1\) | \(5,2\) | \(1.01455\cdot10^{-11}\) |

Labels are the ascending interior roots, not primal
chronology. The zero reverse origin remains physically
first and nontransmitting.

For each of the six tail permutations per root, the
[true depth-five tests](../erk12-twenty-r5-moving-jacobi-six-tail-lock/README.md)
require both \(\mathcal E_h(Y^2\sigma)\) and
\(\mathcal E_h(Y(Y-\rho))\) to vanish on the actual
size-six space \(H\). The second uses the nominal-zero
cubic word \(Ld\), not a fitted extra condition.
At the true last two primal interior clocks \(p,s\)
the test space
\(X(X-1)(X-p)(X-s)\langle1,X\rangle\)
is insensitive to all three free late receiving taps.
An \(H\) of dimension at least three in the true
\(B_5\), with the true \(B_6\) and unary-parent setup
of the family, has a nonzero intersection with that
test space. The two actual covectors must therefore
have zero determinant there.

The exact outward calculation instead proves each of
the **30** determinants has absolute value \(>10^{-13}\).
The table is a decimal summary of those actual checks,
not the data on which the assertions rest. This proves
the claimed scopes even if the forward \(H\) is
changed within the stated rank condition or the remaining
late tap parameters vary.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py

This imports the exact row and interval primitives
from the two preceding checked siblings. The provided
center numerals are inputs to the contraction, not
root or order assertions by themselves.
