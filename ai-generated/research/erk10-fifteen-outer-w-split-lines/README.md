# Varying the center on nine deliberate split directions

The [degree-three quotient](../erk10-fifteen-outer-isogeny/README.md)
reduces matching the inherited cancellation host to
\(\lambda_m=\lambda_\star\). This follow-up deliberately
splits \(W=W_f\): choose one of
\[
 z=0,\quad 1,\quad c,\quad 1-c,\quad c/(1+c),\quad
       2c/3,\quad c/2,\quad 1/2,\quad 2c ,
\]
and set \(f=W_0(z)/(W_0(z)-W_1(z))\).
The other root of the quadratic direction is then rational
where its nonzero leading coefficient and split guard hold.
Thus these are genuinely whole rational sections with
varying \(c\), not sample searches at bounded denominators.

Write the discriminant quartic as
\(A\lambda^4+B\lambda^3+C\lambda^2+D\lambda+E\), with
\(A\ne0\). At the reciprocal infinity its normalized branch
has Taylor coefficients \(1,B/(2A),(4AC-B^2)/(8A^2)\).
Put \(S=4AC-B^2\). Subtracting the square of this second-order
osculating polynomial and taking the fourth intersection gives
\[
 \lambda_2=\frac{S^2-64A^3 E}{8A(8A^2 D-BS)}.
\]
Indeed the residual in the reciprocal variable \(s=1/\lambda\)
is \(s^3\) times a linear polynomial; on the elliptic curve
the remaining intersection is twice the opposite infinity
from the \(+\) origin. For the latter assertion, the two
reciprocal finite points with \(s=0\) are the origin and its
opposite, and the divisor of \(s\) ties their sum to the two
points at \(s=\infty\). The squared-curve subtraction
therefore trades three zeros at the origin for one point
representing twice the opposite point. The direct formula
also agrees with the exact elliptic doubling implementation.

For each of the nine sections the primitive numerator of
\(\lambda_2-\lambda_\star\) has no rational zero at a
permitted finite value of the parameters. The only formal
zeros are \(c=0\) (an excluded opening guard) and
\(c=1/2\) or \(c=3/7\) on indicated lines where the
reduced \(f(c)\) has a genuine pole. The replay checks
each candidate's numerator and denominator; it does not
reject a specialized cancellable pole. The \(z=0\) line
also has no rational zero for \(m=3\); those full
variable-center numerators have degrees 96 and 168.
This does not exhaust arbitrary rational direction roots
\(z\), group-law multiples, other elliptic points, or other
boundary cancellation mechanisms.

## Replay

Run the script in this directory with the fixed-q spectrum,
non-origin inverse, and new quotient **file** as arguments,
then optional lines after the maximum group multiple.

    python3 -B variable-W-lines.py ../erk10-fifteen-split-fixed-q-spectrum ../erk10-fifteen-nonorigin-inverse ../erk10-fifteen-outer-isogeny/quotient-section.py 2
    python3 -B variable-W-lines.py ../erk10-fifteen-split-fixed-q-spectrum ../erk10-fifteen-nonorigin-inverse ../erk10-fifteen-outer-isogeny/quotient-section.py 3 0
    sha256sum -c sources.sha256

This exact arithmetic supplement has no separate native
endorsement; the fixed-center factors and residue witnesses
are checked in the preceding Lean packet.
