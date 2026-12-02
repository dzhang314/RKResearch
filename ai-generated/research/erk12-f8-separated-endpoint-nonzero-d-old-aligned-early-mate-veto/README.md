# An early Euler mate after two nonunit clocks cannot transmit in the old-aligned chart

Retain the actual one-old separated F8 topology, with
a nonzero constant scalar quadratic cofactor
\(\gamma d=\delta\), live distinct scalar labels, no
pure old direction through quartic, and a genuine
separate reverse origin later than two nonzero,
nonunit scalar clocks \(s,t\). Suppose a literal
scalar \(Y=1\) comes **after those two and before
the next nonunit scalar and the actual reverse
origin**. Here \(Y=1\) is the same local clock as
old Euler. Then that proposed early mate must be
an actual duplicate of old Euler, not a new donor.

This is the previously missing same-clock case in the
[third-nonunit regular veto](../erk12-f8-separated-endpoint-nonzero-d-old-aligned-third-veto).
No fifth cutoff or assumed rank of a same-clock
difference is used. It covers signed and exterior
clock choices under the stated one-old old-alignment
hypotheses, but is not an unrestricted width-twenty
statement.

## Both true reads at the literal old clock

The earlier regular proof earns the original second
bare ratio and its nonzero divisors, and computes the
actual \(d=Y(a+bY+cY^2)\) interpolation on the genuine
nonzero donors \(1,s,t\) (with true old-origin zero).
If \(c=0\), the actual inverse or inverse-square
quadrature contradiction already applies, including
a later scalar of clock \(1\); no \(c\)-division
is needed on that excluded branch.

Assume \(c\ne0\). Then actual \(Y,Y^2,d\) on \(1,s,t\)
are independent. Use the two actual quadratically
scaled pure primitives from the regular proof:
\(G\) for \(\mathcal LY^3-Y^4/4\) after subtracting
paid affine corrections, and \(L\) for the true
\(\mathcal L(Yd)\) after its corresponding corrections.
They depend only on the actual earlier donors
\(1,s,t\) and old origin. These are exactly the
donors of the prospective early mate, because the
separate active zero has not yet occurred.

At the actual mate, with local clock \(1\), the
quadratic cofactor target is the proved old
evaluation. Thus its live ratio \(\gamma_m\)
and the virtual old ratio \(\gamma_{\rm old}=-2\delta\)
must obey
\[
  (\gamma_m-\gamma_{\rm old})G(1)=0,\qquad
  (\gamma_m-\gamma_{\rm old})L(1)=0 .
\]
The identity at old Euler is valid because its
only original donor is old origin, where all the
reconstructed inputs vanish. No true old cofactor
of the optional fifth contact direction is assigned.

## The simultaneous original zero does not occur

The exact \(t\)-resultant of the normalized original
numerators of \(G(1),L(1)\) is
\[
  -3\delta(2\delta+s^2)^2(s-1)
            (2\delta+2s^2-s)(2\delta+3s^2-2s).
\]
For a genuine simultaneous zero all factors
except the last two are live: \(\delta\ne0\),
\(s\ne1\), and the nonzero true \(c\) already gives
\(2\delta+s^2\ne0\).
Thus either \(\delta=s(1-2s)/2\) or
\(\delta=s(2-3s)/2\).
At these original specializations the exact
\(G(1),L(1)\) values are respectively
\[
  \big((4s-1)(t-1)/12,\; -(2s-1)(t-1)/6\big),\qquad
  \big(-(2s-1)/12,\; (3s-2)/12\big).
\]
No pair can vanish simultaneously with \(t\ne1\).
These direct specializations use only the already
live first-two-stage and \(c\) guards, so they
are not a projected generic-root assumption.

Therefore \(\gamma_m=\gamma_{\rm old}\).
At the actual mate the three true lower reads
\(\mathcal LY,\mathcal LY^2,\mathcal Ld\) are then
zero. The genuine three-donor independence forces
its taps to all nonzero histories \(1,s,t\) to be
zero. After aggregating true identical old-origin
copies, only old origin remains, with coefficient
one by the actual row sum \(Y=1\).
This is precisely the original old Euler receiving
profile. The early mate supplies no new scalar
history; later readers can aggregate it without
changing any original input.

Thus the same-clock factor is a real copy, not a
transmitting escape, in this stated chronology.
There is still no upper bound improvement.

## Replay

Requires Python 3 and SymPy.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
