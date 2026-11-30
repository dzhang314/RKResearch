# Every fixed-candidate ninth fails for the delayed-repeat fixture

This is an exact obstruction to the next row of
[one particular earlier-correction 8+12 candidate](../dirk14-null-restore-fourth-delay-eight/README.md),
assuming the nine low reads continue. It does not exclude moving
either fourth-delay head coordinate or any other old-bank branch.

Keep the actual projected old grade-seven subspace
\(U'=\langle(\Phi^2)',(X\Phi^2)',\Phi^2\rangle\),
where \(\Phi=(X-1)(X-X_b)(X-X_*)\) and \(X_*\) is the last
reverse slot. This is the old derivative band under the affine
coordinate change. Its evaluation is zero at \(X_*\), so a
change to that last row has no effect on these three tests.
For actual order fourteen the three high outputs
\(D_6,N^\top(Y^2H),N^\top(Y^3H)\) must each kill \(U'\);
the derivation is the same
[rooted projection](../dirk14-null-restore-projected-ninth/README.md)
using the actual nonzero \(\lambda,C_3\) of the delayed head.

Let \(L_9\) be the hull of the nine non-last proper labels.
At such a label \(t\), the pooled weighted \(H\) coefficient
is \(U/(\Phi(t)L_9'(t))\) for the same nonzero constant \(U\).
The weighted high output after subtracting the local
\(15g/7\) in the first comparison is this coefficient times
its normalized ratio. At the first physical 1 the three
adjusted outputs vanish, so the adjusted ratio of the
repeated label is that of its second physical row. Dividing
the tests by the constant \(U\) leaves the normalized
projection matrix with rows
\[
 \frac{\Phi'(t)}{L_9'(t)},\qquad
 \frac{\Phi(t)+2t\Phi'(t)}{L_9'(t)},\qquad
 \frac{\Phi(t)}{L_9'(t)} .
\]
The six already completed proper ratios are read from
the literal eight rows; the last three ratios are therefore
forced by an invertible \(3\times3\) system, independently of
which eligible label is placed ninth. No weighting operation
through the last coordinate is used.

For each of the three unused labels the unique literal low
nine-column square is invertible. Its three strict high
actual-minus-required residuals (in normalized coordinates)
are approximately:

| Physical reflected label | Scalar \(Y^6\) | Mark \(Y^2h\) | Mark \(Y^3h\) |
| --- | ---: | ---: | ---: |
| 0.062130742 | \(+1.11800\cdot10^{-5}\) | \(-6.18024\cdot10^{-6}\) | \(-7.55785\cdot10^{-6}\) |
| 0.22067832 | \(-1.76526\cdot10^{-4}\) | \(+1.67136\cdot10^{-4}\) | \(+1.86406\cdot10^{-4}\) |
| 0.93827378 | \(-9.34764\cdot10^{-3}\) | \(+1.26584\cdot10^{-3}\) | \(+2.55687\cdot10^{-3}\) |

The executable tightens the already certified common real
branch inside its frozen interval, guards all matrix pivots
and actual self taps, and proves each sign strictly by
outward arithmetic. The first forward new null slot remains
last in reverse. Consequently later retuning cannot pay the
ninth on this fixed fixture; the earned eight low rows, scalar
quadrature, and moving-head freedom are unaffected.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
