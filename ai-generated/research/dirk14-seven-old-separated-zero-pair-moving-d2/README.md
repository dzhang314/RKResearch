# Releasing D2 alone does not escape the separated-pair chart

Keep the literal clocks, weights, old bank, three restores,
and rank-34 conditions of the
[separated-pair order-eleven witness](../dirk14-seven-old-separated-zero-pair-order-eleven/README.md).
Also fix its entire actual raw \(h=N^\top d\), where
\(d=D_1\) is the localized co-site pair. Preserve the true
\(N^\top h\perp Z_7\) action. This leaves a six-dimensional
real affine charge space. The actual \(D_2\) has a
two-dimensional image in that space, before paying its
own true action.

**Theorem in this chart.** Requiring \(N^\top D_2\perp Z_7\)
forces the same entire actual \(D_2\) as the original
order-eleven witness. No \(D_3\) condition is used. The
[fixed-adjoint D3 obstruction](../dirk14-seven-old-separated-zero-pair-next/README.md)
therefore rules out order twelve also with \(D_2\) unfixed
but this same \(h\) fixed. Moving \(h\), the scalar sites,
or leaving the restored chart is not excluded. In
particular the original constant tie still is not a
necessity assertion for the variable-\(h\) chart.

## Projective test of every possible departure

Write \(N_*\) for the exact order-eleven point and
\(D_{2,*}=\lambda h+\eta d\). If \(h\) is fixed,
the first two true action requirements imply
\[
 N^\top(D_2-D_{2,*})\perp Z_7,
\]
since \(N^\top h\perp Z_7\) and
\(N^\top d=h\perp Z_7\). Choose two independent
\(D_2\) image directions \(u_1,u_2\) of the rank-39
charge space, with matching matrix directions \(L_1,L_2\).
The remaining four independent matrix directions keep the
whole \(D_2\) fixed. Every nonzero change decomposes into
one of these two cases, with \(\rho\ne0\):
\[
 D_2-D_{2,*}=\rho(u_1+s u_2)
 \quad\text{or}\quad
 D_2-D_{2,*}=\rho u_2.
\]
After division by \(\rho\) only, each action has four
equations modulo the three fixed restores. The five
unknowns are four fixed-\(D_2\) charges and \(\rho\).
The right side is the action along \(N_*\); the column
for \(\rho\) uses \(L_1+s L_2\) for the first case
and \(L_2\) for the second.

The finite-slope coefficient matrix has polynomial
rank at most one (all its 2-minors vanish). Taking an
actually nonzero affine entry as pivot, three augmented
quadratic 2-minors must vanish at any solution, including
the pivot's root. Their gcd is affine, and its only root
gives a **zero** entire coefficient matrix and **nonzero**
right side in the original equations. In the remaining
projective direction the literal coefficient and augmented
ranks are 1 and 2. Neither conclusion uses a numerical
search, an unchecked pole, or an extra \(D_3\) constraint.

## Replay

The only new executable predecessor is the exact order-eleven
packet (patch SHA-256
303c86435543a0c32ab30877fd28e637488f512e63878f2916c64ee4d17e5c7a).
The linked D3 result is needed only for the joined
order-twelve consequence, not to run this certificate.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
