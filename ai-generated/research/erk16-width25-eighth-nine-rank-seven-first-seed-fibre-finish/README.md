# The first completed physical seed fibre has at most one late offseed head clock

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades equal to size minus one, the pure/full spaces
\(F_j,E_j\), and the original reflected flags \(L_j\).
Write \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), \(s=Nb-yb\),
\(d=2N(yb)-y^2b\), and let \(Y\) multiply by \(y\).
Assume \(f_8=9,\ s=0,\ \dim L_6=7\), with \(n\in\{1,2,3\}\)
distinct numerical labels on the physical nonzero \(d\)-rows.
In the [low-label cyclic reduction](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md)
assume the matched case \(k=n\), so that \(U=D_n\) and
\(L_j=D_n+hK[Y]_{\le j-n}(y)\) for \(j=4,5,6\).
This hypothesis is automatic when \(n=3\).

For each seed label \(\alpha\), let \(j_\alpha\) be the largest
**physical** index of a seed row in that fibre, and put
\(j_*=\min_\alpha j_\alpha\). Then
\[
    \#\{\,y_i:\ i\ge j_*,\ d_i=0,\ h_i\ne0\,\}\ \le 1 .
\]
In particular at least \(9-2n\) distinct original offseed
head clocks outside the numerical seed labels occur
strictly before \(j_*\). The bound holds whether the first
completed fibre is a pair or the possible triple. It is
independent of which representative of \(h\) modulo \(D_n\)
is chosen. No order on numerical abscissae is asserted.

## 1. The actual transpose of a single seed fibre cannot vanish

For a seed label \(\alpha\), let \(d_\alpha\) be the original
row \(d\) masked to that one physical fibre. It is a nonzero
member of \(D_n\); signed pools separately vanish. The
[matched physical count](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md)
shows \(F_7\) and therefore \(E_7\) are uniform on the original
physical seed sites within each fibre. This uses the two true
clock spans and compares reads only at the original sites.

Suppose \(N d_\alpha=0\). The elementary stage vector of
a rooted tree is the pointwise product of \(A\) applied
to its child stage vectors. For an original tree of
grade at most fifteen, the sum of its child sizes
is at most fifteen. Each child of size at most seven
has unary stage vector in \(E_7\), thus constant
on this seed fibre. There is at most one child
of size eight or more. If present, its unary
stage vector has zero \(d_\alpha\)-read since
\(Nd_\alpha=0\); if absent, the constant factor
has zero read by the true signed pool. Therefore
\(d_\alpha\in E_{15}^\perp\), even when the fibre
has three different physical rows.

This gives a strict, order-preserving reconstruction crop.
Delete the last physical nonzero coordinate \(j_\alpha\)
of \(d_\alpha\) by restriction \(\Pi\); reconstruct its
read from the strictly earlier original seed rows by
\(d_\alpha(v)=0\), leaving all other coordinates intact.
Call this linear reconstruction \(S\). Then
\(S\Pi\) is the identity on \(E_{15}\) and on constants.
The new matrix \(\Pi A S\) is strictly explicit, since
every redirected tap to the deleted coordinate goes
to a strictly earlier original donor, and no earlier
row has a tap to the deleted coordinate. Inducting
on the original trees through size sixteen proves
that their new retained stage vectors are exactly the
original restrictions: each child is reconstructed
exactly before the original unary action, and
pointwise products commute with restriction. With
output \(b^{\mathsf T}S\), all ordinary order-sixteen
equations persist. This 24-stage tableau contradicts
the [arbitrary-ring ERK16 floor](../erk16-arbitrary-ring-floor25/README.md).
Thus \(N d_\alpha\ne0\) for every actual seed fibre.

## 2. A genuine affine head read controls the first completion

The \(n\)-label interpolation puts \(d_\alpha\in L_n\), hence
\(N d_\alpha\in L_{n+1}\). Its next \(3-n\) consecutive
clock marks all belong to \(L_4\). Modulo \(D_n\) each
of these rows fits \(h\) by a polynomial of degree
at most \(4-n\). The genuine successive comparisons
identify the next polynomial with \(Y\) times the
preceding polynomial: degrees at most \(5-n\) are
separated on the at-least-\((10-n)\) distinct quotient
components from the cyclic reduction. Consequently
\[
                              N d_\alpha=u_\alpha+hR_\alpha(y),
                \qquad u_\alpha\in D_n,\quad \deg R_\alpha\le1 .
\]
This holds even if an earlier \(L_{n+1}\) is not itself
the full clock span, and uses no pool for \(h\).

Choose the fibre finishing at \(j_*\). The actual transpose
of its row is zero at every physical coordinate \(i\ge j_*\)
by strictness. At a site there with \(d_i=0,\ h_i\ne0\),
also \((u_\alpha)_i=0\), so \(R_\alpha(y_i)=0\).
Two distinct such numerical clocks would force \(R_\alpha=0\).
Then \(N d_\alpha\in D_n\) would be a sum of separate
seed-fibre rows. Each original seed fibre finishes at or
after \(j_*\), and its own finishing read is nonzero for
its signed row. Since all these reads of \(N d_\alpha\)
are zero, every coefficient in the separate-fibre sum
would vanish. This contradicts Section 1.

There are at least \(10-2n\) distinct actual \(h\)-clocks
outside the seed labels, by the cyclic reduction. All
physical coordinates at such a clock are offseed.
Removing the at-most-one late clock proves the stated
strictly earlier count, without counting any repeated
stage as a new numerical clock.
