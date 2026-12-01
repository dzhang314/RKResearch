# The first order-twelve failure is reparable, but holding both true adjoints blocks the full size-eight family

This is a follow-up to the
[separated-pair exact order-eleven witness](../dirk14-seven-old-separated-zero-pair-order-eleven/README.md).
Neither frozen witness is modified. The twenty physical stages,
the scalar clocks and weights, the old donor bank, the three
restores, and the retained six \(D_j\) long moments stay fixed
as in that witness. So do the **entire actual** arrays
\(h=N^\top D_1\) and \(D_2\), and both action requirements
\(N^\top h,N^\top D_2\perp Z_7\). They are separately checked;
they are not linearly independent with the original tie.

Within this restricted affine space:

1. There is a literal middle candidate paying the first old
   size-twelve failure and all 67 shallow size-eight children
   with cubic padding, while retaining ordinary order eleven
   and all 336 original size-seven mixed reads through fourteen.
2. No candidate retaining order eleven can pay all 115 true
   size-eight children with cubic padding. In particular no
   candidate in this **fixed-actual-\(h,D_2\) chart** reaches
   order twelve. Moving either of those arrays is outside the
   theorem. This does not change any width bound.

## The true next defect and original-tree span

For a profile \(F\), write \(z_F=F_{\rm new}-E D(F_{\rm old})\)
with the old degree-four decoder \(D\) and its new sites'
evaluation \(E\). Set \(X=1-c\). Expansion
\(c^3=1-3X+3X^2-X^3\), the actual raw-to-original
weighted adjoint lift, the already paid lower reads, and the
degree-thirteen scalar moments give the exact identity
\[
      96 b^\top[c^3\odot A(c^7)]-1=-96 D_3^\top z_{c^7}.
\]
The replay checks this for the old witness (nonzero) and the
new repair (zero).

For an arbitrary true child profile of size eight, the same
expansion isolates the fourth reverse defect. To see that no
unverified scalar approximation enters, for \(p(c)=c^k\)
use
\[
 b^\top[p(c)\odot AF]-
 b^\top[(\int_c^1p(u)\,du)\odot F]
   = \sum_{j=0}^k(-1)^j\binom{k}{j}D_j^\top z_F .
\]
The two padded profile moments on the left are already earned
for \(k\le2\) by order eleven. For \(k=3\), the profile moment
in the second term is still earned although its largest order
is twelve: adding four leaves to this size-eight child's
own root gives max child size at most seven. The exact targets
on the two terms agree by integration by parts. Thus payment
of the full size-eight cubic family, together with these
retained conditions, forces \(D_3\perp Z_8\).

The **actual** original residuals through size seven span
\(Z_7=\operatorname{ev}(c(c-1)P_4)+\operatorname{span}(e_0,e_1)\)
of dimension 7. The true shallow residuals through size eight
(children all of size at most six) span the corresponding
space with \(P_5\), dimension 8. These are computed from all
85 and 152 original trees respectively. They hold throughout
the chart: through size five the old decoder is pure; the
size-six decoder differences are in the three restores,
which every available charge kills and every active row
integrates. Both raw helper rows remain identically zero.
Induction then fixes all size-seven profiles and all the
shallow size-eight profiles.

For the unary extension of any tree \(t\) of size at most
seven, direct subtraction in the actual reconstructed
matrix gives
\[
             z_{[t]}=N z_t+E q_t,\qquad
             q_t=J D(F_{\rm old}(t))-D(A_{\rm old}F_{\rm old}(t)).
\]
The old decoder has degree at most four, its two endpoint
values match literally, and the actual last old row is
\(JD\) at 1. Hence \(q_t\in c(c-1)P_3\), inside the shallow
space. Thus \(D_3\perp Z_8\) requires **both** its shallow
placement and \(N^\top D_3\perp Z_7\), not just the first
repaired test.

## Exact fixed-adjoint obstruction

Before the shallow repair the rank is 41 and there are four
free causal charges. The shallow \(D_3\) placement is
consistent at rank 42. Its actual raw \(D_3\) image has
dimension one. Fixing that vector leaves exactly two free
charges. The four \(N^\top D_3\) equations on \(Z_7\) modulo
the restores have a \(4\times2\) matrix with affine entries
and quadratic right side in the remaining \(D_3\) parameter.
All coefficient 2-minors vanish identically. The gcd of the
eight affine coefficients and the gcd of the twelve
quadratic augmented 2-minors are the same monic affine
polynomial. At its sole root the whole coefficient matrix
vanishes and the actual right side does not. This includes
the rank-drop case; the contradiction is not a fitted
residual or a generic rank inference at the pole.

The canonical shallow repair is reassembled as an original
20-stage DIRK and independently enumerated. It passes all
3,047 rooted conditions through eleven. Of the 4,766
size-twelve conditions exactly 1,814 fail. The 67 shallow
cubic-padded size-eight children all pass and all 48 unary
ones fail for this particular point. The first failed
original size-twelve tree has three leaves and the unary
extension of a seven-node bush. Directly,
\[
                 672 b^\top[c^3\odot A^2(c^6)]\ne1.
\]
The universal obstruction only says not all can pass in the
fixed chart, not that all 48 fail at every point.

## Replay

Requires Python 3, FLINT and SymPy. The one new executable
predecessor is the separate order-eleven witness above
(patch SHA-256
303c86435543a0c32ab30877fd28e637488f512e63878f2916c64ee4d17e5c7a).
Its three predecessor pins are listed there.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
