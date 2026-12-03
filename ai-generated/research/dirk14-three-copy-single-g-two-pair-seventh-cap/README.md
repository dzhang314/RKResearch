# No seventh row in the fixed sole-1 G six-row chart

Fix either real embedding of the
[six original weighted rows](../dirk14-three-copy-single-g-two-pair-six/README.md),
with \(x^2-3x+1=0,\ y=x+1\), chronology \(0,1,x,1,y,y\),
and their actual \(G,S\) and matrix entries. Keep \(G\) supported
only at clock \(1\) and require the same physical dual flag
\(W_8=\mathbb RG+SP_2,\ W_9=\mathbb RG+SP_1\) and
original scalar and marked reads used in that fixture. Also
require row independence on the preanchor measurement frame
\([wP_6,W_8]\); this is necessary in the fixed restored
eight-old/twelve-new frame. In particular the first seven
physical measurement rows must be independent. If exactly the
two pairs of the fixture were intended, the singleton \(x\)
supplies a nonzero \(S\) pool and the flag follows as in the
six-row packet. More general multiplicities are allowed here
*only under the same flag and independence assumptions*.

Then **no seventh physical row** is possible. This concerns
the fixed original prefix and its indicated flag, not a broader
single-\(G\) classification; the six-row fixture itself
remains valid. In particular a different support for \(G\),
a different \(W_8\), or a different existing prefix is not
excluded.

## The raw same-clock and erased cases

The degree-four polynomial \(F_4=Y(Y-1)(Y-x)(Y-y)\)
vanishes at the clocks of all six earlier donors. If the
seventh row repeats an earlier clock \(z\), lower triangularity
makes the actual \(A(wF_4)\) zero there, including its self
tap. The original action gives the homogeneous equation
\[
             w_z JF_4(z)+G_z K(F_4)+S_z L(F_4)(z)=0 .
\]
All earlier physical copies of that numerical clock obey the
same equation. Its relevant coefficients are
\[
              JF_4(1)=(2-5x)/10\ne0,\qquad
              L(F_4)(z)=18(z-y)/5 .
\]
On the fixed numerical \(1\) block the rows depend only on
\((w,G,S)\). The nontrivial displayed equation leaves two
dimensions, already occupied by the two independent copies.
At \(0,x\) the rows depend only on \((w,S)\), as \(G=0\).
The coefficient \(L(F_4)\) is nonzero at both, leaving only
one dimension at each, occupied by its existing row. At \(y\)
there is no need to divide by \(L(F_4)\): \(G=0\) and the two
independent \(y\) rows already fill the \((w,S)\) space.
This handles both live and erased repeat weights.

If \(z\) is fresh but \(w_z=0\), the only additional available
input at \(z\) is its *erased* self entry in \(wF_4\).
The entire input again vanishes on the allowed donors.
Here \(G_z=0\) by the sole-\(1\) support, and
\(z\ne y\), so the undivided equation forces \(S_z=0\).
This is a zero preanchor feature row. No argument in these
two cases deletes a stage or divides by its weight.

## Fresh live receiver and original pole

Let \(z\notin\{0,1,x,y\}\), \(w_z\ne0\), and write
\(s=S_z/w_z\) for this case only. The original quintic hull
\(F_5=F_4(Y-z)\) vanishes at all seven possible input
clocks, including the receiver. Its equation is
\(0=JF_5(z)+s L(F_5)(z)\), with the exact coefficients
\[
 \begin{aligned}
 L(F_5)(z)&=\tfrac{12}{5}(z-y)(z-y/2),\\
 JF_5(z)&=\tfrac{z^3}{30}
    (3xz^2-15xz+20x-z^3+3z^2-5).
 \end{aligned}
\]
The true separated pole \(z=y/2\) is not one of the
previous clocks, and its original primitive \(JF_5(y/2)\)
is nonzero in each real embedding. Thus it fails before
any division. The other root \(y\) was already addressed
as a repeat.

At a remaining separated point
\(s=-JF_5(z)/L(F_5)(z)\). The scalar moments in degrees
zero through four determine the five numeric totals on
\(0,1,x,y,z\) by a distinct-site Vandermonde system;
\(F_5\) supplies the fifth-degree comparison. The two
actual split equations are then triangular:
- \(AG=S\) separates the weights of the two \(1\) taps,
  with pivot \(1/3-1/6\) in deweighted coordinates.
- \(AS=a_0G+S m_0(X)\) separates the taps into the
  two \(y\) rows, with pivot \(2s_y-s_y=s_y\ne0\).
  Its scalar term at the receiver includes the actual
  self coefficient times the unknown height already
  determined by the quintic.

The other first marked action \(A(XG)=S\) also holds for
this solved row, because \(G\) is at \(1\). The original
normalized \(A(XS)\) comparison then has exact residual
\[
          \frac{5z^3(z-1)(z-x)(z-y)^3}{288(z-y/2)^2}.
\]
None of its numerator factors vanishes on the remaining
separated domain. The replay proves the identity by
cross multiplication with the displayed pole only.
Before cancellation the physical denominators are the
distinct-site Vandermonde factors, \(L(F_5)\), and the
two live split pivots. In particular there is no extra
physical pole introduced by an algebraic conjugate factor
in a rational representation of the field.

## Exact replay

The only code dependency is the unchanged six-row
predecessor, whose manifest itself has SHA-256
`da58dcf86d705ccfa5389ccd0341205554dc14a2d5740b7e0b44141867511378`.
The replay reruns that literal construction before using
its measured coefficients for both real embeddings.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
