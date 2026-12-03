# Two physical shared rows and five singleton off labels cannot extend

Consider the real degree-eight \(13+7\) fold with
five distinct old measured labels including the
physical old origin at \(X=1\), with old output
supported at those five sites. Exactly two **physical**
new rows are at measured labels; the other five
physical new rows have five distinct off labels.
The two shared rows may have the same numerical
label or two different ones. The five-measured true
\(BP_3\subset Z_9\) ingress and the
[actual graded and primitive transfers](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md)
are assumed, as provided by the
[exact asymmetric old bank](../dirk14-degree-eight-five-measured-supported-old/README.md)
under its literal fold. The present obstruction
does not specialize the old numerical hull or use
the Hankel filter. It allows every individual and
pooled weight pattern in this topology.

Let \(M=N^\top\) be lower triangular in the actual
reverse chronology and \(W_j=Z_j^\perp\). Write
\[
    D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}
                      \qquad(0\le j\le4).
\]
Let \(E\) be the full two-dimensional coordinate
plane on the two physical shared rows, even when
their clocks coincide. Let \(\pi\) select the five
singleton off coordinates. Then \(\ker\pi=E\).
The true \(BP_4\) interpolates onto the five
off labels, so \(W_{10}\subseteq E\) and
\(D_0,\ldots,D_3\) vanish individually off.

## The full shared plane, from actual first proper inputs

There are two live proper off receivers \(y,z\)
in actual reverse order. Otherwise the global
scalar rule would use at most the five old sites,
one proper off site, and an optional numerical
origin. At most six live sites contradict the
positive hull square, and if seven are live the
old endpoint \(X=1\) is included, so \(1-X\)
times the other six sites' squared hull gives
the same contradiction. This is within degree
thirteen, even for signed weights. In particular
the first live proper row in the entire new block
has \(D_2-XD_1=w_iX_i^3/6\ne0\) at its physical
coordinate. This makes \(W_{11}\ne0\).

If \(W_{10}\) were a line, it would equal \(W_{11}\)
and would be \(X,M\)-invariant by the paid shifts.
Both \(D_1,D_2\) belong to it. We show that at
the first proper off \(y\) no earlier live proper
weighted input is then available:

* If the two shared labels are different, \(X\)
  invariance localizes the line to one shared
  axis \(e_s\), and \(M e_s\) has zero outside
  that physical row. The other shared row \(t\),
  if earlier than \(y\), has no live proper donor
  except possibly \(s\); its tap from \(s\) is zero.
  As \(D_1,D_2\) vanish at \(t\), its true difference
  forces its weight zero when \(t\ne0\); \(t=0\)
  would not be a proper donor anyway. Thus only
  \(s\) could supply a proper weighted tap before
  \(y\), but its tap into \(y\) is zero.
* If the two labels coincide at \(s\), use the
  actual vector \(\ell=D_2-sD_1\) in the line.
  At each shared row preceding \(y\) all earlier
  live proper donors have the same \(s\), so
  \(\ell_i=w_is^3/6\) there. Here \(s\ne0\) if
  there is any weighted proper contribution; if
  \(s=0\) there is none already. All future shared
  columns have zero tap into \(y\) by true
  triangularity. Thus the true weighted aggregate
  from the shared label into \(y\) is
  \(6(M\ell)_y/s^3=0\), since the line is
  \(M\)-invariant. This does not require a nonzero
  signed pool or that the two physical rows agree.

In each case the true \(D_2-yD_1\) entry at \(y\)
is then \(w_y y^3/6\ne0\), contradicting it off.
Therefore \(W_{10}=E\). If both literal shared
columns had zero projection after applying \(M\),
the same first live proper off comparison would
contradict \(y\), without any extra invariance.
Thus \(\pi ME\ne0\). Both images annihilate
\(BP_3\) on the five off labels via \(MW_{10}\subseteq W_9\).
They lie on its one-dimensional full cofactor:
\[
          (\pi M e_j)_i=\gamma_j G_i,\qquad
          G_i\ne0\quad\text{at every off receiver}.
\]
This is separate for each *physical* shared column
\(j\), and applies to any weighted aggregate at one
numerical shared label even when its two weights cancel.

## Actual origin timing and the first two proper off tests

If a live off origin \(O\) precedes \(z\), the only
possible earlier live proper donor labels at \(O\)
are the one or two shared labels and possibly \(y\).
The original \(D_1,D_2,D_3\) there are zero.
The targets at clock zero vanish, so the true
weighted tap sums by earlier proper label are
zero separately, by the distinct nonzero clock
Vandermonde. For any proper shared numerical
label \(s\) its sum is
\[
             G_O\sum_{j:X_j=s}w_j\gamma_j=0,
\]
where the sum is over shared physical coordinates.
Future entries in this formula are literally zero.
The full cofactor now makes the weighted sum from
that same label vanish at \(y\), even if some copy
appears between \(O\) and \(y\). Therefore \(y\) has
no earlier proper weighted scalar contribution and
the same \(D_2-yD_1\) contradicts it.

If the off origin is absent, dead, or after \(z\),
consider the two true inputs
\(p(T)=(T-y)(T-z)\) and \(T p(T)\).
They kill both selves and the only possible earlier
live proper off donor \(y\) at \(z\); there is no
earlier live origin at either receiver. Thus the
two original responses come only from the actual
two shared columns, whose restrictions to \(y,z\)
are proportional. After division only by the
guarded live receiver weights, the primitive
matrix must have determinant zero.
Its actual determinant, up to order, is
\(-y^2z^2(y-z)^3/24\ne0\).
This also excludes a numerical coincidence of
the shared labels without imposing nonzero
physical weights there. No general compression
or equality of rooted stage profiles is needed.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
