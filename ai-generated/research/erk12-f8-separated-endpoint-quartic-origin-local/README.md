# An exact quartic-only active origin after three scalars

This is a rational **local reverse prefix**, not a scalar
quadrature or a complete Runge–Kutta tableau. In the separated
F8 orientation it verifies all original reverse words through
length five on five active scalar slots. It differs from the
earlier after-both entrance: the genuine receiving/transmitting
reverse origin is after three nonzero scalars, and its first
nonzero defect is quartic, not cubic. A separate next-donor
obstruction excludes continuation of this half-ratio family
with a plain fifth cofactor.

In local units the old Euler stage has clock one and the
first five active scalar clocks are
\[
        (2/5,\;1/5,\;3/10,\;0,\;3/5).
\]
Use the independent local cofactor ratios
\[
                   (1,\;1,\;4/9,\;2,\;-11/9).
\]
No complete physical quadrature is asserted for these local
ratios. In particular the local normalization of the first
nonzero scalar in the pure calculations does not identify it
with the old Euler stage.

Use the actual primitive \(\mathcal L\), the real clock \(Y\),
and original words
\[
  d=\mathcal LY-Y^2/2,\qquad e=\mathcal LY^2-Y^3/3,\qquad
  f=\mathcal Ld,\qquad g_4=\mathcal LY^3-Y^4/4 .
\]
On the scalars \(d=0\) and the genuine weighted cubic
\(\gamma f=-sY/4\), where \(s=2/5\). Also
\(e=(4s-6)f/3\) on them. They therefore both vanish at the
actual origin. The original weighted \(g_4\) there is
\(-s^4/16\ne0\), and the literal origin reads each of its
three previous scalar slots. The next scalar reads the
origin with a nonzero coefficient.

The first three nonzero rows use actual \(Y,Y^2,d\) donors.
The separate zero uses the new genuine \(Y^3\) response.
The quadratically paid scalar cofactors
\(\gamma f,Y\gamma f,\gamma g_4\) are independent: evaluate
at the first two nonzero rows and the active zero. Thus the
genuine nominal-zero \(R,YR,Y^2R\) with \(R=1/\gamma\) on
scalars are reconstructed from actual words using the old
\(d\)-correction. At the fourth nonzero scalar, the real
\(R\)-read gives the fifth receiver equation, using the
literal active origin, without perturbing the lower reads.

All 63 original clock/primitive paths are checked directly,
with exact rational chronology and original actual
profiles. The difference from the continuous path after
bare scaling belongs to zero through length two and
\(P_{j-2}\) at lengths \(j=3,4,5\). This pays the earlier
scalar's actual quartic/fifth words, not simply projected
polynomial residuals. The local prefix is not an ordinary
order-five, order-eleven, or order-twelve tableau.

Replay with standard Python (no external modules):

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
