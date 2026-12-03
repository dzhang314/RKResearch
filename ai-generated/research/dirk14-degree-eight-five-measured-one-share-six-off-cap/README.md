# A singleton measured share cannot precede six distinct off new labels

Consider the actual real degree-eight \(13+7\) fold
with the five-measured \(BP_3\subset Z_9\) ingress
and the actual
[weighted primitive/grade transfers](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md).
Old output is supported on five distinct measured
labels including the old physical origin at \(X=1\).
Exactly one physical new row is shared with a measured
old label \(s\); all other six numerical new labels are
distinct and off the measured hull. There is no
assumption on liveness or signs. This proof includes
a shared old endpoint \(s=1\) and whether or not the
off numerical origin occurs. It concerns just the
above fixed topology, not multiple physical shares
or a repeated off label.

Let \(M=N^\top\) be lower triangular in physical reverse
order. Write \(W_j=Z_j^\perp\) and
\[
     D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}
                            \qquad (0\le j\le4).
\]
There are at least two live proper off labels: if not,
the global scalar rule has at most seven live numeric
sites, including endpoint \(1\) if all seven are live.
The squared hull or \(1-X\) times the other six sites'
squared hull has strictly positive integral but zero
weighted value through degree thirteen. Let \(y,z\)
denote the first two such off receivers in physical
chronology, not numerical order.

## Shared-axis liveness and the actual full off cofactor

\(BP_5\) interpolates onto all six off labels, so
\(D_0,D_1,D_2\) are supported on the one physical
shared axis \(E=\langle e_s\rangle\). At the first
live proper new row the original
\(D_2-XD_1=w_iX_i^3/6\ne0\). Therefore that row
must be the shared row \(s\ne0\), it has live
weight \(w_s\), and \(E\subseteq W_{11}\).
In particular if the shared label were zero,
the first live proper comparison would already
contradict it.

Put \(G=M e_s\). Its entry at the first live proper
off row \(y\) is nonzero: otherwise the actual
earlier \(s\) tap into \(y\) is zero, leaving only
weighted zero-clock donors and self. Then the same
\(D_2-yD_1\) would be nonzero at \(y\), where both
of these defects vanish. Since \(G\in W_{10}\),
its off projection annihilates \(BP_4\) and is
a nonzero full cofactor on the six distinct off
labels. Thus all its original off entries are
nonzero. The rank-five off read also gives
\(W_{10}=\langle e_s,G\rangle\); consequently the
actual \(D_3/G\) ratio is fixed on all off rows.

## Early or late off origin

If a live off origin is before \(z\), its actual
\(D_1,D_2\) vanish and the only possible earlier
live proper donor labels are \(s\) and possibly
\(y\). Their numerical weighted tap sums vanish
by the one- or two-label Vandermonde on \(X,X^2\)
at the origin, where the primitive targets are
zero. In particular \(w_sG_O=0\), contradicting
both the live shared weight and the full cofactor.
We do not require the actual off origin to be
the first row; a dead off origin is a zero
weighted input, without erasing its physical row.

If there is no earlier live origin at either
\(y,z\), their actual \(P_2\) primitive tests
are read only on \(s,y\) and \(s,y,z\), respectively.
The first live proper off row applied to
\((T-s)(T-y)\) gives \(y=3s\).
For the normalized actual weighted \(s\)-tap
divide only by the two guarded live receiver
weights: it is \(w_sG_i/w_i\). The common
\(D_3/G\) condition is then the identical
guarded cubic ratio computed for the
[original two-off comparison](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md#actual-first-two-live-off-labels-and-both-return-timings):
on dividing clocks by \(s\), the first normalized
scale-free \(s\)-tap is \(9/4\) and the first
cubic defect divided by that tap is \(1\).
At \(Z=z/s\) the remaining cubic read minus
this tap is
\[
                   \frac{Z^2(Z-3)^3}{12(Z-1)} .
\]
The actual \(Z\) is neither \(0\), \(1\), nor \(3\)
because \(z\) is a proper off singleton distinct
from \(y\); thus the condition cannot hold.
All tapped weights in this proof are the literal
individual weights, and there is no instruction
to pool or delete a stage.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
