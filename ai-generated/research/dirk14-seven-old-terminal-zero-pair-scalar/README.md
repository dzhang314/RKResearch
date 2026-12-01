# Guarded scalar ingress with a true terminal zero-pooled proper pair

This is a scalar/low-causal ingredient, not a completed tableau.
Use the seven old rows and decoder of the
[two-helper fold](../dirk14-seven-old-late-origin-order-eleven/README.md),
both first-forward raw zero-weight helpers, and **no repeated
origin**. After the helpers put nine ordinary proper scalar
rows, then two terminal stages at one separate strict proper
reverse clock \(X=\xi\) with nonzero opposite weights. This is
not the recent double-center topology. The ordinary weights
remain the cardinal weights on eleven distinct scalar nodes
(the weighted old endpoints and nine ordinary sites).
The new pair has zero pooled scalar mass.

## An exact scalar sample

Put \(U=2X-1\), \(Y=U^2\). Use the first two ordinary clocks
as the pair \(U=\pm\sqrt{3/7}\), the ordinary center as third,
and the six arms \(P(U^2)=0\). For either
\[
 v=(63\pm4\sqrt{114})/143,\quad
 Q(Y)=Y^2+(v-15/13)Y+(30-39v)/143,\quad
 P(Y)=(Y-v)Q(Y),
\]
the first arm \(U=\pm\sqrt v\) can be fourth. Either order of
the initial pair gives a live three-mode restore determinant.
The ordinary hull is \(H(U)=U(U^2-1)(U^2-3/7)P(U^2)\).
Its three moments against \(1,U,U^2\) vanish. The full
cardinal-integral numerator is coprime to its simple hull;
the replay checks proper separated roots and live original
weights. Put the tail pair at \(X=\xi=1/3\), with weights
\(1,-1\). Its signed contribution cancels on all scalar
powers, and it does not collide with any required label.

## The three true scalar support conditions at this ingress

For the raw localized \(D_1=d\) on the tail pair, \(D_0=0\)
forces \(d=\xi^2 w_{\rm pair}/2\). Put \(h=N^\top d\).
If \(h\perp Z_7\), the retained degree-zero through-six
adjoint moments give forced outputs on the ordinary support:
the tail pair contribution vanishes for every size-seven
residual input since \(d^\top Nz=h^\top z=0\).
An ordinary input zero on the first three ordinary rows
and both helpers therefore has only the six remaining
ordinary sites in its effective weighted output.

The two original inputs
\(z_0=(1-U^2)U(U^2-3/7)\) and \(z_1=Uz_0\), sampled with
zero helper coordinates, vanish on that first-three hull.
The supporting six-site hull is \(p(U)=P(U^2)\).
Its degree-six selector forces \(I((Jp)z_j)=0\) for each input.
Here the primitive \(J\) starts at \(-1\). These two identities
hold by the zero means of \(z_0,z_1\), reflection, and
\(I((Y-1)^2(Y-1/7)P(Y))=0\).

The fourth physical proper site is an arm \(r\) with
\(r^2=v\). For \(z_1-rz_0\), causality also zeros that row.
Use the five-site selector \(p(U)/(U-r)=(U+r)Q(U^2)\).
Integration by parts with the zero means gives the exact
additional condition
\[
 I\big(Q(Y)\,[Y J_1(Y)-v J_0(Y)]\big)=0,\qquad
 J_0(Y)=-(Y-1)^2(Y-1/7)/6,\quad
 J_1(Y)=-Y(Y-1)^2/7 .
\]
The coefficient calculation gives a nonzero rational multiple
of \(143v^2-126v+15\), so both scalar branches pay it. These
three conditions do not pay the high \(h\) reads or construct
the full \(N\). The
[separate real order-eleven cap](../dirk14-seven-old-terminal-zero-pair-order11-cap/README.md)
gives a genuine stronger obstruction on this topology.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
