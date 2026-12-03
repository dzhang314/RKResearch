# The many-seed rank-one fifth fit in rank-nine terminal slack

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a characteristic-zero field or a field
of characteristic \(103\), with original pure eighth rank nine,
zero first reflected seed, \(\dim L_6=6\), and \(e_t\notin E_8\)
at the physical last row \(t\).
Then actual fifth fit rank one is impossible when at least
sixteen physical rows carry nonzero quadratic reflected seed.
This transfers only the earlier exact scalar exits; it does not
exclude rank one at fifteen physical seeds, other positive
characteristics, or unrestricted width 25.

## 1. Physical support and the available masks

Use \(c=A\mathbf1,\ y=1-c,\ C=\operatorname{diag}(c)\),
\(Y=\operatorname{diag}(y)\), \(N=A^{\mathsf T}\), and
\(d=2N(yb)-y^2b\). The
[terminal-band positive ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
gives a nonzero actual fifth pair \((Q,P)\) of degrees
at most \((5,4)\), with first-fit rank one. Its pure ranks are
\((f_5,f_6,f_7)=(5,7,8)\). The common kernel has dimension
four in the original compensated blind carrier \(\mathcal H\);
write \(h=\dim\mathcal H\) and \(m=|\operatorname{supp}d|\).
The physical contrast \(V=ybQ(y)-dP(y)\) has at least three
numerical labels: if a hull \(Z\) has degree at most two,
the paid global moments of \(YQZ\) through power seven give
the anchored Cauchy contradiction. The multiplier degree
is at most nine. Since \(m\ge16,\ h\ge4\), the disjoint
physical count leaves at most four contrast rows.

The [physical leakage lemma](../erk16-width25-eighth-nine-one-clock-leakage/README.md)
gives zero \(F_7\) read on every nonunit live zero-seed site,
**here by the single sixth-to-seventh step**. In particular
each contrast has genuine \(F_7\) visibility even though
the terminal axis is not in \(E_8\). On the reverse side
the positive ingress pays the unmasked degree-\((5,4)\)
read at every zero-seed row; the extra reverse annihilator
has already been removed by the terminal-zero condition.

Whenever \(h=4\), \(\mathcal H\subset F_5\).
For an actual fifth lift \(w\) and \(q(X)=Q(1-X)\), choose
\(g\in\mathcal H\) matching \(q(c)-w\) at all blind sites.
Then \(\theta=q(c)-w-g\in E_5\) has \(\theta_i=q(c_i)\ne0\)
on each contrast. It vanishes on the seeds, the blind
coordinates and all other nonunit live zero-seed rows.
Its possible further support is the terminal and a dead
unassigned physical origin with \(q(0)\ne0\).
No component of \(\mathcal H\) is treated as an
uncompensated individual axis. The
[paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
and \(C\)-stability of \(\mathcal H\) give
\[
           A(R(c)\theta)-I_{0,c}(Rq)\in F_{6+\deg R}
                                              \qquad(\deg R\le2). \tag{1}
\]
The terminal part of \(\theta\) never enters an earlier
forward receiver, by the actual zero last column of \(A\).

## 2. Three numerical contrasts

There is always the true last unmasked reverse stop at
the latest actual contrast. If numerical label one occurs
in contrast, use the original multipliers
\((1-Y)Z_2Y^j\), \(0\le j\le6\), where \(Z_2\) is the
hull of the two other labels. They force \(QZ_2\) to be
the fixed beta Jacobi polynomial of degree seven up to
a nonzero scalar. The
[one-read arithmetic at all three labels](../erk16-width25-double-step-two-contrast-reverse-axis/README.md#exact-scalar-check)
rejects the unmasked stop even if the latest numerical
label is one. This allows a repeated original label one
or a numerical-one contrast away from a dead origin.

If \(Q(1)=0\), use the actual hull \(Z_3\) of all three
contrast labels and the multipliers \(Z_3Y^j,\ 0\le j\le6\).
These force \((Q/(1-Y))Z_3\) to be a nonzero multiple of the
same Jacobi polynomial. The
[three-label single reverse check](../erk16-width25-double-step-three-contrast-single-reverse/README.md#2-the-true-single-reverse-stop-on-the-fixed-jacobi-grid)
rejects the actual latest read. These two transfers use the
same original degree-nine multiplier budget and no
forward read.

In the remaining case the physical origin is dead and
unassigned, with \(d_o=b_o=0\), \(Q(1)\ne0\) and no
numerical label one in contrast: a seed origin would force
\(Q(1)=0\) by purity and a live zero-seed origin with
\(Q(1)\ne0\) would be in contrast. Counting this separate
physical row gives \(m=16,h=4\) and exactly three physically
distinct contrasts. Use the mask \(\theta\) in (1).
At the true first contrast the possible earlier origin
term is killed by \(R=X\); the grade-seven correction
vanishes there. In reflected clocks \(u,a,z\) of the three
actual contrasts this gives \(I_{u,1}((1-Y)Q)=0\).
The true last reverse stop gives \(I_{0,z}(YQ)=0\).
The seven original hull moments of \(YQZ_3\) through degree
six and these two reads are exactly the
[dead-origin three-label scalar exit](../erk16-width25-double-step-three-nonzero-dead-origin/README.md)
in the two stated domains.

## 3. Four numerical contrasts

The count forces \(m=16,h=4\), four physically distinct
contrasts, and no unassigned origin. If the origin is a
seed, \(q=XL\) with \(\deg L\le4\). At the first two
original forward contrast clocks \(u,a\), use \(1,X\) at
\(u\) and \(X-u\) at \(a\) in (1).
The only possible earlier contrast at \(a\) is killed.
The three stopped integrals are
\(I_{0,u}(XL)=I_{0,u}(X^2L)=I_{0,a}(X(X-u)L)=0\).
The original degree-nine multipliers consisting of the
four-label hull \(Z_4\) times powers zero to five give
the six beta moments of \(LZ_4\).
Thus precisely the scalar systems of the
[direct \(103\)](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
quartic exits hold, in forward orientation.

If the origin is in contrast, write the other three
original forward clocks as \(u,a,z\) in physical order,
\(Z_3=(X-u)(X-a)(X-z)\), and \(W=XZ_3\).
The mask \(X\) at \(u\) in (1) and the last unmasked
transpose read at \(z\) give the same two outer stops
as the [four-contrast arithmetic](../erk16-width25-double-step-four-contrast-103/README.md).
The spill ratios are also paid, for the following
independent reasons.

* In (1) use \(R=X(X-u)\) and call its pure correction
  \(\delta\in F_8\). At both \(u,a\) strictness kills the
  masked input; thus \(\delta_\xi=-I_{0,\xi}(Rq)\) there.
  The actual pairings against \(Y\theta,CY\theta\in E_7\)
  leave two moments of \(\delta_i V_i\) on \(u,a,z\).
  The terminal term has \(y_t=0\); the physical origin
  term has \(\delta_o=0\) by purity.
  Thus these three values have a common numerator over
  \(Z_3'(c_i)\) by the Vandermonde kernel. This is the
  original left spill ratio.
* In reverse use \(R=Y-(1-z)\) and
  \(\rho=N(R(y)V)-bJ(YRQ)(y)\).
  It lies in \(E_7^\perp\) because
  \(\deg(YRQ)\le7\) gives the true \(L_7\) primitive
  discrepancy, and \(\deg(RP)\le5\) gives the
  signed transfer cost \(7+1+5+3=16\).
  Also \(\rho_t=0\) by strict transpose and \(y_t=0\).
  Pair with \(\theta,C\theta,C^2\theta\in E_7\);
  the three zero moments of the four values
  \(\rho_i q(c_i)\) give a common numerator over \(W'(c_i)\).
  At each of \(a,z\) the actual masked reverse tap is zero,
  so this is exactly the original right spill ratio.
  This use of \(E_7^\perp\) is a pairing, not a full
  description of that annihilator.

The genuine degree-nine multipliers \(XZ_3X^j\),
\(0\le j\le5\), give the six beta moments of \(qZ_3\).
The cardinal identity
\[
       \int_0^1 X(1-X)\frac{q(X)Z_3(X)}{X-\xi}\,dX
                                  = V_\xi W'(\xi)
                       \quad(\xi=u,a,z)
\]
is the same true ordinary contrast moment on \(W/(X-\xi)\).
Together the two ratios, two outer tests and six
global moments are exactly the direct four-contrast
scalar system and its
[exact rational transfer](../erk16-width25-double-step-four-contrast-charzero/README.md).
Both arithmetic endpoints apply, without requiring the
literal terminal axis or any extra reverse zero stop.
