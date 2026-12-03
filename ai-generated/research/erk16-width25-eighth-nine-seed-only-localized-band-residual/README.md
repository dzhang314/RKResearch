# A localized seed-only extra leaves a rank-two graph in seventeen physical seeds

Let an original strictly explicit width-25 Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
characteristic \(103\). Use original rooted grades, full and pure
spaces \(E_j,F_j\), \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and the actual clock mark \(Y\).
Assume \(f_8=9,\ s=0\), at least fifteen numerical seed labels,
and an entirely seed-supported \(E_8^\perp\). Suppose the
extra row can be written as a nonzero \(\ell\) supported
inside a single actual seed fibre with clock \(\xi\), so
\(E_8^\perp=D_6+K\ell\), \(D_6=dK[Y]_{\le5}(y)\).
This is the localized alternative in the
[activated row classification](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md).

Then any survivor has exactly seventeen physical seeds,
three nonorigin blind rows, and a rank-two positive
polynomial trace away from the exceptional fibre, with
the extra read determined by this trace. Its effective
quintic-or-lower contrast has three or four numerical
labels. At three, the original origin must be a dead
offseed row and the effective polynomial nonzero at 1.
No claim is made for this residual or for the other two
seed-only forms. Neither every seed pool nor the
exceptional seed pool is assumed to have zero mass.

## 1. Zero reads away from the fibre is impossible

By the [seed-only minimum physical theorem](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md),
the physical seed count \(m\ge17\).
All offseed axes lie in \(E_8\), including the live
literal terminal \(t\) at \(y_t=0\). The paid literal
jump gives \(f_5,f_6,f_7=5,6,7\), and the two true
clock spans give \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\).
Every actual \(bF_7\) row annihilates \(E_8\) and is
therefore seed-supported. Put \(J=\{i:d_i=0,\ y_ib_i\ne0\}\).
Let \(G\) be the remaining nonorigin nonterminal
offseed \(yb\)-zero set, and \(\mathcal H\) the
compensated zero-mass carrier on \(G\cup\{t\}\) of
rank \(h=|G|\). As in the seed-only theorem,
\(\mathcal H\) is in \(F_8\): its actual offseed
axes belong to \(E_8\), and its anchor and scalar
weighted moments make its scalar part zero.

The original product \(dw\in E_8^\perp\) for \(w\in F_5\)
gives uniquely \(dw=dQ_w(y)+\lambda(w)\ell\), \(\deg Q_w\le5\).
On seeds the only difference from the polynomial
\(Q_w(y)\) is the \(\lambda(w)\) times \(\ell_i/d_i\)
in the exceptional fibre. On the other at-least-fourteen
seed labels the evaluations separate degree six.
Assume \(Q_w=0\) on all of \(F_5\). Then the two clock
spans give \(F_7\) with no seed reads outside the
exceptional fibre, and at that fibre on at most one
line, since the clock is common there. If the line
is zero, \(F_7\subseteq\mathcal H\) and the usual
four-receiver zero-fit proof applies.

Otherwise take an actual \(w_*\in F_5\) with nonzero
exceptional read. Its offseed reads are supported on
\(G,t\), by the pure anchor and the zero \(J\)-reads.
Subtract from it the member of \(\mathcal H\) matching
its actual \(G\)-values, to obtain an actual pure
\(z\in F_8\) supported on the exceptional seed fibre
and possibly \(t\). Every \(F_7\) column then differs
from a multiple of \(z\) by a member of \(\mathcal H\),
using the original zero mass. Thus
\(F_7\subseteq U'=\mathcal H+Kz\subseteq F_8\).

Project off \(G,t\) and the exceptional physical seed
fibre. To represent a scalar input on discarded
rows needs \(U'\) plus at most the one constant
indicator of the discarded seed fibre: its clocks
are all \(\xi\), and the blind mass correction at
\(t\) costs no \(A\)-read. Let \(T\) be \(U'\) plus
that indicator. The projected image of \(F_8+A T\)
has rank at most
\[
                      9-\dim U'+(\dim U'+1)-7=3 ,
\]
since \(AF_7\subset F_8\). The
[paid four literal receiver argument](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
gives rank four on the first four retained
nonanchor label occurrences. The primitive anchor
is still 1 even if the physical origin belongs
to the discarded seed fibre; the tested input
has factor \(Y-1\) in either case. All earlier
retained labels are zero in the same polynomial
test and the discarded part factors through
the common \(T\). This contradiction proves
positive polynomial trace away from the fibre.

## 2. A vertical extra read is impossible

Let \(r\) be the positive rank of the \(Q\)-trace.
From the single clock step \(F_5\to F_6\), its
top marked degree increases and gives exactly
one new trace rank. The comparison only uses
the seed labels outside the exceptional fibre.
Thus its trace kernel is unchanged at \(F_6\),
invariant under \(Y\), and of rank \(5-r\).
The
[paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives \(r\ge2\). The usual top-degree subtraction
gives the consecutive basis \(Q_*K[Y]_{\le r-1}\)
with \(\deg Q_*\le6-r\).

If some actual \(F_5\) vector with zero
polynomial trace has nonzero \(\lambda\),
subtracting its multiples allows every
consecutive basis element to have an
actual lift \(w_j\in F_5\) with \(\lambda=0\).
Such lifts agree with \(Y^j Q_*\) on all
physical seeds, including the exceptional
fibre. Offseed their \(bw_j\)-rows are
zero, so \(bw_j=Y^j bw_0\) on the whole
tableau. The true next mark \(bYw_{r-1}\)
is in \(E_9^\perp\), and the earlier marks
are in \(E_{10}^\perp\).
Thus the ordinary effective contrast
\(V=Yb(Q_*(y)-w_0)\) is supported on \(J\)
and pays the same global and reverse
tests as in the
[ordinary seed-fit proof](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md).
In particular the cubic veto applies if \(r\ge3\),
and if \(r=2\) the degree-one right ports and
degree-ten moment tests imply at least five
distinct numerical contrasts by weak-four.
These exact right ports use only the true
marked rows in \(E_9^\perp\) and primitive
discrepancies in \(L_6\subset E_8^\perp\),
which is seed-supported.

The kernel of both \(Q\) and \(\lambda\)
is in \(\mathcal H\), so in this vertical case
\(h\ge4-r\). Thus \(r=2\) and the true five
contrast labels force \(m=17,\ h=2\) and
exactly five distinct physical contrasts.
The origin is seed or true contrast.
In the seed case \(Q_*(1)=0\) by the actual
zero-extra base lift and the pure origin.
In the contrast case its label is 1 and
the four others are internal. The three
actual right stops and six hull moments
are therefore the
[root-one](../erk16-width25-five-contrast-root-one-reverse-only/README.md),
[characteristic-103 origin-contrast](../erk16-width25-five-contrast-reverse-only-103/README.md),
or [characteristic-zero origin-contrast](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
reverse-only veto, as appropriate. Thus
the vertical case is impossible.

## 3. A genuine graph has the same quintic physical residual

The extra \(\lambda\) is not identically zero
on \(F_5\) by the ordinary-fit exclusion.
It now kills the kernel of \(Q\), hence
is a genuine graph over \(Q\). The joint
trace remains a graph at \(F_6\) by its
one-rank step. Consequently the consecutive
basis lifts have \(\lambda\)-coefficients
\(\lambda_0,\xi\lambda_0,\ldots,\xi^{r-1}\lambda_0\)
with \(\lambda_0\ne0\). Their entire physical
seed traces, and therefore their actual
\(b\)-products, are the consecutive marks
of the base. The next \(bw_0\) mark again
comes from the true \(F_6\). The seed
kernel now lies in \(\mathcal H\), so \(h\ge5-r\).

Use \(D=Y-\xi,\ Q=D Q_*\) and the actual
effective row
\[
                              V=Yb(Q(y)-D(y)w_0).
\]
It is zero on every seed, even on the
exceptional fibre because \(D(\xi)=0\),
and equals \(ybQ\) outside seeds. Its
scalar moments and right ports have the
same budgets as the
[extended-band effective trace](../erk16-width25-eighth-nine-seed-only-extended-band-residual/README.md):
\(\deg Q\le7-r\); the scalar multiplier
degree is at most ten for \(r\ge3\) and
nine for \(r=2\); the exact right multiplier
degree is two for \(r\ge4\), one for
\(r=3\), and zero for \(r=2\).
Indeed the scalar correction tests
\(YDRbw_0\) through degree \(r+9\)
paid by the true marked products.
In the right tests \(\deg(YDR)\le r\),
so the transpose of this paid \(E_9\)
annihilator has zero offseed read.
The ordinary primitive discrepancies
belong to the seed-supported \(L_6\).

The physical dispatch of that effective
trace now applies to these very budgets:
the cubic and weak-four tests plus
five-contrast saturation remove \(r\ge3\).
For \(r=2\), at least three contrasts
and \(h\ge3\) give \(20\le m+h\le21\).
At \(m+h=21\) exactly three distinct
sites occur, origin seed or contrast.
A seed origin gives \(Q(1)=0\) by the
actual multiplied read, including when
\(\xi=1\); a contrast origin gives hull
root 1. In either case the seven beta
moments force the fixed-grid quintic,
and the
[interior](../erk16-width25-fixed-grid-three-contrast-one-right/README.md)
and
[endpoint-one](../erk16-width25-fixed-grid-three-contrast-endpoint-one/README.md)
right tests rule out its actual last
contrast. Hence \(m=17,\ h=3\), with
three or four numerical contrasts.
In the three-label case these same
tests show \(Q(1)\ne0\) and label 1
not a contrast, forcing \(d_o=b_o=0\).
This finishes the stated reduction.
