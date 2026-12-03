# Fourteen seeds at reverse rank seven: zero and maximal blind deficit are impossible

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field of characteristic
zero or \(103\). Use original rooted grades (size minus one),
\(c=A\mathbf1,\ y=1-c,\ N=A^T,\ s=Nb-yb,\ d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ \dim L_6=7\), exactly seven distinct
numerical seed labels on fourteen original physical nonzero
\(d\)-rows, and a nonzero extra offseed restriction in
\(E_8^\perp=D_6+K\ell\), \(D_j=dK[Y]_{\le j-1}(y)\).
Let \(r\) be the rank of the true fifth seed fit, and
let \(h\) be the number of original nonorigin, nonterminal
blind zero-seed \(yb\)-zero physical rows. Then
\[
                          h-(5-r)\notin\{0,3\}.
\]
For the zero-deficit exit we use the **explicit** hypothesis
\(h=5-r\), which makes the entire compensated blind space
equal its pure fifth kernel. The deficit-three exit needs
only the unmarked right stop and makes no such hypothesis.
Deficits one and two remain outside this theorem.

## 1. The original nine-sum case gives the known eight-pool grid

Use the [original three-clock and pool theorem](../erk16-width25-eighth-nine-rank-seven-offseed-three-clock-floor/README.md)
and the [fourteen-row pool equality](../erk16-width25-eighth-nine-rank-seven-fourteen-pool-sum-eight/README.md).
They give the live literal terminal \(b_t\ne0,\ y_t=0\),
actual \(L_5=D_5\), and \(f_5,f_6,f_7=5,6,7\).
With \(r_0\) the number of numerical seed labels read
by the true \(F_5\) trace, they give \(r_0+h=9\).
Write \(J=\{i:d_i=0,\ y_i b_i\ne0\}\); the actual
pure \(F_7\) reads vanish on \(J\).

For the nine-sum equality the eight potential output
pool roles are all occupied: \(10-h\) distinct physical
offseed sites of \(J\) give separate nonzero pools, and
the \(7-r_0\) inactive seed labels have separate
nonzero seed-only pools. These two sets of numerical
labels are disjoint. In particular if the origin is
offseed, it must be a member of \(J\); otherwise its
seed label is inactive by the pure origin anchor and
uniformity of the fifth seed fit. The pooled grid
\(\Xi\) thus consists of eight distinct nonzero \(yb\)
labels, including the actual reflected origin label
\(1\). The label \(1\) in \(J\), if present, is only
the physical origin.

The monic grid hull kills the ordinary weight-\(Y\)
moments with degrees zero through six, since these
cost at most ordinary degree fifteen. Removing its
factor \(Y-1\) gives the monic degree-seven
\(Y(1-Y)\)-orthogonal Jacobi polynomial \(B_7\).
The uniqueness and rational grid are the same as in
the [paid Jacobi calculation](../erk16-paid-reflected-rank-one-quotient-grid/README.md).
Equivalently the beta moment matrix through degree
six is nonsingular by the consecutive Cauchy
difference: if a degree-six polynomial is in its
kernel, the corresponding rational function with
seven simple consecutive moment poles takes a
constant value at the eight arguments \(0,\ldots,7\).
Clearing denominators forces that rational function
to be zero, and each numerator coefficient is zero.

The [low original lifts and fit ranks](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md#2-earn-low-original-base-and-marked-lifts)
apply here for the same reason as in the
fourteen-row pool proof: they use the seven numerical
labels and actual flag and pure ranks, not fifteen
physical rows. Thus \(r=2\) or \(3\),
\(\deg Q_0\le6-r\), and the true base \(Q_0\)
has an actual lift \(w_0\in F_4\); the first
trace kernel \(U\) has rank \(5-r\).
As in that proof the original \(bw_0=dB_0(y)\)
has base partner \(\deg B_0\le4-r\).
Put \(P=Y B_0\) and
\[
                           V=ybQ_0(y)-dP(y).
\]
This is supported on \(J\) and is nonzero there
exactly where \(Q_0\) is. Every inactive seed label
is a root of \(Q_0\), by the genuine consecutive
fit basis. Thus, if \(S\) denotes the actual contrast
labels and \(v=|S|\), \(Q_0\) is divisible by the
product of all labels in \(\Xi\setminus S\).
Setting \(d_{\max}=6-r\) gives
\[
                   8-d_{\max}\le v\le |J|=10-h.
                                                               \tag{1}
\]
Also \(1\in S\) holds only when the actual physical
origin is a contrast, and then it is the first.

## 2. One genuine right port, and all needed left masks at zero deficit

The actual unmasked reverse primitive of \(V\) pays
at every zero-seed site. In fact \(\deg(YQ_0)\le5\),
so the monomial primitive discrepancy belongs to
\(L_5=D_5\), and \(\deg P\le3\) makes \(N(dP(y))\)
belong to \(L_5\) by the same flag law.
Both are zero at every zero-seed site.
At the physically latest true contrast with clock
\(a\) the transpose input is zero by strictness.
As \(b_a\ne0\) at this physical site, it gives
\[
                              I_{0,a}(YQ_0)=0 .               \tag{2}
\]
The label \(a\) is internal: in (1) there are at
least four distinct contrasts, and label 1, if
present, is the literal first physical row.
No first \(Y\)-marked reverse primitive is claimed.

Now suppose specifically \(h=5-r\). The compensated
blind carrier \(\mathcal H\) on the original blind
rows and terminal has rank \(h\), and \(U\subseteq
\mathcal H\) by the actual seed-null, \(J\)-null and
zero-mass conditions. Equality of ranks gives
\(\mathcal H=U\subseteq F_5\).

For an input multiplier \(R\) of degree at most two,
the original stage column \(R(y)(Q_0(y)-w_0)\) is
zero on the seeds. At the blind sites its arbitrary
actual entries can be represented by a member of
\(\mathcal H\), correcting the \(b\)-mass at the
literal terminal. This correction does not affect
any \(A\)-read because \(Ae_t=0\). The advance of
that compensated member lies in \(F_6\), hence
has zero read at every \(J\)-site. The advance of
\(R(y)w_0\) has grade at most \(4+2+1=7\), so
also vanishes there. The paid scalar forward
primitive defect of \(RQ_0\), of degree at most
six, belongs to \(F_7\) by the
[original forward primitive theorem](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean).
Consequently, at each literal \(J\)-receiver \(i\),
\[
       I_{y_i,1}(RQ_0)=
                  \sum_{\substack{j<i\\ j\in J}}
                          A_{ij} R(y_j)Q_0(y_j).
                                                               \tag{3}
\]
Every \(J\)-row with \(Q_0=0\) contributes nothing.
There are no other offseed sites outside the
already compensated blind rows and terminal:
the pool equality paid an offseed origin as
an actual member of \(J\).

If the origin is not in contrast, at the first
true contrast \(u\), (3) with \(R=1,Y,Y^2\)
gives the first one, two, or three left zero
reads needed below. If the origin is in
contrast, at the first nonorigin contrast \(u\)
take \(R=Y-1,Y(Y-1)\), which kill its sole earlier
true contrast. When a third left test is
needed, use \(R=(Y-1)(Y-u)\) at the next
nonorigin contrast; this kills its two earlier
true contrasts. These are strict physical
read orders, not order comparisons of clocks.
All the displayed multipliers have degree at
most two and were covered by (3).

The [3,934 exact fixed-grid determinants](../erk16-width25-fixed-grid-left-masks-one-right/README.md)
now apply to \(Q_0\) with its actual missing
factors, the one right stop (2), and precisely
the necessary subset of the left masks (3).
Indeed \(v\le7\) when \(r=2,h=3\), and
\(v\le8\) when \(r=3,h=2\), as required.
This excludes the zero-deficit branch.

If instead \(h-(5-r)=3\), then \(h=8-r\),
so (1) forces \(v=r+2=8-d_{\max}\).
The missing grid factors already have the
full degree \(d_{\max}\), and the scalar space
has one coefficient. In these same tests
the case \(k=1\) uses only (2) and excludes both
possibilities (\(r=2,v=4\) and \(r=3,v=5\)).
There is no forward carrier or left mask
assumption in this maximal-deficit exclusion.

Finally \(h\ge5-r\) follows from \(U\subseteq\mathcal H\).
Since \(Q_0\) has degree at most \(6-r\) on seven
separate seed labels it is nonzero on at least
\(r+1\), so the nine-sum equality gives
\(h\le8-r\). Thus the only remaining deficits
in this stated original chart are one and two.
