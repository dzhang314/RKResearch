# Rank-two single-clock graph fit: an inactive shared seed label is impossible

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Use original rooted grades and
\(c=A\mathbf1,\ y=1-c,\ N=A^T,\ s=Nb-yb,\ d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ e_t\in E_8,\ \dim L_6=6\), and exactly
seven numerical labels on the nonzero quadratic seed rows.
Take the original extra annihilator direction of \(E_8\)
modulo \(D_6=dK[Y]_{\le5}(y)=L_6\).
Suppose its offseed restriction is nonzero and supported
wholly on the live nonunit zero-seed set \(J\) at one
reflected clock \(\xi\). The offseed fifth \(\lambda\)-read
is nonzero and determined by the original seed polynomial
\(dw=dQ_w(y)\). Suppose its first polynomial rank is two
and \(\xi\) is a seed label with \(Q_0(\xi)=0\) for the
minimal-degree first polynomial \(Q_0\).
Then the chart is impossible. This does not cover an
unshared clock, a different flag, or a stage floor.

## 1. Actual clock marks and the original eight-pool census

The [rank-two marked relation](../erk16-width25-eighth-nine-literal-single-clock-graph-two-shared/README.md)
earns \(f_5=5,f_6=6,f_7=7\), the true affine seed basis
\(Q_0,YQ_0\), with \(\deg Q_0\le4\), and the actual
graph read \(\lambda(Q_0R)=\lambda(Q_0)R(\xi)\).
Thus \(\lambda(Q_0)\ne0\). For a true \(F_5\) lift \(w_0\),
the actual row \(\ell_*=bw_0\) annihilates \(E_{10}\),
as does its first clock mark by the true lift of \(YQ_0\)
and its corresponding extra read.
As in that argument, the shifted row
\[
                   (Y-\xi)bw_0=dR(y),\qquad\deg R\le3       \tag{1}
\]
is supported on the seeds and has its degree bound
from the two same actual \(Y\)-marks. Every seed root
of \(Q_0\) is a root of \(R\), by evaluation at an
original nonzero \(d_i\). The ordinary zero-leakage
pair is
\[
                    Q=(Y-\xi)Q_0,\qquad P=YR ,
\]
of degree at most \((5,4)\). Put \(V=ybQ(y)-dP(y)\).
Its actual unmasked transpose primitive at a true
live zero-seed site is paid by \(L_6=D_6\):
\(\deg(YQ)\le6,\ \deg P\le4\).
No marked primitive of this quintic is assumed.

Let \(m\) be the physical seed count, \(h\) the
compensated nonorigin blind rank with carrier
\(\mathcal H\), and \(M\) the physical support of the
original extra offseed direction. Thus \(M\subseteq J\)
at clock \(\xi\), and no \(M\)-site is the origin by
pure anchoring of \(w_0\). We have \(m\ge14\) by the
zero \(d\)-pools, and \(h\ge3\) by the rank-three
actual seed kernel in \(F_5\), which has zero extra read.
The [seven-fibre argument](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md)
gives \(W=F_7+CF_7=F_8\cap\ker\Theta\) of rank eight,
and all of the physical \(J\)-cluster at \(\xi\) has
at most three sites. Its rank-eight joint trace on
the original seed and \(M\)-read consists of degree
at most four polynomials evaluated at the active seed
labels of \(Q_0\) and at \(\xi\), respectively,
by the actual affine basis and three more clock marks.
If \(r_0\) is the count of those active seed labels,
the trace rank is \(\min(5,r_0+1)\), since \(\xi\)
is not active for \(Q_0\). Its kernel lies in
\(\mathcal H\). Therefore \(r_0\ge7-h\), so there
are at most \(h\) seed roots of \(Q_0\) (also
of \(Q\), because \(\xi\) was already a seed root).

The row \(bw_0\) has zero scalar moments through
degree ten and at most eight numerical labels of
support, so each of its pools is zero. Every active
seed label has seed-only \(b\)-pool zero, because
it is away from \(\xi\) and has the common nonzero
\(w_0\)-read \(Q_0\). Inactive seed rows have zero
\(w_0\)-reads. Thus the paid moments of \(w_0,w_0^2,w_0^3\)
leave only the at-most-three nonzero \(M\)-values.
Vandermonde forces each value pool zero. There is
only one such value (each zero weighted pool needs
two sites), and \(|M|\ge2\) with zero signed
\(b\)-mass.

At most \(24-m-h-|M|\) nonzero \(yb\)-pools receive
any offseed contribution outside \(M\); the rest
are seed-only at roots of \(Q\), of which at most
\(h\) were earned. There are at least eight nonzero
\(yb\)-pools, by the paid weighted Cauchy Gram.
Hence \(8\le24-m-|M|\le8\): it is exactly eight pools,
\(m=14,\ |M|=2\), with all \(h\) seed-root labels
genuinely realized as **seed-only** nonzero pools.
In particular \(\xi\) is such a pool; no retained
offseed site contributes at that label. Every other
original offseed row outside \(M,G,t\) is live with
a distinct pool. The origin is either seed (then
\(Q_0(1)=0\) by pure anchoring, so its seed-root
pool is paid), or such a live contributor. Hence
label \(1\) is genuinely among the eight pools.
The weighted hull moments give \((Y-1)B(Y)\),
where \(B\) is the monic beta Jacobi polynomial of
degree seven.

## 2. The true stopped equations on this grid

All \(h\) seed-only roots divide \(Q_0\), and
\(3\le h\le4\) because \(\deg Q_0\le4\).
The contrast lives among the \(8-h\) distinct
other offseed pools. Unlike a possibly unshared
label, \(\xi\) is already a missing seed root;
it cannot eliminate any of these offseed reads.
If \(h=4\) all four other pools are contrasts,
and \(Q_0\) is proportional to the product of
those four missing grid factors. If \(h=3\),
there are four or five effective contrasts:
the fifth offseed pool can fail to be a contrast
only at the one further possible root of \(Q_0\).
At four, \(Q_0\) is again the product up to scale
of four missing fixed-grid factors. The actual
last unmasked reverse stop pays \(I_{0,a}(YQ)=0\).
It is on a nonendpoint internal label: label \(1\)
either is a seed-root pool, or its offseed row is
the physical origin and cannot be the latest.
Thus the four-contrast cases give the first
contradiction in the pinned
[doubled-missing-root scalar test](../erk16-width25-fixed-grid-doubled-missing-root/README.md),
with its true doubled factor at \(\xi\).

It remains \(h=3\) with all five offseed pools
as contrasts. If \(R=0\), (1) gives \(bw_0=0\)
at seeds outside \(\xi\); at \(\xi\) this also
holds because \(Q_0(\xi)=0\).
Thus \(Q_0,0\) is a genuine ordinary quartic
fit on the seed. Its true contrast is zero on
\(M\) as well, by \(Q_0(\xi)=0\).
The same five effective labels therefore have
the full degree-\((4,3)\) transpose ports and
original hull moments for this pair, giving
the [five-label fixed-grid contradiction](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).

If \(R\ne0\), it has all three missing seed
factors by (1) and hence exact degree three.
Here \(P=YR\) has degree four.
In \(F_4\) the ordinary \(\lambda=0\) trace is
zero: it would have to lie on the genuine base
line \((Q,P)\) but its partner degree would be
at most three, by the true \(Y\)-mark into \(F_5\).
Consequently the whole \(F_4\) seed trace has
rank at most one. If \(f_4=3\), then \(f_3=2\)
and the genuine step gives \(F_4=F_3+CF_3\):
otherwise invariant \(F_3\) pays two outgoing
ranks. A nonzero first trace in \(F_3\) would
gain another independent clock mark and
contradict the rank-one cap at \(F_4\).
Otherwise \(F_4=\mathcal H\) because its
three columns are seed-null and have zero
extra read. Its invariance would then pay
two incoming ranks, again impossible.
Hence \(f_4=4\) and \(\mathcal H\subseteq F_4\).

The remaining fourth trace is an actual lift
of \(Q_0\) itself. To see this, a lift with
first polynomial \(Q_0 S\), \(\deg S\le1\),
has shifted row \((Y-\xi)bw\in E_{10}^\perp\)
for \(w\in F_4\) (because \(bw\in E_{11}^\perp\)).
It is seed-supported by the original offseed
restriction, so its polynomial has degree at
most three by the same two clock marks as in
(1). Its seed values equal \(R S\), by the
chosen actual fifth pair. The compared degree
is at most four; \(R\) of degree three makes
\(S\) constant. This earns an actual
\(w_0\in F_4\) with first polynomial \(Q_0\).

Put \(q(X)=Q(1-X)\) and take the actual
\(w=(Y-\xi)w_0\in F_5\) with ordinary first
polynomial \(Q\) and zero extra read.
Subtract from \(q(c)-w\) the genuine
\(g\in\mathcal H\subseteq F_4\) with its blind
reads. The result is supported only on true
contrasts and possibly the terminal; in
particular both the scalar and pure reads
are zero on \(M\). At the first nonzero
forward contrast the multiplier \(X\) kills
any earlier contrast at numerical zero.
The pure integral correction is in \(F_7\)
since \(q\) is quintic, \(w\) is grade five
and the multiplier is linear. Its read
vanishes at the actual receiver outside
\(M\), because the true \(bF_7\) row has
offseed support only in \(M\).
Writing \(u\) for the reflected clock of
this first nonzero forward contrast, the
genuine left test is \(I_{u,1}((1-Y)Q)=0\).
Together with the true last unmasked
right stop at \(a\), this gives the second
fixed-grid scalar test on the known three
missing factors and the actual affine
quotient of \(Q_0\). The distinct marks
\(u,a\) are both internal, since there are
five true contrasts and the only possible
contrast at forward zero is the original
origin. This finishes the inactive **shared**
seed case in both domains.
