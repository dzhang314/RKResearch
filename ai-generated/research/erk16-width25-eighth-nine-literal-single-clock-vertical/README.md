# A seed-null active fifth column cannot hide at one literal-terminal clock

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over characteristic zero or characteristic
\(103\). Use rooted grades, \(c=A\mathbf1,\ y=1-c,\ N=A^T\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\). Assume \(f_8=9,\ s=0\),
\(e_t\in E_8\) and \(\dim L_6=6\). Let
\[
 E_8^\perp=L_6+K\ell,\qquad L_6=dK[Y]_{\le5}(y),\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(\ell|_{S_0}\ne0\) is supported wholly in \(J\) on
one numerical clock \(\xi\). Assume the space of genuine
fifth seed-polynomials \(dw=dQ_w(y)\), \(w\in F_5\), is
positive. Then **no** seed-null fifth column \(w_0\), with
\(Q_{w_0}=0\), can have a nonzero \(J\)-read. Equivalently
in the active one-clock case the offseed fifth read must
be determined by its original seed trace. With seven seed
labels the positive first-fit hypothesis already follows
from the [one-clock zero-fit exclusion](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md).
No active graph-fit case or other reverse rank is excluded.

## 1. A vertical trace would give an ordinary affine quartic pair

The [rank-six census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the live literal last row with \(y_t=d_t=0\), the
displayed band, and at least seven numerical seed labels.
The [literal fit ranks](../erk16-width25-eighth-nine-literal-offseed-fit/README.md)
give \(f_5=5,f_6=6,f_7=7\) and the two true single clock
advances. The actual row \(dw\) for \(w\in F_5\) annihilates
\(E_8\) and is seed-supported, hence belongs to \(L_6\);
this gives \(Q_w\) through degree five, even without a
second fit on all fifth columns.

Suppose there is such a \(w_0\). For any \(w\in F_7\),
\(bw\in E_8^\perp\), so all its offseed reads are on the
line of \(\ell|_{S_0}\). The actual extra row can thus be
chosen to be \(\ell_0=bw_0\): its seed reads are zero
and its offseed restriction nonzero. Write \(\lambda(w)\)
for the scalar multiplying \(\ell_0\) on \(S_0\).
Each original \(Q_w\) with \(w\in F_5\) has an actual
lift with \(\lambda=0\), by subtracting \(\lambda(w)w_0\),
which changes no seed read. For these lifts \(ybw,y^2bw\)
are seed-supported and annihilate \(E_8\), giving the
ordinary partner \(P_w\) of degree at most four by comparison
on seven seed labels. The partner is unique because its
values on those labels are fixed by the first fit.

The \(Q\)-space of rank \(r>0\) and its first \(Y\)-mark
have rank \(r+1\) through the true \(F_6\) step; the top
polynomial degree increases and comparison through degree
six is injective. Its seed kernel, of rank \(5-r\), is
therefore identical in \(F_5,F_6\) and is clock-invariant.
Paid outgoing gain gives \(r\ge2\). The consecutive
multiples argument of the literal fit proof shows that
the \(Q\)-space has a basis of consecutive multiples of a
smallest-degree polynomial. Choosing each lift with
\(\lambda=0\), its partners are the same consecutive
multiples, by pointwise comparison on the original seeds.
If \(r\ge3\), the lowest pair would be of degree at most
\((3,2)\), contrary to the paid cubic transpose veto.
That port is available here because both the monomial
primitive discrepancies through degree six and
\(N(dY^k)\) through \(k=4\) are in \(L_6\). Thus \(r=2\),
and the base \((Q,P)\) and its first mark are realized
with \(\lambda=0\), with base bounds \((4,3)\).
Its ordinary \(V=ybQ(y)-dP(y)\) has at least five numerical
contrast labels by the same paid weak-four test.

Let \(m\) be the physical seed count, \(h\) the compensated
nonorigin blind rank on \(G=S_0\setminus(J\cup\{o,t\})\),
and \(M=\operatorname{supp}\ell_0\subseteq J\).
The kernel of the first fit on \(F_5\) has dimension three,
and its additional kernel under \(\lambda\) has dimension
two and is contained in the blind carrier \(\mathcal H\).
Thus \(h\ge2\). The original origin is not a member of \(M\)
by pure anchoring. All \(M\)-clock values equal \(\xi\).

## 2. Remove the signed cluster from both kinds of port

There are at most three physical sites in \(M\).
For exactly seven seed labels, this is the
[actual one-clock cluster bound](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md)
from the rank-eight fibre kernel and its rank-one
cluster read. If there are at least eight seed labels
then \(m\ge15\): for at most fourteen labels the
individual signed pools force two physical rows per label,
and otherwise the label count itself suffices.
The original roles then provide at most \(24-m-h\le7\)
nonseed, nonblind, nonterminal rows. Since the original
ordinary \(V\) has at least five numerical labels and
the \(M\)-rows can contribute only one of them, there can
be at most three \(M\)-rows in this case too.

All nonzero \(b_i(w_0)_i^k\) are supported on \(M\).
The pure products at \(k=1,2,3\) are paid (maximal grade
fifteen), giving the three zero moments of the nonzero
\(w_0\)-values there. Vandermonde separation on at most
three nonzero values forces their separate \(b\)-pools
zero. Each distinct nonzero value requires at least
two physical rows, so there is exactly one such value
and \(M\) has size two or three with zero \(b\)-mass.
In particular \(\ell_0\) is proportional to the physical
row \(b_M\) equal to \(b\) on \(M\) and zero elsewhere.

The actual row \(\ell_0=bw_0\) belongs to \(E_{10}^\perp\)
by the paid product of grades five and ten, at size
sixteen. Thus \(N\ell_0\in E_9^\perp\subseteq E_8^\perp\).
Its offseed restriction is a multiple of \(\ell_0|_{S_0}\).
At the physically latest member of \(M\), strictness makes
the \(N\ell_0\) read zero because \(\ell_0\) has no support
anywhere later. That member has nonzero \(\ell_0\)-read,
so the multiple is zero. Therefore
\[
                              (N b_M)|_{S_0}=0 .                \tag{1}
\]
This does not assume that either individual physical
column of \(A\) is silent.

Let \(V_{\rm eff}\) be \(V\) with its actual entries on
\(M\) set to zero. The removed vector is \(\xi Q(\xi)b_M\).
Every scalar multiplier at that clock is constant, so
its ordinary contrast moment is zero by zero mass and
its transpose read at every \(J\)-site is zero by (1).
Thus the true effective support receives the **same**
original scalar moments and stopped reverse primitives,
even if a removed contrast is physically later than the
effective stop. The paid cubic/weak-four scalar
ingredients therefore force at least five distinct
effective numerical labels: a hull on at most three
would contradict the paid weight-\(Y\) Cauchy Gram;
at four use the genuine last unmasked and prior masked
ports with the paid hull moments, as in the
[weak-four exclusion](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md).
Their inputs depend only on the effective moment and
transpose laws, not on confusing \(V_{\rm eff}\)
with an individual physical column of the tableau.

## 3. The many-seed branch is saturated after this removal

With at least eight numerical seed labels the physical
count now gives \(m+h+|M|+5+1\le25\). Since \(m\ge15\),
\(h\ge2,\ |M|\ge2\), equality is forced with
\(m=15,\ h=2,\ |M|=2\), and five distinct physical
effective contrasts. The origin is seed or effective
contrast (it is not in \(M\)). If seed, \(Q(1)=0\) by
the actual compensated pure anchor. The original three
effective reverse stops and the six effective hull moments
give the [root-one scalar exclusion](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
If a true effective contrast, its numerical label \(1\)
and the four distinct other internal labels give the
[reverse-only \(103\)](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
scalar systems. In either case there is no further
forward-mask assumption.

## 4. Exactly seven seed labels force the fixed eight-pool grid

Now \(W=F_7+CF_7=F_8\cap\ker\Theta\) has dimension
eight from the genuine signed seed fibres and
the nonzero offseed part of the extra row. The clock
span has seed trace \(Q\) times evaluations through
degree four, using the actual affine basis.
At every live nonunit offseed row outside \(M\),
\(W\) is zero by the actual \(bw\)-line on \(F_7\) and
one further clock mark. On \(M\) its reads are constant
since \(\ell_0\) is proportional to \(b_M\).
The indicator \(z=\mathbf1_M\) is anchored and
zero-mass; hence the seed kernel of \(W\) is supported
in the carrier \(\mathcal H+Kz\): subtract the
actual constant group read, then the remaining column
is zero at origin and seed, has zero live offseed
reads and zero mass. Its kernel rank is at most \(h+1\).
Writing \(r_0\) for the number of seed labels with
\(Q\ne0\), this gives \(\min(5,r_0)\ge7-h\), so at
most \(h\) of the seven numerical seed labels are roots
of \(Q\).

There must be at least eight nonzero \(yb\)-pools.
All \(M\)-weights sum to zero at their common clock.
At most \(24-m-h-|M|\) nonzero pools can get an
offseed contribution outside \(M\), by the disjoint
physical role count. The remaining nonzero pools must
be seed-only at roots of \(Q\), by \(ybQ=dP\) on the seeds
and their zero signed pools. At most \(h\) of those
are available. Thus \(8\le24-m-|M|\le8\), using
\(m\ge14\) and \(|M|\ge2\). In particular \(m=14,\ |M|=2\);
every counted nonseed/nonblind/nonterminal/non-\(M\) site
must contribute a genuinely nonzero numerical pool at a
distinct label, and all \(h\) seed roots of \(Q\) are
seed-only nonzero pools. No hidden further live row is
introduced in this count.

The original label \(1\) is among the eight nonzero pools.
If the physical origin is seed, pure anchoring gives
\(Q(1)=0\) and every seed root was paid as a seed-only
pool. Otherwise it is one of the counted live offseed
rows, since it is not in the blind carrier support,
terminal or \(M\), nor can it be an extra dead row in
the equality count. Its pool is nonzero. The original
ordinary \(yb\) hull is therefore \((Y-1)D(Y)\), with
\(D\) the fixed monic degree-seven Jacobi polynomial for
weight \(Y(1-Y)\) by the seven paid weighted moments.

The number of effective contrasts is five or six, since
at most \(8-h\le6\) of the eight pool labels are offseed.
Their labels are distinct in the original physical rows.
Use their genuine hull with powers through degree
\(10-v\) at \(v\) effective labels. These are true
contrast moments after removing \(M\) by (1).
On the fixed ordinary quadrature at \(0,1\) and the
seven \(D\)-roots, the endpoint terms are killed by
\(Y\) and by \(Q(1)Z_v(1)=0\): at a seed or offcontrast
origin \(Q(1)=0\), and a true effective contrast origin
is a root of \(Z_v\). Interpolation gives the
same unused-node factors of \(Q\) as in the
[fixed-grid arithmetic](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
The two unmasked latest and one prior masked effective
ports are paid by (1). The cited five-label and both
six-label scalar checks now apply, with no distinction
between actual place ordering and numerical ordering.
This contradicts the vertical hypothesis in both domains.
