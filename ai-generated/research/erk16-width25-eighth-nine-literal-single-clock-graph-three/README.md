# Seven seed labels: the active graph fit cannot have rank three

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Use original rooted grades, \(c=A\mathbf1\),
\(y=1-c,\ N=A^T,\ s=Nb-yb,\ d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ e_t\in E_8,\ \dim L_6=6\), and exactly
seven numerical labels on the physical quadratic seed rows.
As usual
\[
 D_6=dK[Y]_{\le5}(y),\qquad E_8^\perp=D_6+K\ell,\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(\ell|_{S_0}\ne0\) is supported wholly on one
live \(J\)-clock \(\xi\). Write
\[
  dw=dQ_w(y),\qquad (bw)|_{S_0}=\lambda(w)\ell|_{S_0}
                                                      \quad(w\in F_5).
\]
Assume the one-clock read \(\lambda\) is nonzero
and is determined by \(Q_w\): a seed-null fifth column
has no such read. Then the first polynomial space
cannot have rank three. The rank-two active graph,
the many-seed chart, seed-only and different reverse
flags are not asserted closed.

## 1. The graph relation earns an ordinary affine quartic

The [rank-six backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(L_6=D_6\), and the [literal double jump](../erk-written-even-literal-all-fields/README.md)
applies to the live terminal \(y_t=d_t=0\). Thus
\(f_5=5,f_6=6,f_7=7\), with the genuine two single
advances \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\) by the
[paid Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean).
The original paid product \(dw\) for \(w\in F_5\)
annihilates \(E_8\) and vanishes offseed, hence is in
\(D_6\). The row \(bw\) annihilates \(E_8\) even for
\(w\in F_7\), so its offseed part is the indicated
single line. In particular the \(J\)-read outside its
physical support \(M=\operatorname{supp}(\ell|_{S_0})\)
is zero through \(F_7\).

The first-fit polynomial space \(\mathcal Q\), of rank
three, and its once-marked space \(\mathcal Q+Y\mathcal Q\)
have ranks three and four. The top polynomial degree
increases on the seven separated seed labels, and the
actual pure advance permits only one new rank. Hence
every lower-degree polynomial in \(\mathcal Q\) has its
\(Y\)-mark still in \(\mathcal Q\), and leading-term
cancellation gives the consecutive basis
\[
                       \mathcal Q=Q_0 K[Y]_{\le2},\qquad
                                  \deg Q_0\le3 .
\]
The augmented space of the seed polynomial and
\(\lambda\) has rank three at \(F_5\) by hypothesis
and at most four at \(F_6\) by the actual one-step
rank. Its seed projection already has rank four,
so it still has no independent extra coordinate.
As the \(Y\)-mark multiplies \(\lambda\) by \(\xi\),
it follows successively on the graph basis that
\(\lambda(Q_0 R)=\lambda(Q_0)R(\xi)\) for \(\deg R\le2\).
In particular \(\lambda(Q_0)\ne0\), and the ordinary
no-leakage seed fits have genuine basis
\[
                           Q=(Y-\xi)Q_0,\qquad YQ .
\]

For their true lifts the offseed \(yb\) and \(y^2b\)
products vanish, so the ordinary second fits have
degree at most four, by the same marked comparison
as in the [literal offseed reads](../erk16-width25-eighth-nine-literal-offseed-fit/README.md).
Comparison on the original seed labels gives the
partners \(P,YP\) with \(\deg P\le3\).
Thus the actual ordinary contrast \(V=ybQ(y)-dP(y)\)
has quartic/tertiary pair \((Q,P)\).
Its true transpose primitives on \(J\) are paid by
\(L_6=D_6\), as are all signed contrast moments with
multiplier degree at most ten. The paid scalar cubic
veto requires at least one of the base degrees to
saturate, and the weak-four veto gives at least five
numerical contrasts. Since \(Q(\xi)=0\), these
are all away from the physical region \(M\).
Neither the first fit \(Q_0\) nor its offseed reads
are used as an ordinary \((Q,P)\)-contrast.

## 2. The actual shared region yields exactly eight output pools

Let \(m_s\) count physical seeds, \(h\) be the
compensated nonorigin blind rank on
\(G=S_0\setminus(J\cup\{o,t\})\), and \(\mathcal H\)
the corresponding zero-mass carrier.
The graph kernel on \(F_5\) has seed rank zero,
zero \(J\)-read and dimension two, so \(h\ge2\).
The seven signed fibre tests give \(m_s\ge14\),
and the rank-eight \(W=F_7+CF_7=F_8\cap\ker\Theta\)
by the [one-clock fibre argument](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md).
In particular the whole \(J\)-cluster at \(\xi\)
has at most three physical sites. Only the true
\(M\)-support has a nonzero read under a \(Q_0\)-lift.

The actual \(W\) seed trace and extra \(J\)-read are
\(Q_0(\alpha)R(\alpha)\) at each seed label \(\alpha\)
and the original \(Q_0\)-lift's \(M\)-read times
\(R(\xi)\), respectively, for \(\deg R\le5\).
This uses the actual \(F_5\) fit and three more
clock marks. The common kernel is in \(\mathcal H\).
If \(r_0\) counts seed labels active for \(Q_0\),
the joint trace rank is \(\min(6,r_0)\) if \(\xi\)
is an active seed, and \(\min(6,r_0+1)\) otherwise,
by Vandermonde. This rank is at least \(8-h\).
Consequently the ordinary \(Q=(Y-\xi)Q_0\) has at
most \(h\) roots on seed labels: if \(\xi\) is active
for \(Q_0\), it adds one root to at most \(h-1\);
otherwise it adds no additional seed root.

Choose a genuine \(Q_0\)-lift \(w_0\in F_5\), with
its nonzero \(M\)-read. Its \(bw_0\) moments through
degree ten all vanish. There are at most eight
different numeric labels that can contribute
(seven seeds and \(\xi\)), so every such
\(bw_0\)-pool separately vanishes by interpolation.
At each active seed label outside \(\xi\), the
ordinary seed-only \(b\)-pool therefore is zero:
its \(w_0\) values are the same nonzero \(Q_0(\alpha)\).
At a nonactive label all powers of \(w_0\) on its
seeds are zero. The actual three pure products
\(b^T(w_0^k)=0\), \(k=1,2,3\), then determine the
following original pooled alternatives.

* If \(\xi\) is **not an active seed**, the only
  contributions to these three zero moments not
  already zero in seed pools are the original
  \(M\)-entries. They have at most three nonzero
  \(w_0\)-values. The moment Vandermonde system
  forces each distinct-value \(b\)-pool to be zero.
  Each needs at least two rows, so \(M\) has size
  two or three, with one common nonzero value and
  zero total \(b\)-mass. At most \(24-m_s-h-|M|\)
  numerical output pools can receive offseed
  contribution outside \(M\). The other nonzero
  \(yb\)-pools are seed-only at roots of \(Q\), of
  which at most \(h\) were earned. There must be
  at least eight nonzero \(yb\)-pools. Thus
  \(8\le24-m_s-|M|\le8\), so \(m_s=14,\ |M|=2\)
  and there are exactly eight such pools.
* If \(\xi\) **is an active seed**, a pool not
  receiving offseed contribution outside \(M\)
  is either seed-only at a root of \(Q\), or is
  at \(\xi\), itself one of those at most \(h\)
  seed roots. The same upper bound
  \(24-m_s-|M|\) implies \(|M|\le2\).
  Now the only \(w_0\)-moments not already zero are
  on \(M\) and the one aggregated seed-only weight
  at \(\xi\), on which \(w_0=Q_0(\xi)\ne0\).
  On these at most three nonzero values the same
  three moment equations force every value pool
  zero. In particular the sum of the aggregate
  seed weight and all \(M\)-weights is zero.
  A nonzero pool at \(\xi\) must therefore get a
  contribution from outside \(M\). The bound on
  the remaining exclusively seed pools is now
  \(h-1\) (exclude \(\xi\)). This gives
  \(8\le23-m_s-|M|\le8\), hence \(m_s=14,\ |M|=1\)
  and exactly eight pools. The single \(M\)-read
  of \(w_0\) equals the two seed reads at \(\xi\):
  their pooled seed weight is the negative of its
  nonzero weight, and the first moment across them
  compares their two values. This equality is at
  the original physical sites, not on a fused row.

In both cases equality of the pool count means every
available offseed physical contributor outside
\(M,G,t\) is live and gives a distinct nonzero pool,
and all the counted seed roots are actual seed-only
nonzero pools (except \(\xi\) in the active case).
The physical origin cannot be in \(M\) by the pure
anchor on \(w_0\). If it is seed, \(Q_0(1)=0\)
and in the active case \(\xi\ne1\); hence its seed
root is among the just-paid seed-only pools.
If it is outside the seed, it is one of those live
offseed contributors. Thus label \(1\) is a genuine
pool, and the eight-pool hull is \((Y-1)B(Y)\),
with \(B=J_7\) for beta weight \(Y(1-Y)\), by the
seven actual weighted order moments. The same internal
root grid is obtained in forward orientation, since the
beta weight is symmetric under \(X\mapsto1-X\).

Every ordinary \(V\)-contrast is at one of the
distinct offseed pools outside \(M\). Let \(v\) be
their number. Their true hull tests and the genuine
ordinary quadrature on \(0,1\) and the \(B\)-roots
give the unused-node factors of \(Q\), as in the
[exact fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
The endpoint \(1\) has zero residual contribution
whether \(Q(1)=0\) or it is an actual contrast-hull
root. The three reverse stops are exact.
Therefore \(v=5,6\) are excluded by the same
five-label and six-label scalar ranks. There cannot
be more than seven contrasts by the original role
count. Equality \(v=7\) needs the active seed on
\(\xi\), \(m_s=14,\ h=2,\ |M|=1\), and all physical
roles occupied:
\[
                       14+2+1+7+1=25.
\]
Here the origin is seed or true contrast.
The marked cluster \(\xi\) is not itself a pool:
the seed and \(M\) have cancelling net weight there,
and no other offseed row can occur at that label,
because all others are effective contrasts.

## 3. True left stops when there are seven effective contrasts

In this last chart the seed kernel at \(F_5\) is
\(\mathcal H\), of rank two. The \(F_4,F_3\) first
degrees are at most four and three by comparing the
actual \(Y\)-marks on seven seed labels.
On their \(\lambda=0\) subspaces the ordinary paired
degree bounds refine to \((4,3),(3,2)\), respectively,
by the same mark comparison, since a marked
\(\lambda=0\) column remains so. The \(\lambda=0\)
first-fit plane in \(F_5\) is spanned by \(Q,YQ\),
and one degree of \((Q,P)\) saturates as proved.
Thus the \(\lambda=0\) first-fit space of \(F_4\) is
at most the base line. That of \(F_3\) is zero by
the cubic veto.

If \(f_4=4\), the \(F_4\) seed rank is at most two
(one extra \(\lambda\) coordinate and the base line)
and at least two because the seed kernel is at most
rank two. Hence \(\mathcal H\subset F_4\) and there
is an actual fourth lift of \(Q,P\) with \(\lambda=0\).
Its quartic compensated mask vanishes at \(\xi\):
both its genuine lift and its scalar model are zero
there. Its possible last support is terminal, never
a causal predecessor. This gives the standard two
left outer tests at a true contrast origin (first
nonzero contrast masked by \(X,X^2\), with corrections
in \(F_7\)), so the fixed-grid seven-label rank test
applies. At a seed origin \(Q(1)=0\); the same
actual mask gives the two forward cubic stops,
using the first true contrast and the first different
one, ruling out that origin as well.

It remains \(f_4=3\), which forces \(f_3=2\).
If \(F_3\) had no seed trace yet it would be all of
the invariant rank-two \(\mathcal H\), contradicting
the paid outgoing two-rank gain at grade three.
Its seed rank is then one, with an actual lift
\(\widehat w\in F_3\) of \(\widehat Q=Q_0R\),
\(\lambda(\widehat w)\ne0\). The true single step
has \(F_4=F_3+CF_3\) by the same outgoing gain.
The marked column \((Y-\xi)\widehat w\in F_4\) has
\(\lambda=0\) and paired fit \((QR,PR)\); for the
partner this follows by comparing on the seven
physical seed labels (degrees at most five).
Because at least one base degree saturates and the
ordinary \(F_4\) bounds are \((4,3)\), \(R\) must be
constant. Thus there is a genuine \(w_0\in F_3\)
lifting **the base cubic** \(Q_0\). It has the same
\(M\)-read as any fifth base lift by the graph
relation; Section 2 identified that read with
\(Q_0(\xi)\) on the actual cluster. Also
\(U=F_3\cap\mathcal H=F_4\cap\mathcal H\) is a
clock-invariant line, by this single clock advance.

Write \(q_0(X)=Q_0(1-X)\), \(\chi=1-\xi\), and choose the
compensated \(g\in\mathcal H\) with the blind reads
of \(q_0(c)-w_0\). The column \(q_0(c)-w_0-g\) is zero
at the seed, blind and \(M\)-rows. It is supported
only on true contrast sites and possibly the physical
terminal. In particular the signed seed-and-live
cluster at \(\xi\) does not enter a forward input.
Let \(\eta\) be the actual scalar of \(C\) on
\(\mathcal H/U\). The multiplier \(X-\eta\) sends
the compensated blind part into \(U\).
For every multiplier \(R\) of degree at most three
divisible by \(X-\eta\), the blind advance lies in
\(F_4\), and the scalar primitive minus the
actual advance of \(R(c)(q_0(c)-w_0)\) lies in \(F_7\).
Indeed \(q_0\) has degree at most three and \(w_0\)
has grade three. These corrections have zero read
at each actual contrast site: it is off \(M\) and
the true read of \(bF_7\) there is zero.

If the original origin is a contrast, take \(u\) as the
first nonzero contrast clock and mask it by
\(X(X-\eta),X^2(X-\eta)\). Both kill the earlier
origin and all other possible supported inputs are
later. For \(D_j=I_{0,u}(X^j q_0)\) this yields
\(D_2=\eta D_1,\ D_3=\eta D_2\). At a seed origin
use \(u\) at the first contrast and also \(X-\eta\),
earning \(D_1=\eta D_0\). Let \(z,b\) be the last and
previous original forward contrast clocks. The original
reverse tests at \(z,b\) are two unmasked and one
masked on the true \(Q=(Y-\xi)Q_0\), that is, on
\((\chi-X)q_0\) in forward orientation.

If the origin is seed, \(q_0(0)=0\) by pure anchoring.
If the origin is a true contrast, the one unused
internal beta root \(m\) divides \(q_0\): it divides
\((\chi-X)q_0\) by the actual grid moments and
\(\chi\) is not a grid clock. Thus the new
[fixed-grid shared-clock cubic test](../erk16-width25-fixed-grid-shared-clock-cubic/README.md)
has every original input, including the correct
choice \(m=0\) or unused internal root and the
strictly distinct marked clocks \(u,z,b\).
This finishes the seven-label graph rank-three
case in characteristic zero and \(103\). It makes
no claim for a genuine graph of rank two or for
the higher-count seed cases.
