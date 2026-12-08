# A shared dense marker cannot use an interior fixed root

**Theorem.** Retain the dense noncore,
one-clock two-escape real ordinary
width-nineteen ERK12 chart with
\(\zeta\ne0\). By the
[dense unshared marker exit](../erk12-nineteen-aligned-five-seven-two-escape-dense-unshared-marker-exit/README.md),
its genuine nonzero affine marker \(Q\) has
a root shared with \(F=XD_5\).
That root cannot be an interior root of
\(D_5\). Equivalently the only remaining
dense single-clock noncore marker has
\[
                              Q(X)=q_0X,\qquad q_0\ne0 .
\]
The entire complementary dirty case and
the dense constant, unshared and interior
shared markers are thus excluded. The
unrestricted real ERK12 interval remains
**19--20**. This is a written exact
original-coordinate and moment proof,
not a native Lean certificate.

## 1. The saturated ordinary clean pools

Use the [dense dirty head theorem](../erk12-nineteen-aligned-five-seven-two-escape-dense-dirty-head-polynomial/README.md):
\[
 \begin{gathered}
 F=PR_4+QS_5,\quad F(c)-e_{19}=dR_4(c)+wQ(c),\\
 d\odot w=dS_5(c),\quad
 Bd=\lambda h,\quad
 g\odot d=\gamma h+gP(c)+\zeta Bw,\quad \zeta\ne0 .
 \end{gathered}
\]
Here \(P\) is the actual uniform
nonzero dirty fit. The row \(Bw\)
has at least eight distinct numerical
nonzero pools, which are sums from clean
sites alone: dirty contributions to
the pools are zero. Literal origin
and terminal are clean with \(w=0\).
For \(\lambda=0\), also \(h\odot d=0\)
and exactly eight physical sites are
dirty. For \(\lambda\ne0\), the
[dense raw census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-dirty-complement/README.md)
has seven distinct off-\(h\)-clock
raw dirties and at least two further
\(h\)-active dirty positions. In either
case \(h\ne0,\ h\mathbf1=0\) and it
has one clock \(a\ne1\).

Suppose \(Q\) shares the interior root
\(\eta\in Z(D_5)\). In particular
\(\eta\ne0,1\) and \(Q(0)\ne0\).
Every clean nonterminal physical peer
at clock zero has \(w=0\) by its
actual marker.

If \(\lambda\ne0\), at most ten
physical sites are clean; removing
origin and terminal leaves at most
eight possible nonzero clean-head
contributors. Thus there are exactly
eight nonzero pooled labels, all
eight eligible physical contributors
are distinct clocks and have nonzero
individual \(Bw\)-reads, and exactly
nine physical positions are dirty.

If \(\lambda=0\), eleven sites are
clean and removing origin and terminal
leaves nine. At least two \(h\)-active
clean peers share the clock \(a\).
If \(a\ne0\), two of the nine share
one numerical clock. If \(a=0\), at
least one of the nine is a zero-clock
clean with \(w=0\). Hence there are
at most eight distinct nonzero pools,
so exactly eight are required here
also. In this saturated census an
interior clean host at \(\eta\) must
have a nonzero ordinary head pool:
if \(a\ne\eta\), its occurrence as a
zero-pool label would use one further
physical slot besides the already
charged \(h\)-clock repetition or
zero weight. If \(a=\eta\), the at
least two required clean peers at
that label would instead both fail
to contribute a nonzero pool, again
leaving at most seven. These
conclusions remain valid when one
of the clean labels is a numerical
unit copy of literal terminal, since
terminal itself has zero head read
and \(a\ne1\).

In particular, in either orientation,
if an interior host has any clean
peer it carries a nonzero \(Bw\)-pool.
There is then exactly one clean
physical host peer, except when
\(\lambda=0,\ a=\eta\).
In that exceptional case there are
exactly two clean host peers, and
both are \(h\)-active: three or more
would leave at most seven distinct
nonzero ordinary head pools.
The zero pooled nonzero row \(h\)
on the two peers is a contrast, and
the genuine pairing \(hw=0\) forces
their \(w\)-reads equal.
Thus in every interior-host case
all its actual clean peers have one
common head value.

## 2. The host cannot be unused unless its complementary polynomial vanishes there

First consider \(R_4(\eta)\ne0\).
The polynomial identity at \(\eta\)
then gives \(P(\eta)=0\).
Hence no dirty can have this clock:
the actual nonzero dirty fit is
\(P(c_i)\).
At every clean peer there the
coupling gives
\[
                     \gamma h_i+\zeta b_iw_i=0 .
\]
Its pooled \(h\)-weight is zero
on that label, so its ordinary head
pool is zero, impossible for an
occupied interior clean label by §1.
Consequently \(\eta\) has no actual
physical peer at all.

We now use precisely the clean
kernel argument of the
[dense unshared marker proof](../erk12-nineteen-aligned-five-seven-two-escape-dense-unshared-marker-exit/README.md).
Its polynomial span is still true:
\(QP_4+R_4P_1=P_5\), because
\(R_4(\eta)\ne0\) and \(Q\) is affine
with root \(\eta\). Here \(P_j\)
denotes the scalar polynomials of
degree at most \(j\).
Although \(Q\) shares a fixed root,
it is now nonzero at **every actual
clean site**, because its root is
unoccupied. Those two facts are all
the hypotheses needed by the earlier
construction: for any \(H\in P_5\)
an actual \(E_6\) column vanishes
on all dirty and literal terminal
and has read \(P(c_i)H(c_i)/Q(c_i)\)
on each nonterminal clean.
The two further clock marks and
\(gE_8=0\) therefore force the pooled
clean \(b_iw_i/Q(c_i)\)-weights to
have their first eight moments
zero. The pooled \(h\)-term again
vanishes, and all divisions are at
actual nonzero clean \(Q\)-values.
By the nonzero head and Vandermonde
there must be at least nine distinct
nonzero ordinary clean-head pools,
contrary to the exact eight in §1.
Thus \(R_4(\eta)\ne0\) is impossible.

## 3. A localized genuine column excludes the remaining occupied host

Now \(R_4(\eta)=0\), so polynomial
division gives \(R_4=Q R_0\) with
\(\deg R_0\le3\).
Also \(F=Q G\), where \(G\) has
degree five, \(G(1)=1/Q(1)\ne0\),
and \(G(\eta)\ne0\) because \(F\)
has a simple root at \(\eta\).
From the scalar polynomial identity
we have \(G=P R_0+S_5\).
Consider the actual column
\[
        z=G(c)-dR_0(c)-w-G(1)e_{19}.                          \tag{1}
\]
It belongs to \(E_6\), since the
first three terms are in \(E_5\)
and \(e_{19}\in E_6\) from the
genuine marker.
At each actual dirty, including
a dirty at \(\eta\), the polynomial
identity \(G=P R_0+S_5\) gives
zero in (1).
At every nonterminal clean with
\(Q(c_i)\ne0\), the actual marker
gives \(w_i=G(c_i)\), so (1) is
also zero. Literal terminal was
explicitly subtracted. Thus \(z\)
is supported entirely on the actual
clean physical peers of \(\eta\),
with read \(G(\eta)-w_i\).

The scalar model of \(z\) is
\(G-G(1)F\): the \(d,w\) terms
are genuinely pure, and the
literal terminal axis has scalar
model \(F\) by the original
marker. The positive seven-node
Lobatto rule on the roots of \(F\)
and the endpoint 1 is exact for
this degree-at-most-six polynomial.
At its nodes other than \(\eta\)
the polynomial is zero, including
the endpoint 1 by construction.
At \(\eta\) it equals \(G(\eta)\).
Hence the genuine ordinary pairing
gives
\[
                        bz=\omega_\eta G(\eta)\ne0 ,          \tag{2}
\]
where \(\omega_\eta>0\) is the
known fixed Lobatto weight.
This proves that the actual host
is occupied by a clean peer,
without assuming it initially.

By the saturated census of §1
all actual clean host peers have
one common \(w\)-read. Therefore
\(z\) has a common value there and
(2) makes this value nonzero.
Since \(z\in E_6\subset E_8\),
the genuine \(gz=0\) implies
that the sum of \(g_i\) over
the clean host peers is zero.
The sum of \(h_i\) over exactly
these peers also is zero: for
\(\lambda=0\) all \(h\)-active
positions are clean and its one
clock has zero pool; for
\(\lambda\ne0\) none is clean.

Sum the actual coupling over
these clean peers. Both the
\(gP(\eta)\) and \(\gamma h\)
parts are zero, so their total
\(Bw\)-read is zero because
\(\zeta\ne0\). The dirty part
of the ordinary head pool is
already zero. This contradicts
the nonzero pool forced at this
occupied interior host by §1.

We have covered both possibilities
for \(R_4(\eta)\), including any
relative root of the dirty fit
and both ordinary image coefficients.
The only remaining shared root
of \(Q\) with \(F=XD_5\) is
therefore the numerical origin.
No further conclusion for that
case or for the unrestricted
stage interval is asserted.
