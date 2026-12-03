# The many-label active rank-two graph is impossible

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
characteristic \(103\). Use pure and full spaces \(F_j,E_j\)
in rooted grades (size minus one), and original reflected
monomial flags \(L_j\). Put
\[
         c=A\mathbf1,\quad y=1-c,\quad N=A^{\mathsf T},
             \qquad s=Nb-yb,\qquad d=2N(yb)-y^2b ,
\]
and let \(Y\) denote multiplication by \(y\). Assume \(f_8=9\),
\(s=0,\ e_t\in E_8,\ \dim L_6=6\), and at least eight
distinct numerical labels on the physical nonzero-\(d\) rows.
Write
\[
 D_6=dK[Y]_{\le5}(y)=L_6,\qquad E_8^\perp=D_6+K\ell,\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(M=\operatorname{supp}(\ell|_{S_0})\) is nonempty
and wholly inside \(J\) at one numerical clock \(\xi\).
Suppose the original fifth polynomial fit \(dw=dQ_w(y)\)
has rank two, and the offseed \(bw\)-read in \(F_5\) is
nonzero and is determined by \(Q_w\). Then this original
chart is impossible in both stated domains. In particular
the proof does not assume vanishing signed seed pools at
fifteen or more labels. It does not cover the seed-only
or different reverse-rank cases.

## 1. Earn the approximate descended row and the exact original ports

The [offseed fibre debit](../erk16-width25-eighth-nine-offseed-fibre-debit/README.md)
gives at least fifteen nonzero signed \(d\)-pools in this
at-least-eight-label chart. In particular the numerical
seed count \(n\) and physical seed count \(m\) satisfy
\(m\ge n\ge15\). No signed pool is discarded.

The [rank-six census](../erk16-width25-eighth-nine-backward-census/README.md)
and the literal double jump give \(b_t\ne0,\ y_t=d_t=0\)
and \(f_5,f_6,f_7=5,6,7\), with the true single clock
advances \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\).
The first section of the
[original rank-two marked proof](../erk16-width25-eighth-nine-literal-single-clock-graph-two-shared/README.md)
uses only degree-six separation on *at least* seven labels
to earn the affine basis \(Q_0,YQ_0\) with \(\deg Q_0\le4\).
The augmented seed-and-extra-read trace remains a graph
on \(F_6\), since the seed rank alone gains one. Thus the
two \(F_5\) lifts \(w_0,w_1\) have offseed coefficients
\(\lambda_0,\xi\lambda_0\) with \(\lambda_0\ne0\), and
\(bw_1=Ybw_0\) at all actual sites. In particular the
second and third \(bw_0\) marks are \(bYw_1\) and
\(bY^2w_1\) from \(F_6,F_7\).

Consequently \(T=(Y-\xi)bw_0\) and its first two
\(Y\)-marks belong to \(D_6\): they annihilate \(E_8\)
by the actual paid products and are seed-supported.
Comparison through degree six gives \(T=dR(y)\) with
\(\deg R\le3\). Write
\[
 R=(Y-\xi)S+\rho,\qquad \deg S\le2,\qquad
 \nu=bw_0-dS(y).
\]
As in the
[rank-three singleton descent](../erk16-width25-eighth-nine-literal-single-clock-rank-three-singleton/README.md),
these are actual original rows satisfying
\[
                \nu\in E_{10}^\perp,\qquad
                            (Y-\xi)\nu=\rho d .               \tag{1}
\]
There is no division by a physical \(Y-\xi\). Indeed
\(bw_0\) has the paid cost \(5+10+1=16\), and
\(dS\in E_{11}^\perp\) since \(d\) annihilates \(E_{13}\).
Equation (1) extends the scalar moments of \(\nu\)
through degree fourteen: its constant moment is zero,
and each next one uses the previous moment and a
signed \(d\)-moment through degree thirteen.

Put \(Q=Q_0\), which is nonzero, and form the original
effective row
\[
                         V=Y(bQ(y)-dS(y)-\nu)=Yb(Q(y)-w_0).
\]
It vanishes on seeds and is supported on \(J\).
Outside \(M\) its actual value is \(y_i b_i Q(y_i)\).
On \(M\) it need not initially vanish. For \(\deg B\le10\)
its scalar test is exactly \(I_{0,1}(YQB)\):
the \(dYS\) term pays through degree \(1+2+10=13\),
and the \(\nu\) term pays through degree eleven by (1).
For true right tests of degree \(\deg B\le1\) one has
\[
       (N(B(y)V))_i=b_i I_{0,y_i}(YQB)
                                       \qquad(i\in J\setminus M). \tag{2}
\]
Indeed \(\deg(YBQ)\le6\), \(\deg(YBS)\le4\), so the
ordinary two discrepancies are in \(L_6=D_6\) by the
[paid physical flag laws](../erk16-paid-physical-weak-ingress/README.md).
For the extra row, put \(P=YB\). Then \(P(Y)\nu\) is \(P(\xi)\nu\)
plus \(d\) times a polynomial of degree at most one
by (1). It annihilates \(E_{10}\); thus its actual
transpose is in \(E_9^\perp\subseteq E_8^\perp\),
whose offseed restrictions vanish outside \(M\).
This establishes (2) even if some nonzero cluster
entries of \(V\) occur physically later.

## 2. Bound the actual cluster and handle one or two sites

Let \(h\) be the rank of the compensated zero-mass
carrier on the nonorigin, nonterminal, zero-\(d\),
\(yb\)-zero rows and the terminal. The seed kernel
of \(F_5\) has rank three, has zero offseed read
by the graph condition, and is anchored and
zero-mass. Thus \(h\ge3\). The original \(w_0\)
is nonzero at every physical site of \(M\), so
the pure origin is not in \(M\).

There are at least four numerical labels with
nonzero **pooled** \(V\). Otherwise the hull of
at most three such labels times powers through
degree seven yields a Cauchy Gram contradiction
for \(Q\) times that hull, using the just-paid
moments. The physical supports can supply at most
\(24-m-h-|M|\) distinct labels outside \(M\) and at
most one additional label at \(\xi\). With \(m\ge15\)
and \(h\ge3\) this gives \(|M|\le3\).
This is an original width count; the sites of \(M\),
the physical seeds, the blind sites, and the literal
terminal are disjoint.

We will also use the following stopped-port fact.
If there is no effective contrast on \(M\), or if
it is removed without changing the scalar tests and
(2), the effective contrast on \(J\setminus M\)
must have at least five numerical labels. At exactly
four the seven hull moments and the two latest
unmasked tests give the
[paid low-degree weak-four veto](../erk16-paid-low-degree-weak-ports/README.md)
when \(\deg Q\le3\). At degree four, the additional
test with multiplier \(Y-a\) at the latest contrast
of a different clock from the last clock \(a\) gives
the [all-paid quartic weak-four veto](../erk16-paid-weak-four-quartic-second-stop/README.md).
Strictness kills every later occurrence of \(a\)
under that mask. All these tests are within (2).

Write \(q=Q(\xi)\) and \(u_i=(w_0)_i\) for \(i\in M\).
For \(j=1,2\) the pure products \(b(w_0^{\odot(j+1)})\)
vanish, at grades \(5(j+1)\le15\). Also
\(dS\cdot w_0^{\odot j}=0\) because on the seeds
the signed multiplier is \(S Q^j\) of degree at
most ten. Finally \(\nu\cdot Q(y)^j=0\) from (1).
Subtracting the last test and using the physical
equality of \(w_0,Q(y)\) on the seeds gives
\[
                  \sum_{i\in M} b_i u_i(u_i^j-q^j)=0
                                              \quad(j=1,2).  \tag{3}
\]
Every \(b_i,u_i\) in these equations is nonzero.

* **One physical site.** The first equation in (3)
  gives \(u_i=q\), so \(V\) vanishes on \(M\).
  Its at least five true contrast labels outside
  \(M\) then force \(m=n=15,\ h=3\) and exactly
  five physical contrast sites at distinct labels,
  because \(m+h+1+5+1\le25\).
  The origin is seed or genuine contrast, since all
  roles are occupied. In the seed case \(Q(1)=0\) by
  the pure value at the physical origin. The exact
  last \(1,Y\) and prior \(Y-a\) right tests of (2),
  together with six hull moments, are precisely the
  [root-one reverse-only exclusion](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
  In the contrast case the origin supplies label 1,
  and the other four are distinct internal labels.
  The same three right tests and six hull moments
  give the [characteristic-103](../erk16-width25-five-contrast-reverse-only-103/README.md)
  and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
  reverse-only exclusions.
* **Two physical sites.** If their \(u_i\) values differ,
  (3) is an invertible two-by-two system on
  \(b_i u_i(u_i-q)\), since the second coefficient is
  \(u_i+q\). It would make both \(u_i=q\), a
  contradiction. If they agree with \(q\), there
  are at least five effective labels outside \(M\),
  exceeding the remaining width. The remaining
  possibility has a common \(u\ne q\) and
  \(\sum_{i\in M} b_i=0\) by (3). Consequently
  both \(\nu|_M\) and \(V|_M\) have zero scalar pool.
  Ignoring \(V|_M\) already leaves at least four
  numerical contrast labels by the moment Gram.
  The role count \(m+h+2+4+1\le25\) forces
  \(m=n=15,\ h=3\) and exactly four such physical
  contrast sites. The fifteen physical seed rows
  are now numerical singletons; their individual
  \(d\) entries are nonzero, so in particular their
  fifteen signed \(d\)-pools are nonzero.
  The scalar moments of \(\nu\) through degree
  fourteen come solely from these fifteen labels
  since its aggregate \(M\)-pool is zero. Lagrange
  interpolation therefore gives \(\nu_i=0\)
  at **every** original seed row, even if \(\xi\)
  shares a seed label. Now \(V|_M\) extended by
  zero is exactly the row \(\xi(q-u)\nu/u\).
  Its subtraction changes no scalar moment,
  and its marked transpose has zero reads on
  \(J\setminus M\) by \(\nu\in E_{10}^\perp\)
  and the constant value of the multiplier on
  \(M\). Thus (2) is unchanged, so the stopped-port
  fact requires five labels outside \(M\), a
  contradiction. This two-site exit is all-paid.

## 3. Three sites force a masked fixed-grid quintic

If \(|M|=3\), the four-label pooled lower bound
and the upper bound \(25-m-h-3\) force \(m=n=15\)
and \(h=3\). Exactly three physical off-\(M\) contrast
sites remain, at distinct labels, none equal to
\(\xi\); the pooled contribution of \(M\) is nonzero.
The numerical four-label count forces each of these
roles (a collision or unused site would lose one).
The original origin is again either seed or one of
these three sites: it is not blind, terminal or
in \(M\), and there is no unused physical slot.

Mask \(V\) by \(Y-\xi\). The new actual contrast is
supported on exactly the three off-\(M\) sites.
Its scalar polynomial is the nonzero
\(Q'=(Y-\xi)Q\), of degree at most five. If \(Z_3\)
is the monic hull of its three labels, the
multipliers \((Y-\xi)Z_3Y^j\), \(0\le j\le6\),
are within the degree-ten budget in Section 1.
They show
\[
                          I_{0,1}(Y Q' Z_3 Y^j)=0
                                                      \quad(0\le j\le6).
\]
When the origin is seed, \(Q(1)=0\); when it is a
contrast, \(Z_3(1)=0\). Thus \(Q'Z_3/(Y-1)\) is a
nonzero polynomial of degree at most seven orthogonal
to degrees zero through six for the weight \(Y(1-Y)\).
It is a nonzero multiple of the monic degree-seven
Jacobi polynomial \(B_7\). For uniqueness, a
polynomial \(P=\sum_{i=0}^6 c_iY^i\) satisfying the
seven beta moments would give equal consecutive
values of \(\sum_i c_i/(z+i+2)\) for
\(z=0,\ldots,7\). Subtract that common value and
clear the seven denominators. The resulting
polynomial of degree at most seven has eight
distinct roots and is zero; evaluating at each
of its original distinct poles kills each \(c_i\).
Existence follows from the standard seventh
derivative of \([Y(1-Y)]^8\) divided by \(Y(1-Y)\),
or the fixed-grid replay.

Consequently \(Q'Z_3\) is proportional to
\((Y-1)B_7\). Thus \(Q'\) is precisely a nonzero
multiple of the product of the five grid factors
outside the three true contrast labels. At the
physically latest off-\(M\) site with clock \(a\),
which is not the physical origin, the strict
transpose of the masked contrast vanishes.
Equation (2) with multiplier \(Y-\xi\) therefore
pays the single exact stop \(I_{0,a}(YQ')=0\).
The [147 fixed-grid quintic checks](../erk16-width25-fixed-grid-three-contrast-one-right/README.md)
contradict this in characteristic zero and \(103\).
This last arithmetic step uses neither a left
port nor zero signed seed pools. Together the
three actual cluster sizes exhaust the chart.
