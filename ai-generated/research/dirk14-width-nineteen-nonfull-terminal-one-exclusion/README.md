# Real DIRK14 at width 19: the non-full \(E_{11}\) staircase cannot end at clock one

**Result.** There is no real ordinary physically lower-triangular
order-14 tableau of width 19 with \(C(2)\), non-full \(E_{11}\), and
\(c_s=1\) at the original last row. Neither \(D_1=D_2=0\), an original
terminal mark, full \(E_{12}\), nor nonvanishing of the quadratic
reflected defect is assumed. Together with the original rank ingress
and the independently proved \(C(2)\) theorem, every non-full
candidate would therefore have \(c_s\ne1\). The full \(E_{11}\)
staircases remain separate. This is not an unrestricted stage lower
bound.

## 1. Original ranks, safe normalization, and actual terminal mark

Use grade \(=\) rooted tree size minus one, true pure \(F_j\), and
true stage space \(E_j=F_j+\mathcal P_j(c)\). By the
[original ingress](../dirk14-width-nineteen-original-rank-ingress/README.md)
and \(C(2)\), the sole non-full tuple is
\[
  (f_6,f_7)=(5,6),\quad
  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(12,14,15,16,17,18).
\]
The original \(b_s\ne0\) by literal trimming and the width-18
exclusion. The first forward row is truly zero at \(c_1=0\);
all forward pures vanish there. Inclusive outgoing/incoming
Hermite gives \(F_6\) and \(F_7\) both not \(C\)-invariant:
the indicated unit step would otherwise need at least three
directions. In particular \(F_7=F_6+CF_6\).

In original coordinates put \(y=1-c\) and
\(D_j=A^{\mathsf T}(b y^{j-1})-b y^j/j\).
The physical \(D_1\) annihilates \(E_{12}\). The legal
last-row change \(A\mapsto A-e_sD_1^{\mathsf T}/b_s\)
leaves every actual rooted input through grade thirteen unchanged
(each \(A\) receives genuine grade at most twelve), and on
this representative gives \(D_1=0\). In particular all clocks,
\(C(2)\), weights, order and ranks being used stay unchanged.
At the given \(c_s=1\) the exact last column then has \(Ae_s=0\).
All relevant true reverse marked defects vanish at that row.

Write \(M_j^0=(\operatorname{Ann}E_{13-j})\cap\{m_s=0\}\)
in reflected chronology \(N=A^{\mathsf T}\) reversed, \(Y=1-C\)
reversed, \(v=b\) reversed. The first physical reverse row and
clock are zero and \(v_1=b_s\ne0\). True marked primitive
residuals and \(N,Y\) advance through these spaces with terminal
zero. If \(e_s\notin E_7\), then \(\dim M_6^0=4\).
If \(D_2=0\), that is the
[impossible saturated terminal-zero cubic flag](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md)
of ranks \(1,2,3,4\). If \(D_2\ne0\), the terminal-zero flag
starts in \(M_2^0\) and cannot stall through \(M_6^0\):
a stall is \(N,Y\)-invariant, contains both \(D_2,D_3\), and
kills the sum; its same-clock causal quotient has nonzero
\(Yv\) and would require the incompatible first diagonals
\(y/2,y/3\). This needs five rather than four dimensions.
Therefore \(e_s\in E_7\), so the whole \(F_6\), and then \(F_7\),
is terminal-zero. In contrast \(e_s\notin E_6\): if
\(e_s=H(c)+f\) in \(E_6\), then \(H(0)=0\); pair with
\(b(1-c)P_5(c)\) to force \(H=0\) by the positive
\(x(1-x)\) Gram, after which \(b_s\ne0\) rules out \(e_s\)
pure. These tests cost at most \(6+6=12\).

The true terminal profile is
\[
 e_s=G(c)+f_s,\quad f_s\in F_7,\qquad
 G=xD,\quad D=L_7'/56
 =1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6 .
\]
Indeed the scalar profile vanishes at zero, is one at one, and
orthogonal to \((1-x)\mathcal P_5\) by the genuine \(7+6=13\)
tests; thus its quotient by \(x\) is the normalized degree-six
Jacobi polynomial for \(x(1-x)\,dx\). These are also the literal
terminal ingredients of the [paid width-18 proof](../../lower-bounds/paid-beta/DIRK-PAID-ORDER-FOURTEEN.md).

## 2. The genuine six-rank terminal-zero band, even when \(D_2=0\)

Let \(d\) be **any nonzero generator of the actual**
\(\operatorname{Ann}E_{11}\), dimension one. In this section
\(d\) need not be \(D_2\); the true \(D_2\) is simply a multiple
(including zero) of \(d\). By the mark, \(d\) and the whole
\(\operatorname{Ann}E_{13-j}\) are terminal-zero for \(2\le j\le6\).
The true ranks there are \(1,2,3,4,5\) and \(\dim M_7^0=6\)
since \(e_s\notin E_6\).

Let \(r_d\) count distinct numerical labels with any physical
nonzero \(d\)-entry. For \(r_d=2,3,4\), the actual \(dP_{r_d-1}\)
fills \(M_{r_d+1}^0\) and is \(Y\)-invariant. Use respectively
the grade-three projected four-knot test and the grade-four
or grade-five outgoing two-detector tests of the
[quadratic adjoint audit](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md).
Their invariance exclusions use only those paid grades,
the original scalar moments through 12 and actual chronological
rank one exits. Neither the first physical entry of \(d\)
nor nonvanishing of \(D_2\) is needed in those exclusions:
the projected primitive discrepancy and its commutator follow
from the actual \(N,Y\) advance, and the sum kills the projected
rows. Their uses at \(M_3^0,M_4^0,M_5^0\) are thus valid here.

For completeness, when \(r_d=1\) the needed repair is different
from the nonzero-first-entry quadratic repair. The single-clock
line \(\mathbb R d\) has first pivot \(p>1\) in actual reverse
chronology, clock \(u\). Set \(Qz=(z_p/d_p)d\), cancel then erase
the \(p\)-coordinate by \(\pi\), and let \(E\) insert zeros.
Thus \(I-E\pi=Q\), \(QY=YQ\), \(N'=\pi NE\) is causal, both
operators preserve the actual first zero row/clock, and the
original sum descends through \(\pi\). The noninvariance of
\(M_3^0,M_4^0,M_5^0\) just proved by the detector arguments
implies
\[
       M_j^0=\mathbb R d+\tilde h P_{j-3}(Y)\quad(3\le j\le6)
\]
for any \(\tilde h\in M_3^0\setminus\mathbb R d\): multiply
once by \(Y\), using the invariant removed line and each unit
rank increase. Put \(v'=\pi v\), \(h=\pi Nd\), and
\(\gamma=v_p/d_p\). Because \(\pi D_2=0\) whether or not
\(D_2\) is zero, the actual projected leading reads are
\[
  N'v'=Y'v'-\gamma h,\qquad
  N'(Y'v')=Y'^2v'/2-u\gamma h.
\]
If \(\gamma=0\) or \(h=0\), no correction is required. If
\(u=0\), a functional supported only on the true first reverse
row has the required values \(\ell(v')=\gamma\),
\(\ell(Y'v')=u\gamma=0\). Otherwise let \(i\) be the first
retained row with \(Y'_i v'_i\ne0\); such a row exists by
the preserved first moment. The second displayed equation
makes \(h\) zero strictly before \(i\). A functional supported
at the true first row and \(i\) attains
\(\ell(v')=\gamma,\ell(Y'v')=u\gamma\) since \(v'_1=b_s\ne0\).
Consequently \(N''=N'+h\ell\) is causal, preserves the first
zero row, and supplies both exact leading scalar reads.
For every remaining scalar/head read, the projection
correction is in \(\mathbb R h\subset\pi M_3^0\)
since \(N'\pi z=\pi Nz-\pi NQz\); the repair adds another
multiple of \(h\). Normalizing by the actual nonzero cubic
residual (the first nonzero \(Y'v'\) forces it nonzero) gives
all nine reads of the
[general-functional cubic exclusion](../dirk13-real-forward-grade-six-four-impossible/README.md).
The projected band is \((\pi\tilde h)P_{j-3}\); the true
sums of \(v'\) and its polynomial multiples survive as
\(d\) sums to zero and \(Q\) commutes with \(Y\), and the
new head and its \(Y'\)-multiple have zero sums by the
paid \(M_3^0,M_4^0\) memberships. This contradiction
does not treat \(N''\) as an ordinary RK tableau.

The case \(r_d=5\) would make \(M_6^0=\operatorname{Ann}E_7\)
invariant, hence \(E_7\) invariant. The following elementary
argument forbids invariant \(E_7\) for **any** \(C(2)\) non-full
width-19 candidate, including when \(c_s\ne1\). On \(E_7\)
use the symmetric possibly signed/degenerate form
\(B(u,w)=\sum b_i u_i w_i\). If \(E_7\) is invariant,
\(C\) is self-adjoint there and \(F_7=F_6+CF_6\) annihilates
\(E_7\) under \(B\) since the true \(6+7=13\) pairings
with \(F_6\) are zero. Conversely a radical vector of
\(E_7\) vanishing at true first forward row has scalar
profile \(H\) orthogonal to all of \(\mathcal P_6\)
(\(7+6=13\)), so \(H\) is proportional to \(L_7\); \(H(0)=0\)
forces that multiple zero. Thus \(F_7=\operatorname{rad}(B|E_7)
\cap\{z_1=0\}\) would be invariant, contradicting the true
incoming Hermite test. No positivity of individual \(b_i\)
enters this argument.

It follows \(r_d\ge6\), and actual clock powers fill all six
annihilators:
\[
     M_j^0=dP_{j-2}(Y)\quad(2\le j\le7).
\]
The \(j=7\) comparison is **terminal-zero**; the full
\(\operatorname{Ann}E_6\) has dimension seven. Every
\(E_j\), \(7\le j\le11\), is not \(C\)-invariant, by these
local dual powers through \(M_2^0\) and \(r_d\ge6\).
In particular \(E_{12}\) is genuinely full. The preliminary
correction therefore was actually zero: the original
\(D_1\in\operatorname{Ann}E_{12}\) already vanished.

## 3. Stronger label minimum and the hidden actual cubic

In fact \(r_d\ge7\). If \(r_d=6\), all numerical \(d\) pools
vanish by its scalar moments through eleven and interpolation.
For each \(f\in F_6\), \(bf\in M_6^0=dP_4\) by true
\(6+7=13\) and \(f_s=0\). Thus \(bf\) pools to zero
separately at every label, also for \(F_7=F_6+CF_6\).
Pool the true terminal representation \(e_s=G(c)+f_s\) to
get \(W_z G(z)=b_s\,1_{z=1}\), \(W_z=\sum_{c_i=z}b_i\).
It follows the ordinary pooled quadrature is supported on
the eight Lobatto labels \(\{0,1\}\cup \{D=0\}\), and all
eight are nonzero (the fixed unique Lobatto rule is
degree-thirteen exact, with strictly positive weights).
Indeed division by the fixed hull \(x(1-x)D\) gives a
degree-at-most-five quotient of zero integral, so the
degree-seven cardinal rule has that precision. Test at
each interior site \(a\) against
\(x(1-x)(D/(x-a))^2\), and at the endpoints against
\((1-x)D^2\) and \(xD^2\). Each is nonnegative of degree
at most thirteen, zero at the other seven nodes, and
strictly positive at its corresponding node.
An off-grid site indicator lies in \(E_7\) since the \(d\)
pools are zero, and its \(P_6\) tests and true zero origin
put it in \(F_7\). The rank-one map \(C:F_7\to E_8/F_7\)
has kernel exactly \(F_6\): \(CF_6\subset F_7\) and
\(F_7\) is not invariant. Every invariant subspace of
\(F_7\) is therefore inside \(F_6\). In particular that
off-grid indicator is in \(F_6\). Its product with \(b\)
is a local \(dP_4\); at least five other \(d\)-labels
force this multiplier zero. Thus all individual \(b_i=0\)
off the grid, not just their pooled sum.

The direct sum of common kernels of \(b,d\) on each numerical
block, further restricted by the true \(z_1=0\), has dimension
at least \(19-8-r_d-1=4\). It is clock-invariant, in \(E_7\)
by \(dP_4\), and pure by the same \(P_6\) tests plus true
origin. Thus it is in \(F_6\). But the outgoing Hermite
cut with three nonzero scalar detectors gives dimension at
most \(f_7-3=3\) for every invariant subspace of \(F_6\).
This contradiction excludes \(r_d=6\).

Let \(h=Ac^2-c^3/3\ne0\), the true cubic. Use reflected
coordinates for \(dh=dP(Y)\) and \(bh=dL(Y)\), \(\deg P\le3\),
\(\deg L\le1\). They follow from \(d\) killing \(F_3 E_8
\subset E_{11}\), so \(dh\in M_5^0\), and \(3+10=13\)
for \(bh\in M_3^0\). No division by a physical \(b\)
or \(d\) is used. The actual signed
\(\theta=Y(bP(Y)-dL(Y))\) is supported only on
\(d\)-clean \(b\)-live rows with nonzero \(y\).
If \(P\ne0\), both \(\theta\) and
\((Y-u)\theta\) are nonzero, for any \(u\):
pair each with its true scalar polynomial profile
\(xP\) or \((x-u)xP\) respectively. The ordinary term is
a positive integral square, paid by degree at most ten;
the \(d\) term is zero by its true moments through eleven.
The first physical pivots give \(u,w\ne0,\ u\ne w\).
For the first actual pivot the true commutator of grade
\(4+2=6\) vanishes there (it is in \(M_6^0\)), so its
diagonal is zero. Three primitive shifts through \(M_7^0\)
give \(J[x^k(xP)](u)=0,\ k=0,1,2\).
The second pivot of \((Y-u)\theta\) has actual grade five;
the commutator in \(M_7^0\) gives the same refund and the
two primitives give \(J[x^k(x-u)(xP)](w)=0,\ k=0,1\).
The determinant \(T^4(T-1)^6(10T^2-15T+6)/9\) with
\(T=w/u\) from the
[universal joint quartic gate](../dirk14-width-nineteen-nonc2-joint-quartic-silent/README.md)
is nonzero over the reals. The substitution \(x=u z\)
just multiplies each integral by a nonzero power of \(u\),
same in either orientation. That argument uses only
\(u,w\ne0\) and \(u\ne w\) for its integrations, not
positivity or fixed locations of the two knots. Thus \(P=0\)
and \(dh=bh=0\).

The coordinate ideal
\[
       K=\{z:z_1=0,\ b\odot z=d\odot z=0\}
\]
contains \(h\) and lies in \(F_6\).
Indeed \(\operatorname{Ann}M_7^0=E_6+\mathbb R e_s\)
by dimensions; write \(z=H(c)+f+\eta e_s\). Its true
origin gives \(H(0)=0\), and tests with
\(b(1-c)P_5(c)\) make \(H=0\) by the \(x(1-x)\) Gram.
Then the constant test and \(b_s\ne0\) force \(\eta=0\).

## 4. The genuine full-\(E_{12}\) chart and precise width-18 transfer

Take the maximal \(C\)-invariant \(U\subset F_6\).
As \(K\subset U\) and \(h\ne0\), put \(r=5-\dim U\in\{2,3,4\}\)
using the outgoing three-detector cap. The single clock exit,
paired with noninvariance of \(F_7\), gives the exact pure bands
\[
 F_6=U\oplus wP_{r-1}(c),\qquad
 F_7=U\oplus wP_r(c),\qquad
 F_7+CF_7=U\oplus wP_{r+1}(c).
\]
This is the usual one-exit cyclic compression of the real
diagonal operator after projecting off \(U\): the exit
functional is cyclic for the symmetric compression, since
an undetected invariant complement would lie in \(U\).
Equivalently choose the start of the reverse chain of kernels
of successive exits. The noninvariance of \(F_7\) adds
its next clock power. All these bands are zero at both
actual endpoints.

\(F_7+CF_7\) has dimension seven and is disjoint from
\(P_7(c)\): a common scalar has zeros at 0 and 1 and its
\(P_5\) tests are paid at \(8+5=13\); the \(x(1-x)\) Gram
kills it. Thus \(E_8=P_7(c)\oplus(F_7+CF_7)\).
The already proved noninvariance of \(E_8,E_9,E_{10},E_{11}\)
and their genuine unit increases then give
\[
 E_j=P_7(c)\oplus U\oplus wP_{r+j-7}(c),\qquad8\le j\le12.
\]
To see each step, \(C P_7(c)\subset E_8\), \(CU=U\) or a
subspace thereof, so the only possible new direction is
the next head power; it is independent by noninvariance.
The last space is genuinely \(\mathbb R^{19}\), and there
are at least \(r+6\) distinct effective head labels. In the
width-18 source those last two quantities occur at \(E_{11}\)
and are \(r+5\) labels. **Full \(E_{11}\) is not claimed here.**

The forward proof in §§2–5,7 of the
[input-pinned paid width-18 proof](../../lower-bounds/paid-beta/DIRK-PAID-ORDER-FOURTEEN.md)
now applies, except for its explicitly separate §6 below.
Here are the precise transfers so that no step uses the
wrong ordinary or marked rank.

* For its §2 scalar leakage comparison, \(E_8,E_{10},E_{11}\)
  have exactly the indicated polynomial bands at the same grades.
  The \(F_8\) scalar component is on the same line
  \(H_8=(L_7+L_6)/2\) and nonzero at the fixed interior omitted
  \(D\)-roots. The \(F_{10}\) scalar component with both endpoints
  zero is \(x(1-x)\) times the same last two Jacobi directions.
  Multiplication by \(x\) modulo \(x(1-x)D\) adds only the
  genuine head representation from \((C-I)e_s=0\), and any
  comparisons at \(E_{11}\) require only its direct sum,
  not its fullness. Thus the stated one- and two-step leakage
  cancellations still hold where all cheap shifts are charged.
* The §3 product fits, their polynomial degree bounds,
  and the identity \(GR+P Q_s=0\) use those same pure grades
  and direct sums. The latter requires at least \(r+5\)
  effective head labels; there are now at least \(r+6\).
  Hence the same cubic, quartic divisor and affine nondivisor
  list follows.
* Wherever §§4–5 and §7 use the full ambient coordinate
  chart to classify an entire single-clock joint block,
  use the genuine full \(E_{12}\) chart. On such a block
  the only values contributed by \(P_7(c)\) and any extra
  head power are multiples of its unchanged local
  \(\mathbf1\) and \(w\). Their local span does not depend
  on the degree cap. In particular, on every genuine
  mismatch block the quotient by the local \(U\) is the
  one-dimensional constant slot, since \(w=0\). All first
  physical prefix matching and commutator refunds then
  use the same \(E_7,E_8\) and actual \(F_7,F_8\) as before.
  A scalar multiple of \(e_s\) uses the same degree-seven
  \(G\); the affine terminal subtraction refunds a genuine
  head degree exactly as in the cited proof.
* The \(F_4\subset U\) polynomial-product, two-debut and
  single-head cases of §7 are unchanged: pure degrees,
  \(\dim(F_6),\dim(F_7)\), both endpoint marks, the
  controlled \(F_{10}\) profiles and the minimum number
  of head labels are as required. Every use of a whole
  local block is justified by full \(E_{12}\) as above.
  The same fixed primitive tests \(I(a)\) and \(B(a,d)\)
  appear in the divisor cases. The independent real
  replay below checks each individually nonzero; the
  stronger published factorial-scope norm gcd is not needed
  for this real result.

These transfers leave exactly the former §6 chart:
\(r=3,\ \dim U=2,\ v_4\in F_4\setminus U\),
\(v_4=u_4+kw\) with \(k\ne0\), \(P\) a quartic factor of
\(D\) and \(P(0)\ne0\). In a joint block the head is cleaned
so \(v_4\odot w=P(c)w\) literally, as in §3 of the source.
There is no assumption about the pooled \(d\) masses below.

## 5. The remaining quartic from the actual extra dual degree

First \(b\odot U=0\) pointwise: localize \(U\subset F_6\)
at a single numerical clock. The product with \(b\) is an
actual localized \(dP_4\), and at least \(r_d-1\ge6\)
other distinct \(d\)-labels kill its polynomial.
Write \(b v_4=dL(Y)\), \(dv_4=dQ(Y)\) with
\(\deg L\le2,\ \deg Q\le4\).
The first is in \(M_4^0\) by \(4+9=13\), the second in
\(M_6^0\) by \(d\) annihilating \(F_4 E_7\subset E_{11}\).
If \(L\ne0\), at least five distinct \(d\)-labels have
\(L\ne0\); at these physical rows \(b v_4\ne0\) and
\(w\ne0\), hence \(Q(1-c)=v_4=P(c)\). Therefore
\(Q(Y)=P(1-Y)\) identically.

If \(L=0\), \(v_4=w=0\) wherever \(b\ne0\). The actual
terminal representation then puts all such rows on the
eight Lobatto sites, and every one has nonzero pooled
mass by the fixed rule. \(Q\ne0\): otherwise \(v_4\in
K\subset U\). In full \(E_{12}\) each joint block of
\((c,v_4)\) contributes at most one quotient slot:
when the head is present, \(v_4=P(c)\ne0\) (the case
\(v_4=P(c)=0\) has \([w]=0\) since \(k\ne0\)), so
\([1]\) is proportional to \([w]\) there. An absent-head
block contributes only a scalar slot and must have
\(v_4=0\) to contribute it. Every scalar slot is on the
Lobatto mesh by the terminal representation; all eight
are present from ordinary \(b\)-active rows and \(bU=0\).
Consequently \(19-2-8=9\) effective head clocks occur:
at each clock there is at most one head block (its
value is \(P(c)\)), one scalar-only block (its value
is zero), and both can occur at most at the four
Lobatto labels where \(P(c)\ne0\).

Every physical \(d\)-active row belongs to a slot: a
whole block covered by \(U\) has \(d=0\) since its
literal individual indicators belong to \(F_6\) and
\(d\) annihilates \(E_{11}\). If its slot is not a head,
then \(v_4=0\) there and its clock is a root of \(Q(1-c)\).
Thus \(r_d\le9+4=13\). If \(r_d\le12\), all its
numerical pools are zero by moments through eleven;
each active label uses at least two physical \(d\)-rows.
At most four active labels can pay two slots. At every
other active label at least one dimension of the
clock-local \(U\) is necessary for those two physical
rows. Since \(r_d\ge7\), this costs at least three
dimensions of \(U\), against \(\dim U=2\). Therefore
\(r_d=13\), which requires all nine head clocks
(since otherwise the upper count is at most 12).
They each give a \(d\)-active head value \(Q(1-c)=P(c)\),
so again \(Q(Y)=P(1-Y)\).

Finally \(\theta=bQ(Y)-dL(Y)\) is supported on actual
\(d\)-clean \(b\)-live rows, all at Lobatto sites:
\(bF_6\subset dP_4\) gives \(F_6=F_7=0\) on each
such coordinate (here this equality means vanishing
of evaluations), and then the true terminal representation
gives the mesh away from the terminal. The \(\theta\)
pools at those sites are the fixed Lobatto masses times
\(Q\): test all degree at most seven (ordinary cost
\(7+4=11\), all \(d\)-terms annihilated), then interpolate.
The two omitted interior roots of \(Q\) in \(D\) both
occur as nonzero actual \(\theta\)-pools. At \(y=1,c=0\)
any active \(\theta\) is at the true first forward row:
\(v_4=0\) there from \(bv_4=dL\), \(P(0)\ne0\),
and on this joint block the full \(E_{12}\) chart
has only the constant modulo \(U\). All \(U\) vanish
at the true first row in that block, so the indicators
of the other physical rows are in \(U\) and their
weights zero. Thus in reverse chronology the first
nonzero input of \(Y\theta\) is an interior omitted
root \(a\), not the terminal-origin \(y=0\) or the last
reverse row \(y=1\). The grade-five commutator is in
\(M_7^0=dP_5\) and vanishes at this actual pivot, giving
zero diagonal; the two primitives through \(M_6^0,M_7^0\)
give \(J[yQ](a)=J[y^2Q](a)=0\). If \(d'\) is the other
omitted interior root, \(D\) is proportional to
\(Q(y)(y-a)(y-d')\). The two equalities imply
\(I(a)=J[yD/(y-a)](a)=0\), contrary to the exact fixed
real nonvanishing. This is the former costly §6 chart
with the correct quadratic-degree signed support and
full-\(E_{12}\) physical count.

All branches at original \(c_s=1\) are thus excluded.
We do not assume a terminal representation in the
remaining non-full \(c_s\ne1\) case.

## Exact replay and Lean boundary

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 NonfullTerminalOne.lean
sha256sum -c SHA256SUMS
~~~

The exact Python replay derives \(D=L_7'/56\), Jacobi
normalization and the two-knot determinant using exact
rational coefficients, and independently verifies the
finite real \(I,B\) products at primes 131 and 1237.
Its reduction applies only to symmetric products of the
six fixed algebraic \(D\)-roots; the leading coefficient
and integration denominators stay units, and the split
roots are simple at both places. No arbitrary real
tableau parameter is reduced modulo a prime. The
portable module independently checks the polynomial
identity, projected repair scalars, rank/label bounds,
and both fixed finite lists. The physical tableau,
projection, real Gram, and inherited width-18 arguments
are mathematical, not a whole-tableau native proof.
