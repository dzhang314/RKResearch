# A repeated numerical zero in the six-shared live-origin mask

**Scope.** Real ordinary order-fourteen DIRK, width twenty,
twelve dead output weights, \(m=e=6\) fully shared nonterminal dead
labels, live literal forward origin, and **a dead numerical zero
label**. Then its first proper live row is at least physical ten,
and at most physical eleven; a proper dead site follows that row. Below
we prove the lower bound in the forward crop and the upper bound in
the reflected crop using the same receiver argument and exact replay.
The [three-extra continuation](DIRK14-SIX-SHARED-THREE-EXTRAS.md)
uses these bounds to close the stated chart. This chronology does not
cover six proper dead labels, a dead literal origin or partially shared masks.

Use [the dead-weight analysis](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md), §§13, 15.1 and 16. Literal live origin
pins the eight distinct Lobatto live clocks and makes every
forward seventh pure dead. Here the six dead labels are zero
and five proper labels \(S\). The first proper live row must
have seven distinct physical scalar labels through its current
diagonal, else its pinned short hull has zero input and nonzero
integral despite actual scalar exactness through degree six.
Thus its clock \(r\) is the unique unshared proper label and
each \(x\in S\) has an earlier dead representative. Its
reflected receiver is also true seventh-clean by §15.1.
Its strict reverse seeded labels are reflected zero and the
other five proper live labels. Dead sites at original zero
in that reverse crop have reflected clock one and zero seed;
they do not supply a new scalar quadrature node.

## 1. One extra clock, no misaligned proper fibre

Use either orientation of such a normalized receiver with
clock \(Y\), primitive \(N\), actual seed \(g\), current \(r\ne0\),
literal origin pure-zero, and proper measured labels \(S\) of
size five. The actual current \(r\) has no other physical
copy. In both orientations the actual scalar nodes are
\(T=\{0,r\}\cup S\), with degree-six cardinal integral weights
\(\omega_x\) and nonzero \(\omega_x\) at all proper/current
labels. Write \(\beta\) for its actual row,
\(\mathfrak w=\beta N-\beta(rI-Y)\),
\(P=\prod_{x\in S}(X-x)\), \(H=X(X-r)P\), and
\(U_x=H'(x)\omega_x\). The true \(\mathfrak w\) seeded scalar
pools are \(\kappa/H'(x)\), with \(\kappa=\omega_r^2H'(r)\ne0\)
from the actual last column. Indeed its six scalar moments
vanish by the two actual primitives and
\(\int_0^r Jp=\int_0^r(r-x)p(x)\,dx\).
For \(d=\Delta X^2\) the four true \(\beta Y^j d\) tests
(\(0\le j\le3\)) are paid; also
\(\mathfrak w Y^j d\) for \(j\le2\).
Here and below \(\Delta p=Np(Y)g-(Jp)(Y)g\).

Suppose the cubic pools can be nonzero only on \(S\) and
one other numerical label \(\tau\notin S\cup\{r\}\).
At each proper \(x\in S\) suppose the true \(\mathfrak w\)
cubic pool is \(\kappa/U_x\) times the true \(\beta\)
cubic pool. This holds for a single seeded coordinate
with no other read, or for raw rows proportional on
that fibre, or if its particular cubic is proportional
to its seeded scalar profile. The four \(\beta\) tests
give \(T_d(x)=M(x)/[(X-\tau)P]'(x)\) for an affine \(M\).
Use the true tests \(\mathfrak w(Y-\tau)d\) and
\(\mathfrak w Y(Y-\tau)d\). On \(S\) the factor cancels,
and these show that the interpolant \(Q\) of \(M(x)/U_x\)
there has degree at most two: the cofactor sum kills
degree four, and its \(X\)-shift kills degree three.
But \(U_x/P'(x)\) is a degree-four quadrature for
\(x(x-r)\,dx\) on \([0,r]\), by the true scalar weights
and the two roots \(0,r\) of the density. Hence
\[
 \int_0^r x(x-r)Q(x)^2\,dx
  =\sum_{x\in S}\frac{M(x)Q(x)}{P'(x)}=0
\]
by degree at most three. The sign is definite inside
the interval, so \(Q=M=0\). This proof needs no seed at
\(\tau\), and does not assume an interval order for the
physical stages.

In the forward crop \(\tau=0\); in the reverse crop
\(\tau=1\). If there is no proper extra, every proper
fibre is singleton and its pooled cubic is zero by
this test. But the first proper seeded row has
\(d_u/g_u=u^3/6\ne0\) and nonzero scalar tap. For the
reverse this row and its immediate successor are
physical 19/18 by the actual leading seed-visibility
argument of §16.5. In forward chronology row 2 has
nonzero proper clock, else its words duplicate the
literal origin. Row 3 cannot have clock 0 or the row-2
clock: subtract the earlier same-clock seeded
coordinate to make its seed zero, then the two
exact leading scalar primitives kill both taps
from earlier seeds of distinct clocks. All words
would be zero at that sheared row, contradicting full
\(E_{11}^+\). Thus forward leading rows are \(0,u,v\)
with distinct proper \(u,v\), which also holds after
any later shears used below.

This gives a proper extra in each orientation. At
physical eight the sole forward extra must be proper,
and the actual local stage-eight proof at the start
of §16 applies unchanged (no zero copy in that
prefix). At physical nine, the extra pair cannot
both be zero by the same test; if both are proper,
[the original local forward proofs](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#162-two-doubled-clocks-with-nonzero-cubic-reads) apply,
including their true rooted \(d^2\) input when used
before any shear. Those proofs need only the actual
forward seven-node proper crop and seventh-clean
receiver and not a later mask. It remains to exclude
one extra zero and one proper double at physical nine.

## 2. The mixed physical-nine cubic

We now work only in the actual forward crop. The
physical zero copy is \(s\) with clock zero, the proper
double is at \(t\in S\), and other proper labels are
singleton. Here all original seeds are one, the
current \(r\) is the first proper live, and \(F_7^+\)
vanishes at every live. Every indicated pure is
an actual word lift through the strict prefix.
When needed as an input at \(r\), any pure of grade
at most six also has zero read at \(r\); thus equal
prefix lifts give equal paid receiver tests.

The proper singletons outside \(t\) align their
cubic pools. With \(\tau=0\) the four \(\beta\) moments
give \(T_d=M/[(XP)']\) as above. Use the paid
\(\mathfrak w Y(Y-t)d\) to remove the two anomalous
fibres. For \(B=S\setminus\{t\}\), \(P_B=\prod_{x\in B}(X-x)\),
define
\[
 C_j=\sum_{x\in B}\frac{x^j}{U_xP_B'(x)},\qquad j=0,1.
\]
The mask imposes \(C_0 M(0)+C_1[X]M=0\).
Both \(C_j\) are nonzero, and \(C_0x-C_1\) is nonzero
for all \(x\in\{0\}\cup S\), by the exact guard below.
Thus either all pools are zero, or all six are nonzero
with \(M\) a nonzero scalar times \(C_0X-C_1\).

**Zero pools.** The first proper clock \(u\) must be
\(t\), because the first cubic is nonzero, and the
other proper labels are now cubic-zero. The two true
\(\mathfrak w d,\mathfrak w Yd\) moments separate
\(0,t\). Thus the proper pair's \(\beta,\mathfrak w\)
rows both kill its nonzero cubic two-vector and
are proportional there. At \(s\), if \(d_s\ne0\)
then both its raw taps vanish. If both raw taps
vanish (regardless of \(d_s\)), the full aligned
proper fourth Gram of §16 now kills every proper
effective fourth, since the literal zero read is
zero too. This contradicts the singleton second
proper \(v\)'s nonzero fourth discrepancy of
\(X(X-u)(X-v)\). Its marked input on the whole
available prefix is literally zero.

Hence \(d_s=0\) and at least one raw tap at \(s\)
is nonzero. Clear \(d\) on its later \(u\) copy
by causal same-clock subtraction and concentrate
the proper measurement there; its seed is
nonzero by the proper \(\omega_u\) pool; normalize it to one.
There is only one dirty axis. Subtract the
literal origin from \(s\) so its seed is zero,
without changing any pure read there. On the
five proper measurement coordinates a fifth
trace \(W\) lies in the hyperplane
\(\sum x\omega_x f_x=0\) by true \(\beta Yf=0\).
If it had rank four, it and its clock advance
would fill five sixth geometric directions
(the hyperplane is not clock-invariant), which
with \(d\) exceeds \(f_6=5\).
If it had rank three, \(W+XW\) would have rank
four, and the actual sixth restriction kernel
would be just the dirty axis. Indeed \(W\)
contains no coordinate direction, and diagonal
clock-invariance would supply one. A
three-dimensional space with one-dimensional
clock growth and no eigenvector has a basis
\(z,Xz,X^2z\): intersect with its first and then
second clock preimages, losing at most one
dimension per step, and no shorter chain can
close. The clock-advance differences of true
fifth lifts are sixth in the kernel, so both
shifts of \(z\) have genuine fifth lifts.
The three paid \(\beta Y\) tests of this chain
give \(x\omega_x z_x=L(x)/P'(x)\) for affine
\(L\). Its true \(\mathfrak w Y,\mathfrak w Y^2\)
tests now give exactly the two cofactor moments
for \(L(x)/U_x\) in §1 above (they mask zero).
The same signed Gram kills \(z\). Thus fifth
geometry has rank at most two, fourth at
most one by another clock advance.

The fourth \(Z=N e_u\), from the genuine \(d\)
axis, is nonzero on geometry at the actual
seeded \(v\); so \(Z,YZ\) fill the fifth geometry.
The only possible fourth/fifth invisible
reads are on the dirty axis and \(s\); the
nonzero raw \(\beta_s\) or \(\mathfrak w_s\) kills
the latter by a paid grade-five test. The
actual fourth/fifth prefixes are therefore
\(\langle d,Z\rangle,\langle d,Z,YZ\rangle\).
They give the existing one-axis typed
contradiction of §§15.25,16.10 at 100279.
For clarity, at \(v\) the true first row
gives \(D_4=\alpha Z\), \(\alpha=u(u-v)(2u-v)/2\).
At an intervening zero-seed site with at most
three earlier seeded labels, the first three
scalar pools vanish and hence \(\alpha Z=0\).
With four such labels \(0,u,v,w\) before the
third distinct seeded nonhead clock, the
marked \(X(X-v)(X-w)\) gives also
\(D_4=u(u-v)(u-w)Z\), different by the pinned
\(w\ne v/2\) guard. It too has zero \(Z\).
This includes the zero-clock spare after its
seed subtraction. Other repeats pool only
their nonaxis columns; the old 1260 roles
check the actual last diagonal times its
current \(Z\). All cited roles were already
proved; no new replay for zero pools.

## 3. Nonzero pools force cyclic fifths

Now \([X]M\ne0\), \(M\) is nonzero at every
prefix numerical label, and \(T_d(0)=\beta_s
d_s\ne0\). Put \(K_j=\operatorname{span}(d,Yd,
\ldots,Y^{j-3}d)\) on the actual strict prefix.
These columns have the expected ranks through
\(j=7\), because \(d\) has a nonzero read on
all six distinct labels. If \(P_3(Y)d\) is a
fifth prefix, \(\beta YP_3(Y)d=0\) forces
\([X^3]P_3=0\): its cofactor numerator \(XM P_3\)
has degree at most five, with that leading
coefficient times \([X]M\). Thus \(F_5|_{\rm pre}
\cap K_6=K_5\). If \(w\) is an extra fifth,
\(K_6,w\) fill the sixth prefix, and
\[
          (Y-\lambda)w=Q_3(Y)d
\]
there. The true fifth \(\beta,\beta Y\) tests
give its six-label pool \(R_3/[(XP)']\), with
\(\deg R_3\le3\). Pooling yields the polynomial
identity \((X-\lambda)R_3=Q_3 M\), since
both sides have degree at most four.

Subtract a quadratic clock multiple of \(d\)
by Euclidean division of \(Q_3\) by \(X-\lambda\).
The resulting genuine fifth \(w'\) satisfies
\((Y-\lambda)w'=q_0d\). If \(q_0\ne0\),
the identity forces \(\lambda\) to be the
single root of \(M\); the new pool is the
constant cofactor \(q_0[X]M/[(XP)']\).
Its first two clock shifts have genuine
grade-five prefix lifts, by the displayed
equation and \(Yd\in F_4\).
Thus \(\mathfrak wY(Y-t)w'\) is paid and
equals \(\kappa q_0[X]M C_0\ne0\), a
contradiction. If \(q_0=0\), the nonzero
\(w'\) is supported at one clock. A proper
singleton cannot support it by \(\beta w'=0\).
At zero there is just \(s\) with possible
pure read, but \(\beta_s\ne0\). Thus the
clock would have to be \(t\), where both
raw rows kill this nonzero vector. They
would be proportional on that pair, so
§1 above would force \(T_d=0\), again
a contradiction.

Therefore actual fifths are precisely \(K_5\).
Also \(F_4|_{\rm pre}\cap K_5=K_4\), by using
\(\beta Y^2\) on a possible quadratic clock
multiple of \(d\) in exactly the same
top-coefficient argument. Fourths are \(K_4\).

The two actual proper \(t\) reads of \(d\)
are not proportional to their seeds, else
the proper cubic pools there align and §1
kills \(M\). Thus one of the \(t\) sites
can be made fifth-clean and seeded. If
the earlier has zero cubic, it is already
such a site. Otherwise subtract its
appropriate multiple from the later site;
the new seed is nonzero by nonproportionality.
A fifth-clean seeded proper row cannot
have at most three distinct proper seeded
labels through it: the degree-at-most-four
scalar hull would have zero marked input
and nonzero pinned integral. Hence the
repeated physical \(t\) cannot precede the
first four distinct proper labels, and
the first \(t\) read is nonzero if among
the first three. Undo the temporary shear
for the actual calculations below.

## 4. Three actual probe chronologies

Write \(u,v,w,x\) for the first four distinct
proper clocks in physical chronology. There
is no proper repeat through them. The only
possible extra physical input there is the
numerical zero at \(s\), which follows \(v\).
Write the true cyclic profile ratios as
\[
 D_4=A_1(Y)d,\quad Nd=B_1(Y)d,\quad
 D_5=A_2(Y)d,\quad N(Yd)=B_2(Y)d,
 \qquad D_j=\Delta X^{j-1},\quad \deg A_i,\deg B_i\le i.
\]
For every proper singleton \(y\) the cubic is
the pool divided by \(\omega_y\).
If \(t=u\), the only free scalar for the
probes is the nonzero scale \(z\) of \(M\)
(\(d_u=u^3/6\) still fixed).
Otherwise the singleton \(u\) fixes the
pool scale and the first \(t\) read is the
only possible unknown \(z\).
When \(t\in\{v,w\}\) this \(z\ne0\);
if not among the first three we will not
divide it or need a probe at \(x=t\).

Here is a uniform way to compute the actual
positive-clock taps at a row, leaving their
raw zero-column coefficients alone.
For \(n\) available distinct nonzero labels
\(y\), the equations
\(\sum \rho_y y^j=m_j,\ 1\le j\le n\)
are the ordinary cardinal solve for \(\rho_y y\).
At a seeded proper target \(b\), the
moments in order are \(b^2/2,\ b^3/3+d_b,\
b^4/4+A_1(b)d_b,\ b^5/5+A_2(b)d_b\).
At \(u,v\) the first one or two moments
suffice. Compute their actual \(D_4,D_5,Nd,N(Yd)\)
from those taps, and fix the affine
ratios \(A_1,B_1\) from \(u,v\).
At \(w\) the first three moments suffice.
At \(s\) divide the positive-clock equations
by its true \(d_s\ne0\); regardless of its
seed the first three right sides are then
\(0,1,A_1(0)\), because its clock is zero.
Neither \(D_5\) nor \(N(Yd)\) reads a tap
from that numerical zero itself. In contrast,
we use \(Nd\) at a test site only when
\(s\) is still later. Thus no hidden
intervening tap is set to zero.

* **\(s\) before \(w\).** Its two nonzero
  scalar inputs \(u,v\) give
  \(D_4(s)/d_s=u+v\) and the actual
  ratios \(D_5(s)/d_s,N(Yd)(s)/d_s\).
  Check the first ratio against \(A_1(0)\).
  Use \(u,v,s\) as the three interpolation
  nodes of \(A_2,B_2\); check both actual
  \(D_5,N(Yd)\) at \(w\). Its positive
  taps, including its current diagonal,
  are fixed through scalar moment three.
* **\(s\) between \(w,x\).** First
  check \(Nd(w)=B_1(w)d_w\) from its
  actual positive taps. Interpolate
  \(A_2,B_2\) from \(u,v,w\). The normalized
  three positive taps at \(s\) then
  check \(D_5(s)/d_s,N(Yd)(s)/d_s\)
  against these ratios at zero.
* **\(s\) after \(x\).** Use the same
  first \(Nd(w)\) test and the same
  quadratic interpolation. The four
  actual positive taps at \(x\), including
  the current diagonal, are fixed through
  scalar moment four. Check \(Nd(x)\)
  and \(N(Yd)(x)\). If \(t\) is not
  among \(u,v,w\), the first test is
  a nonzero constant and suffices;
  its proof is the same as in the
  previous chronology.

The three residuals per applicable role
have no common solution with authorized
nonzero denominators. The standalone
split-1237 replay uses the six proper
Lobatto roots, the two products \(404,394\)
for \(C_0,C_1\), and products \([394,444,615]\)
for \(C_0y-C_1\) at \(0,t,B\), respectively.
All leading and constant guards below
are checked for every role; the field-only
test does not drop any necessary degree.
In the first chronology the first residual
is a nonzero constant unless \(t=u,v\).
In those two cases it is linear after
multiplying by \(z\): \(D_4(v)/d_v\) has
only the exponents \(-1,0\) in \(z\)
and the normalized \(s\) ratio is constant.
For the other two chronologies the first
residual is \(Nd(w)-B_1(w)d_w\). The
positive taps at \(w\) are combinations
of \(1,d_w,d_w/d_v\), and \(B_1(w)\)
combines \(1,d_v,d_v^{-1}\). If \(t=u\)
both \(d_v,d_w\) are proportional to \(z\),
giving a quadratic with no negative powers.
If \(t=v\), just \(d_v=z\), giving degree
two after multiplying by \(z\). If \(t=w\),
just \(d_w=z\), again degree two.
Otherwise the residual is constant.
The products show the asserted pivot
ends really are units in every role.

For a nonconstant pivot pass to its
monic quotient, of rank one or two,
where \(z\) is a unit by its constant
term. Reduce the other two Laurent
residuals and test that their multiplication
images span the quotient. The replay
tests an actual full-rank maximal minor
per split role, with exact products
by chronology and choice \(t=u,v,w\)
or outside. For the finite-free lift,
adjoin the ordered Lobatto roots as
in §13 over \(\mathbb Z_{(1237)}\).
All clock differences and integration
denominators through seven, the true
weights divided in the replay, and all
pivot ends are units by their nonzero
split reductions. The monic quotient
is finite free over this algebra. The
multiplication map from its two copies
onto the quotient is surjective modulo
1237 in each split component by the
tested minors. Hence it is surjective
over the localized integers (choose a
unit full-row minor, or use Nakayama
on the finite cokernel). It remains
surjective at each actual ordered real
tuple, so no common zero can exist.
This proves nonvanishing without an
unguarded characteristic-zero degree
drop or a real-root count assumption.

The first two chronologies each test
\(360,360,360,720\) roles by the four
positions \(t=u,v,w,\text{outside}\);
the third needs only \(720\) roles for
each of \(t=u,v,w\). All three tests
use actual chronological scalar rows,
not fitted global tableaux. Together
they exclude the only remaining mixed
physical-nine zero/proper case, proving
the stated first proper stage-ten lower
bound in this adjacent six-shared chart.

## Reflected bound: at least three later dead stages

Use the actual reflected seven-node receiver bank proved in
§1 above: its current \(r\) is proper and
unshared, the literal reflected origin and actual \(F_7\) read
at \(r\) are zero, and its five other nonzero scalar seeded
labels \(S\) are proper. The actual first two proper
physical rows \(u,v\) are seeded and distinct (physical
19 and 18) by the leading seed test. Numerical unit
appears in this strict crop only via seed-zero dead
copies of original zero, not via the forward literal live
origin whose physical row precedes the receiver. Normalize
actual nonzero seeds to one. Use \(N,Y,g,\beta,\mathfrak w,
\kappa,H,P,U_x\) and true grades as in the forward proof.

If the at-most-two dead extras here are all proper, use the
original local proper receiver proof [in §§16.1 and 16.5](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#165-at-least-three-dead-stages-follow-when-the-reflected-pool-vanishes) (or the padded local word-bank argument).
All its premises are actual in this crop; neither proof
needs the forward inventory on the other side of \(r\).
If every extra is a unit copy, the no-misaligned-proper-fibre
test of the mixed-nine proof, \(\tau=1\), excludes the crop.
Thus the only new case is precisely one seed-zero unit site
\(s\) and one seed-zero proper extra at \(t\in S\).

### The actual cubic and rank caps

The four cubic moments give
\(T_d=M/[(X-1)P]'\) with affine \(M\) on \(\{1\}\cup S\).
Use \(\mathfrak w(Y-1)(Y-t)d\); on \(B=S\setminus\{t\}\)
its clock factors cancel as in the forward mixed proof.
It gives \(C_0M(0)+C_1[X]M=0\), with the same
\(C_j=\sum_{x\in B}x^j/(U_xP_B'(x))\).
The new split-100279 checks guard \(C_0,C_1\) and
\(C_0y-C_1\) at \(y\in\{1,t\}\cup B\).

If all cubic pools vanish, the proper double must be
\(t=u\); the proper \(\beta,\mathfrak w\) rows align
there because the two true \(\mathfrak w\) cubic moments
separate \(t,1\). If \(d_s\ne0\), then both raw taps at
\(s\) vanish. If both vanish, full aligned fourth Gram
kills the proper fourth reads, contrary to \(v\)'s
nonzero fourth hull on \(0,u,v\). Thus \(d_s=0\) and
one raw tap at \(s\) is nonzero. Clear the cubic at
the later \(u\) mate, concentrating \(\beta,\mathfrak w\)
at its nonzero-seed geometry and normalizing that seed
to one. The fifth proper geometry is in the hyperplane
\(\sum (x-1)\omega_x f_x=0\) by true \(\beta(Y-1)\).
The rank-three cyclic-triple argument of §2 above
now uses \(x-1\) in place of \(x\) in that hyperplane.
Its actual lifts give
\((x-1)\omega_x z_x=L(x)/P'(x)\) and the two true
\(\mathfrak w(Y-1)\), \(\mathfrak w Y(Y-1)\)
tests reduce to the same signed Gram for \(L/U_x\).
Hence the proper fifth rank is at most two and
fourth rank at most one. An invisible fourth/fifth
can have only dirty-axis and \(s\) reads; the nonzero
raw tap at \(s\) kills its coefficient. This is
the same \(d,Z\) and \(d,Z,YZ\) small prefix.
The typed 1260 proof applies as before: an
intervening seed-zero site through the third
selected seeded proper clock supplies no
\(Z\)-input (its scalar equations have
zero right sides when its cubic is zero and at most three
seeded labels precede it, including at clock one; with
four labels the marked hull and \(\alpha\) comparator used
in the forward proof supply the same conclusion). No reflected rooted product is used.

If the pools are nonzero, \(M\) has nonzero slope
and is nonzero on all six labels. The actual
first/second clock-shift and fifth-kernel proof of
§3 above carries with \((X-1)P\) as cofactor
denominator. An extra fifth would yield
\((Y-\lambda)w'=q_0d\) after subtracting a quadratic
\(d\)-multiple. For \(q_0\ne0\), its constant
cofactor would make the true
\(\mathfrak w(Y-1)(Y-t)w'\) equal a nonzero
multiple of \(C_0\), impossible. A clock eigenline
at a singleton is killed by \(\beta\); at unit it
is also killed because \(\beta_s d_s=T_d(1)\ne0\)
and this is the only unit site. At \(t\) the eigenline
would align both raw rows on the pair, again impossible
by §1 above. Thus \(F_4,F_5\) on the actual
prefix are cyclic \(K_4,K_5\). The cubic pair
at \(t\) is not proportional to its seeded
profile, by the same no-misaligned-proper test.

### No seed-zero \(t\) before the fourth seeded proper label

Write \(u,v,w,x\) for the first four **seeded proper**
labels in chronology. Only the extra \(t\)-site rather
than its live mate is at issue. If the seeded \(t\)
precedes its dead copy, the same causal clearing of
its cubic produces a clean seeded mate, either
already the first, or at the second with nonzero
new seed by nonproportionality. A clean site before
the fourth distinct proper seeded label contradicts
the true degree-four scalar hull, as in mixed-nine
§3. Hence the dead \(t\) cannot precede this cutoff
in this orientation.

If the seed-zero \(t\) is first in its fibre,
its cubic is nonzero by nonproportionality.
It cannot precede \(v\), both leading physical rows
being live. If before \(w\), its only earlier
nonzero seeded labels are \(u,v\). Its actual
fourth/cubic ratio is \(u+v\), by the scalar
marked identity \(X^3=(u+v)X^2-uvX\) on
these labels and literal zero. An earlier unit
ghost with zero seed supplies no such input.
But the affine ratio \(A_1(t)\) from \(u,v\)
is not \(u+v\), as checked below. Both \(u,v\)
are then proper singletons and \(u\) fixes the
nonzero pool scale. If the seed-zero \(t\) is
between \(w,x\), then \(u,v,w\) are all singletons.
When \(s\) is also after \(w\), the true \(Nd(w)\)
with no earlier dirty ghost input contradicts its
affine ratio. Otherwise \(s\) lies after \(v\)
and before \(w\); its actual fourth/cubic ratio
\(u+v\) differs from \(A_1(1)\). These three
checks at 100279 have counts \([360,360,720]\)
and products \([34362,90480,75489]\) (the
same \(Nd(w)\) row as the constant pivot below).
Thus the dead proper extra cannot alter the
actual scalar or pure taps through the fourth
seeded proper position. If \(t\) first occurs
among the first three seeded proper positions,
its read is nonzero, or the same pinned
fifth-clean seeded hull fails.

### The three probe orders, with the true shifted probe

For all seeded proper sites through \(x\),
positive-clock scalar taps solve the same
first through fourth moment equations in
§4 above. The unit ghost has zero seed
and cannot affect them. Proper singleton
cubic values are \(M(y)/([(X-1)P]'(y)\omega_y)\).
The one unknown is the nonzero scale if
\(t=u\) (whose literal first cubic is known),
or the first proper \(t\) read if \(t=v,w\).
If \(t\) is outside the first three no
unknown enters the needed constant test.

Use the true fifth \(N(Y-1)d\) in place of
\(N(Yd)\), to suppress an earlier raw unit
tap without setting it to zero. Its ratio
is quadratic by actual cyclicity.
At the unit site's own row \(s\), divide
the positive-clock equations by its
actual \(d_s\ne0\). The first three
right sides are \(0,1,A_1(1)\), since
its seed is zero. The zero seed likewise
makes the model term of its scalar
discrepancy zero. The shifted fifth
ignores the current unit diagonal.
Thus in the order \(s<w\) it is the
ratio at node 1 that extends the \(u,v\)
interpolation, and we test \(D_4(s)/d_s=A_1(1)\)
and the two fifth probes at \(w\). For
\(w<s<x\), first test the actual \(Nd(w)\),
then both predicted fifth ratios at unit
against its three positive taps. For
\(x<s\), use the same \(Nd(w)\) and the
actual \(Nd(x),N(Y-1)d(x)\) (there is no
earlier unit ghost in this order). The
actual proper diagonals are included in
the positive-clock cardinal solves.

The same pivot and quotient guards as
§4 above apply. The first pivot of
the earliest-unit branch is linear after
multiplying by \(z\) for \(t=u,v\),
constant otherwise. The first pivot of
the other two branches is the \(Nd(w)\)
quadratic (multiply by \(z\) only for
\(t=v\)), or a constant. The exponent
bounds and no-division conditions are
unchanged. The exact suffix replay
appended to the frozen mixed-nine forward
source checks \(C_0,C_1\) products
\([8017,92741]\) and \(C_0y-C_1\) products
\([74468,41430,70961]\) on \(1,t,B\).
The pivot leading/constant and full
quotient image minors are nonzero on
all \(1800,1800,2160\) roles; its per-type
receipts also test the three early guards.
The same finite-free monic lift over
\(\mathbb Z_{(100279)}\) proves nonvanishing
on the actual real root tuples. The
forward source and its p1237 receipts
remain unchanged.

Thus one unit and one proper later dead
stage are impossible, as are the other
inventories with at most two later dead.
There are six actual live rows after
\(r\), so three later dead imply \(k\le11\).
No case with three or four later dead
stages is decided here.

Run the [shared exact replay](dirk14-six-shared-zero-clock-replay.py) with Python.
