# Dead-weight counts at two and three clocks

**Status: written proof, independently audited; not Lean-formalized.** In a real
ordinary order-fourteen DIRK tableau of width twenty let \(z\) be the
number of zero output weights. The following restrictions use no
advancing-model assumption, weight sign assumption, or diagonal count.

* If all dead clocks lie in \(\{0,\lambda\}\), then \(z\le8\).
* If they lie on at most two **nonzero** labels, with zero also
  allowed, then \(z\le10\).
* If there are at most three dead-clock labels in total, then
  \(z\le11\). At eleven there must be three nonzero dead labels,
  the forward cubic lives at just one of them, and the entire sixth
  pure space is dead. The remaining exact shape is described below.

The absolute count is independent of the unpublished joint-leakage
lemma. Only the separate, optional early-position corollary at the
end invokes that result. The published sources are
DIRK-EVEN-TIGHT-BORDERS.md and the clock-projection argument in
dirk14-width-twenty-zero-pooled-sixth-clock-localization/README.md,
at main 29c2d2ad3.

## 1. The mask count, exactly

Use \(B=\operatorname{diag}(b)\), \(Z\) the coordinate space on the
dead positions, \(h=\dim(F_6^+\cap Z)\), and \(q=\operatorname{rank}
(F_6^-|_Z)\). A restriction to \(Z\) means restriction to its
coordinate set. The exact seam gives \(E_7^+=(F_6^-)^\perp\) and
\[
 (F_7^-)^\perp=E_6^+\oplus \mathbb R e_{20},\qquad
 f_6^\pm=5,\quad f_7^\pm=7 .
\]
Here the terminal weight is nonzero and the terminal clock is one.
The second displayed seam follows also by dimension: both \(E_6^+\)
and the literal reflected-origin read \(e_{20}\) kill \(F_7^-\),
and the remote axis is not in \(E_6^+\).

On the dead mask the grade-seven reflected rank is exactly \(z-h\).
To see this take \(u+t e_{20}\in Z\) with \(u\in E_6^+\) and
polynomial model \(G\). Pair \(u\) with \(B(1-C)G(c)\).
The physical read vanishes and the degree-at-most-thirteen scalar
integral is \(\int_0^1(1-x)G^2\). Hence \(G=0\).
Now pairing the sum with the weight row forces \(t=0\).
Also \(BF_6^+\subset F_6^-\), by the true rooted product
with every forward profile through grade seven and the tight seam.
Its dimension is \(5-h\) and it vanishes on the dead mask. Thus
\[
             z-h=\operatorname{rank}(F_7^-|_Z)
                   \le q+2,\qquad q\le h,\qquad z\le2h+2. \tag{1}
\]
The rank formula works on any dead subset with its own \(h\), but
\(q\le h\) in (1) uses the **full** dead mask.

At equality \(z=2h+2\), the entire reflected seventh restriction
kernel is \(BF_6^+\): both have dimension \(5-h\).
This live image is clock-invariant because its clock advance stays
in the seventh space and still vanishes on the mask. If the origin
is live, the other seam gives
\[
             \dim(F_7^+\cap Z)=\dim(E_7^+\cap Z)=z-q.       \tag{2}
\]
In fact any grade-seven model of a dead-supported vector is
orthogonal to \(\mathcal P_6\) by paid pairs. Its origin read is
zero, so write this model as \(xP\), \(\deg P\le6\), and test
against \(P\): \(\int_0^1 xP^2=0\) proves purity. This avoids
needing a normalization for the seventh Legendre polynomial.

## 2. Three small actual-clock tests

Use either chronological word orientation, with \(X\) the clock
and \(N\) the lower triangular primitive after orienting coordinates,
\(g\) the seed and \(S\) the scalar output functional. For the
forward orientation these are \(C,A,\mathbf1,b^T\); for the
reflected orientation they are \(I-C,A^T,b,\mathbf1^T\) with
physical order reversed. Write
\[
 \Delta(p)=N p(X)g-(Jp)(X)g,\qquad {\cal L}=XN-NX-N^2 ,
 \qquad Jp(x)=\int_0^x p .
\]
Then \(\Delta(p)\in F_{\deg p+1}\) and
\({\cal L}p(X)g\in F_{\deg p+2}\). The latter follows from
\(xJ-Jx-J^2=0\), and the commutator diagonal is \(-N_{ii}^2\).
Scalar exactness supplies at least five distinct nonzero seed
clock labels. Otherwise \(x\) times the square of their hull has
degree at most nine and a strictly positive integral but zero
scalar quadrature. This argument needs no endpoint assumption.

Always select the first occurrences **with nonzero seed** of
distinct nonzero labels outside the forbidden set (\(a\), then \(b\),
and so on). The prefix before \(a\) has seed-clock support only at
zero and the forbidden labels; through \(b\) add \(a,b\).
Causality then makes every specified polynomial input vanish
through the claimed prefix. No claim is made about the first
physical occurrence at a seed-dead row.

**Paid primitive read rank.** For \(m\) distinct nonzero labels \(Q\) put
\(H_Q=X\prod_{q\in Q}(X-q)\). For \(p\in H_Q\mathcal P_{k-m-2}\) the map
\(p\mapsto((Jp)(q))_{q\in Q}\) has kernel
\((H_Q^2\mathcal P_{k-2m-2})'\), with negative-degree spaces zero:
\(Jp\) has double roots at \(0,Q\) precisely when these reads vanish.
Its kernel dimension is \(\max(0,k-2m-1)\); thus it is injective through
output polynomial degree \(k=2m+1\). On an actual leading cut, if
\(\deg p\le k-1\) and a genuine \(f\in F_{k-1}\) matches \(p(C)g\) on
the entire cut (including any last diagonal input), then \(Nf-\Delta p\)
pays the primitive reads in \(F_k\), with the actual seed factors.
The matching and nonzero selected seeds must be earned separately.

**Sixth support at two nonzero labels is impossible.** Suppose
all sixth pures were supported on zero and at most two nonzero
labels. Let \(H\) be the monic hull of those nonzero labels and
\(Q=xH\), so \(\deg Q\le3\). At the first outside read \(a\),
\(({\cal L}Q(X)g)_a=-N_{aa}^2 Q(a)g_a=0\), since the whole
input is zero before that read. The nonzero factors force
\(N_{aa}=0\). Here and below a subscript \(a\) means the chosen
physical stage, not its value as an index. The input \(xH^2\)
has degree at most five and is likewise zero before that read;
its sixth-paid primitive discrepancy is zero at \(a\).
This would give \(\int_0^a xH(x)^2\,dx=0\), impossible for nonzero
real \(a\), also when \(a<0\).

**At least two sixth reads outside \(\{0,\lambda\}\).** Put
\(Q=x(x-\lambda)\) with \(\lambda\ne0\) and take the first two
outside labels \(a,b\), distinct and nonzero. Some sixth pure
has a nonzero read at \(a\), by the preceding commutator and
square argument if all sixth reads at that row were zero.
If the sixth restriction to these two rows had rank at most one,
each sixth pure with zero \(a\)-read would have zero \(b\)-read.
Take \(R=(x-a)Q\). The commutator on \(R(X)g\) is paid at grade
five, reads zero at \(a\) by causality, and therefore kills the
diagonal at \(b\). Consequently the three sixth-paid primitive
columns for \(R,xR,x^2R\) read exactly minus their integrals at
\(a,b\), times their respective nonzero seed entries. At \(a\)
the input includes zero; at \(b\) it need not, but its diagonal
is zero.

These two vectors of integrals are linearly independent. Scale
\(a\) to one, put \(s=\lambda/a,\ t=b/a\), and write
\(R_a(x)=x(x-1)(x-s)\). The minors for the integral powers \(1,x\)
and \(x,x^2\), after removing the nonzero factors
\(-t^2(t-1)^2/120\) and \(-t^3(t-1)^2/360\), respectively, are
\[
 v=5s^2-4st-3s+2t,\qquad u=6s^2-5st-4s+3t.
\]
If both vanish, \(5u-6v=3t-(t+2)s\), so \(t\ne-2\) and
\(s=3t/(t+2)\). In \(v\) this gives
\(-10t(t-1)^2/(t+2)^2\ne0\).
Thus the sixth space restricted outside \(\{0,\lambda\}\)
has rank at least two, and its supported subspace has dimension
at most three.

**Seventh support at three nonzero labels is impossible.** If
the entire seventh pure space were supported on zero and three
nonzero labels, put \(Q=xH\) for their monic cubic hull \(H\).
At \(a\) and \(b\) respectively, use the commutators on \(Q\)
and \((x-a)Q\), paid at grades six and seven. The inputs vanish
strictly before their rows, so both diagonals are zero. At \(a\)
the three primitive inputs \(Q,xQ,x^2Q\) are paid through grade
seven and hence their exact integrals vanish. After scaling \(a\)
to one, the unique monic cubic orthogonal to \(1,x,x^2\) for
\(x\,dx\) is
\[
                 H_1(x)=x^3-\frac{12}{7}x^2+
                           \frac67x-\frac4{35}.
\]
Substitution verifies the three moments; the positive Gram of
quadratics proves uniqueness. This scaling also works for
negative \(a\), as the \(j\)-th equation has the nonzero factor
\(a^{5+j}\). At \(t=b/a\), the two primitive inputs
\(D=x(x-1)H_1\) and \(xD\) must again integrate to zero.
Their integral values are
\[
 \frac{t^2(t-1)^2(5t-2)(7t-6)}{210},\qquad
 \frac{t^3(t-1)^2(30t^2-35t+8)}{210}.
\]
Outside \(t=0,1\) a zero of the first is \(2/5\) or \(6/7\),
neither of which zeros the second. This contradiction proves
the test. Fewer than three nonzero support labels already
failed at sixth grade.

## 3. Counts and the residual at eleven

Apply the first two sixth tests to \(F_6^+\cap Z\): \(h\le3\)
for \(\{0,\lambda\}\), and \(h\le4\) for at most two nonzero
dead labels (zero allowed). Equation (1) yields \(z\le8,10\).
At \(z=8\) in the first mask the invariant live image is two
dimensional; its support must be **two distinct new nonzero
clock labels**, neither a dead label, by the two-nonzero sixth
test. At \(z=10\) in the second mask the invariant live image is
a line, at a nonzero clock absent from the mask, and the mask
must use both nonzero labels. These assertions use direct
diagonal spectral splitting of the indicated one- or two-dimensional
live image, not an invariant forward lift.

For exactly three nonzero dead labels the origin is live.
If \(z=12\), (1) forces \(h=5,q=5\), and (2) puts the entire
seventh pure space inside the dead mask. This violates the
three-nonzero seventh test. Larger \(z\) already contradict
(1), giving \(z\le11\). At \(z=11\), (1) still forces \(h=5\),
and (2) plus the seventh support obstruction forces \(q=5\).
Write \(V=F_6^+\). Then
\[
 V\subset Z,\qquad F_7^+\cap Z=V+CV,\qquad
 \dim(V+CV)=6,\qquad \dim (V+CV+C^2V)=7.                 \tag{3}
\]

Here is the invariant-enlargement guard used for (3) and below.
An invariant \(K\) with \(F_j\subset K\subset F_{j+1}\) is
impossible if \(f_{j+1}-f_j<r\), for \((j,r)=(4,2),(5,2),(6,3)\).
Echelon-project the single-clock blocks of \(K\) at their first
pivots. The projection \(\pi\) commutes with the clock and is
causal before deleting pivots; reinserting zeros \(E\) gives
the retained lower triangular primitive \(\pi NE\). Scalar
moments survive because \(K\) is pure. Its discrepancy range
on degree-at-most-\(j\) polynomials lies in
\(\pi(F_{j+1}+NK)\) of dimension at most
\((f_{j+1}-\dim K)+(\dim K-f_j)\), since \(NF_j\subset F_{j+1}\).
At the first \(r\) distinct nonzero seed labels of the projected
system, take \(p=x\prod_{i=1}^r(x-a_i)\cdot\mathcal P_{r-1}\).
These inputs vanish through the last such witness, so provide
\(r\) independent primitive reads: a joint kernel primitive
would have \(r+1\) double roots in degree at most \(2r+1\).
This proves the guard. In (3), \(V+CV\subset F_7^+\cap Z\)
cannot be invariant and so has rank six. Its next increase is
at most one (advance modulo \(V+CV\) using one new generator).
It is nonzero by the same guard. The resulting rank-seven
space is invariant since \(C\) has three labels on the mask.

Let \(K_2=V+CV+C^2V\), and let a nonzero row \(\ell\) on \(K_2\)
have kernel \(V+CV\). The rows \(\ell,\ell C\) are independent,
as otherwise that kernel would be invariant. Hence \(V\) is
their common kernel. Also \(\ell C^2\) is independent of both,
as otherwise \(V\) would be invariant. The invariant part of
\(V\) is therefore
\[
         U=\operatorname{Ann}_{K_2}(\ell,\ell C,\ell C^2),
         \qquad \dim U=4.
\]
Indeed no higher power is needed due to the three-point clock
polynomial. Every clock eigenvector in \(F_7^+\cap Z\) is
already in \(U\). Moreover \(F_5^+\subset U\) since both a fifth
pure and its first clock advance are in \(V\). Fifth pure rank
four would give \(F_5^+=U\) and contradict the invariant guard
at \(5\to6\); hence \(f_5^+=3,\ f_4^+=2\).
The guard at \(4\to5\) gives
\(F_5^+=F_4^++CF_4^+\) and then the spectral hull of \(F_4^+\)
must be all of \(U\): rank three would be an invariant
enlargement at \(4\to5\).

The forward cubic \(d=Ac^2-c^3/3\) is on only one clock.
Otherwise \(d,Cd\) span \(F_4^+\) and their spectral hull on
three labels has rank at most three. Its one label is \(c_2\):
if \(c_2=0\) all positive words would vanish on the first two
rows, contrary to full \(E_{11}^+\), and then \(C(2)\) gives
\(d_2=c_2^3/6\ne0\). In particular row two is dead.
For \(H=Ad\), the two vectors \(d,H\) span \(F_4^+\), since a
common \(A,C\) eigenline \(\mathbb R d\) with zero weight
would annihilate the full reflected flag. Thus the three
clock dimensions of \(U\) are \(2,1,1\), with two on \(c_2\).
The cubic has at most two distinct nonzero raw values: if
\(d^2\notin\mathbb R d\), the localized \(H\) read on \(c_2\)
is a linear combination of \(d,d^2\) with nonzero \(d^2\)
coefficient. Since the actual rooted product \(dH\) is a
seventh pure supported on that same dead clock, it belongs
to \(U\) there. It follows that \(d^3\in\operatorname{span}(d,d^2)\),
forcing a common quadratic on the nonzero values. If \(d^2\)
is proportional to \(d\), only one nonzero value occurs.
All this describes a remaining case, not its exclusion.

## 4. The surviving eleven-stage zero-weight mask

**New result.** If all weighted clock pools of the one live seventh
direction are zero, there is **no nonliteral zero-diagonal endpoint**.
In particular, by the published five-zero endpoint theorem, that
branch is impossible with exactly five zero diagonals. If any pool
is nonzero, the first two distinct nonzero live clocks outside
\(\Lambda\) both debut at proper live zero-diagonal stages. The latter
branch is not excluded.

### The pool split and exact clock inventory

The nine live positions include literal row 1, at clock zero and
with zero diagonal, and literal row 20, at clock one and with zero
diagonal. Here live means nonzero individual output weight.
Row 1 is live because none of the dead labels is zero.
Let \(w\) be a nonzero vector in the live image of \(F_7^+\); use
\(\beta_\theta=\sum_{c_i=\theta}b_i\) for the quadrature pool and
\(M_\theta=\sum_{c_i=\theta}b_i w_i\) for the pure pool (only live
indices matter). Then \(w_1=0\), and the seven scalar moments
\(\sum_\theta M_\theta\theta^j=0\) for \(0\le j\le6\) are paid.

There are at least seven distinct **nonunit** labels with
\(\beta_\theta\ne0\): otherwise integrate \(1-x\) times the square
of their at-most-six-label hull, of degree at most thirteen.
The scalar value is zero while the integral is strictly positive.
With literal terminal row 20 this ensures at least eight distinct
live numerical labels; at most one label can be doubled, and no
label can be tripled.

Use the terminal model from DIRK-EVEN-TIGHT-BORDERS.md, scaled as
\[
 {\cal T}(x)=56b_{20}xD(x),\qquad
 D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1.
\]
Thus \(D(1)=1\); it is the normalized derivative of the shifted
Legendre polynomial of degree seven and its six roots are all in
\((0,1)\) by the positive Jacobi orthogonality. The literal
axis difference \(e_{20}-{\cal T}(c)\) is a seventh pure, so its
live image is a multiple of \(w\).

* **Some \(M_\theta\ne0\).** Vandermonde forces at least eight
  distinct nonzero pure pools. Since \(w_1=0\), all the other
  eight live sites have nonzero read and are at distinct clocks.
  In particular the unit clock is unique among live stages (the
  terminal), and \(w_{20}\ne0\); terminal order is exactly six,
  since all sixth rooted pures vanish there and some seventh pure
  does not. If \(b_{20}\ne1/56\), the terminal axis difference
  has nonzero live image. Since the model vanishes at zero, this
  implies there is no other live origin and there are nine
  distinct live clocks; every nonterminal live site other than
  row 1 avoids all roots of \({\cal T}\). If \(b_{20}=1/56\),
  the terminal axis difference has zero terminal read and hence
  zero live image. Every nonterminal live clock is a root of
  \(xD(x)\). There are seven such roots and eight nonterminal
  live sites, and the seven nonterminal sites besides row 1
  have distinct clocks. Thus there is exactly a doubled live
  origin and all the other clocks are the usual eight-point
  Lobatto inventory, each occurring once among the live sites.

* **All \(M_\theta=0\).** The nonzero \(w\) is confined to the
  unique live double, at a clock denoted \(\tau\), with both
  reads nonzero. It cannot be a double at zero, since the live
  read at literal row 1 is zero. It also cannot be at a member
  of \(\Lambda\): otherwise the entire seventh pure space would
  be supported on just the three dead numerical labels, ruled
  out by the audited three-clock support test. The terminal
  axis difference is zero-pooled as well, whether its live image
  is zero or nonzero. At each nonunit label its pool is
  \(-{\cal T}(\theta)\beta_\theta\), and at the unit it is
  \(b_{20}(1-56\beta_1)\). Thus the seven distinct nonunit
  quadrature labels with nonzero pool are exactly the seven
  roots of \(xD(x)\), and \(\beta_1=1/56\). Since there is
  already a double, the entire live inventory consists of
  these eight Lobatto clocks with the single nonzero label
  \(\tau\) doubled. If \(\tau\ne1\), \(w_{20}=0\) and
  \(b_{20}=1/56\); the terminal has order at least seven.
  If \(\tau=1\), the *additional* live unit stage has nonzero
  output weight, so \(b_{20}\ne1/56\), and terminal order is
  exactly six.

As a separate location check in either branch, row 19 is live
and nonunit. The published DIRK14-TWO-TERMINAL-ROWS.md, under
the literal ends and exact \(C(2),D(2)\) already supplied here by
the tight borders, gives \(t\ge18\) for the last nonzero read of
\((I-C)b\). If \(t=18\), both 19 and 20 are live unit stages
distinguished on an actual profile through grade six. This is
impossible here because \(F_6^+\) is dead and the models agree
there. Thus \(t=19\). None of the endpoint arguments below needs
this location check.

### Chronological diagonals without assuming numerical clock order

Select \(a\) and \(b\) as the values at the **first occurrences
of the first two distinct nonzero numerical labels outside
\(\Lambda\)**, in forward physical order. Refer also to their
physical rows by their labels. These rows are live because all
dead clocks lie in \(\Lambda\). There are at least four distinct
nonzero labels outside \(\Lambda\) among live stages (there are
at least eight distinct live labels including zero), so neither
witness is the literal terminal. No inequality \(a<b\) is assumed.

Let \(H\) be the monic cubic hull of \(\Lambda\), \(Q=xH\),
and \(R=(x-a)Q\). Define \(Jp(x)=\int_0^xp\), true primitive
defect \(\Delta(p)=Ap(c)-(Jp)(c)\), and the commutator
\({\cal L}=CA-AC-A^2\). Before the row of \(a\), \(Q(c)\)
vanishes; before the row of \(b\), \(R(c)\) vanishes (including
all repeats at \(a\)). Since \({\cal L}Q(c)\) is sixth pure
and the row of \(a\) is live, \(a_{aa}=0\). Consequently
\[
                   JQ(a)=J(xQ)(a)=0.                     \tag{4}
\]
The primitive inputs have degrees four and five. All three
dead labels must actually occur before \(a\); if fewer did,
the shorter polynomial \(x\) times the square of their hull
would have degree at most five, vanish strictly before \(a\),
and with zero diagonal would give a nonzero integral equal to
zero. This is an inventory assertion, not that their clock
values must be numerically below \(a\).

The seventh pure \({\cal L}R(c)\) has zero \(a\)-read by
causality (the input is zero through \(a\)). If \(w_a\ne0\),
it must have zero reads on all live stages and hence \(a_{bb}=0\)
because \(R(b)\ne0\). If \(w_b=0\) instead, its \(b\)-read
still vanishes directly and likewise \(a_{bb}=0\).

#### Nonzero-pool case

In this case \(w_a,w_b\ne0\), so both diagonals are zero.
Both clocks are **proper** (different from 0 and 1): the only
live unit clock is literal row 20, already excluded as a
witness. The model separation also implies
\(J(x^2Q)(a)\ne0\). Indeed if it vanished, (4) would fix the
scaled cubic to \(H_1\) below; the seventh \(\Delta(xR)\)
then vanishes at \(a\), so also at \(b\). The sixth \(\Delta(R)\)
already vanishes at \(b\); with zero diagonal there this gives
the two impossible common-zero equations for \(H_1\) below.

This is an exact restriction for the existing five-zero
classification, not a new unrestricted exclusion. With exactly
five diagonal zeros, the literal endpoints and the two proper
live zeros consume four. The published theorem cited below
forces the fifth to be a nonliteral endpoint zero. If
\(b_{20}\ne1/56\) there is no living endpoint repeat, so this
must be a dead unit-clock zero diagonal, and no other dead
diagonals can vanish. If \(b_{20}=1/56\), it can instead be
the second live origin. That extra origin cannot occur until
at least three distinct nonzero outside labels have appeared:
otherwise the two paid zero reads \(\Delta(Q)\), \(\Delta(xQ)\)
there force all \(Q\)-weighted outside taps to vanish by the
two-node Vandermonde test, and then \(\Delta(x^2Q)\) would
also vanish there, contrary to its nonzero live image from \(a\).
All nonzero outside clocks have just one physical occurrence
in this case (they are not dead and the live duplicate is
only at zero).

#### Zero-pool case, first reduce the doubled label to \(b\)

If \(\tau\notin\{a,b\}\), sixth and seventh pures both vanish
at the two witness rows. Both diagonals are zero. At the row
of \(a\) equation (4) and \(J(x^2Q)(a)=0\), after scaling
\(a\) to one, fix the monic cubic to
\[
 H_1(x)=x^3-\frac{12}{7}x^2+\frac67x-\frac4{35}.
\]
The scale is legitimate since \(a\ne0\). At \(t=b/a\) the two
primitive tests \(R,xR\) have zero exact integrals, with the
factors
\[
 V_1(t)=\frac{t^2(t-1)^2(5t-2)(7t-6)}{210},\qquad
 W_1(t)=\frac{t^3(t-1)^2(30t^2-35t+8)}{210}.
\]
These cannot both vanish when \(t\ne0,1\): at \(2/5\) and
\(6/7\) the last quadratic equals \(-6/5\) and \(2/49\),
respectively.

If \(\tau=a\), at \(b\) the seventh live read is zero, and
the diagonal there is zero as above. At \(a\) only the two
equations (4) are used. The normalized monic cubic now has
the form \(H_1+\rho H_2\), with
\(H_2=x^2-6x/5+3/10\): both are orthogonal to \(1,x\) for
\(x\,dx\) on \([0,1]\), and the positive two-dimensional
Gram gives the claimed affine line. At \(b\) the moments of
\(R\) and \(xR\) still vanish. This is the two-column integral
system at \(t\) for \(x(x-1)H_1,x(x-1)H_2\) with coefficient
vector \((1,\rho)\). Its determinant is
\[
 -\frac{t^6(t-1)^2}{126000}
 (100t^4-460t^3+819t^2-672t+210).
\]
Thus \(P(t)=100t^4-460t^3+819t^2-672t+210=0\).
But in this pool case \(a,b\) are nonzero Lobatto labels, so
\(F(a)=F(ta)=0\) for \(F(x)=(x-1)D(x)\). Consequently
\(\operatorname{Res}_x(F(x),F(tx))\) must vanish at \(t\).
The enclosed exact replay verifies that \(P\) and that
**full** resultant are coprime modulo 101: the determinant
polynomial has degree 49 before and after reduction, and its
modular remainder in ascending powers modulo \(P\) is
\((70,11,69,39)\) with gcd one. The polynomial \(P\) has
leading coefficient 100, \(F\) has leading coefficient 429,
and all denominators of the moment expressions are units
modulo 101. Hence their rational gcd is one. The original
ratios have \(t\ne0,1\) because both clocks are nonzero and
distinct. No resultant factors at \(0,1\) are removed or
assumed absent; the replay uses the full padded Sylvester
determinant, and \(P(0)=210,P(1)=-3\) are units mod 101.

Both alternatives are impossible, so **\(\tau=b\)**.

#### Zero-pool case, endpoint absence and the exact-five consequence

Now \(w_a=0\), so normalized \(H=H_1\) by (4) and
\(J(x^2Q)(a)=0\). The clock \(a\) is an interior Lobatto
root: it is nonzero; if \(a=1\), since \(\tau=b\ne a\),
there is just one live unit stage, literal row 20, which
cannot be the first outside witness. All roots of \(H_1\)
are strictly in \((0,1)\), since it is the monic cubic
orthogonal to \(1,x,x^2\) for the strictly positive weight
\(x\,dx\) on that interval. For example, if fewer than three
interior sign changes existed, multiplication by their
degree-at-most-two hull would give a nonzero fixed-sign
integral. Therefore **all three dead clocks lie strictly in
\((0,a)\)** and are proper.

At the physical row of \(b=\tau\), the grade-six condition
\(\Delta(R)_b=0\) pays its actual diagonal exactly:
\[
                         a_{bb}=JR(b)/R(b).
\]
Here \(R(c)\) vanishes on the entire strictly earlier prefix,
and \(R(b)\ne0\) as \(b\) differs from zero, \(a\), and the
three dead labels. For \(\tau=1\), \(t=b/a>1\), so \(V_1(t)\)
is nonzero and the extra unit diagonal \(a_{bb}\) is nonzero.
For proper \(\tau=b\) the same holds: the other possible
roots of \(V_1\) give \(b/a=2/5\) or \(6/7\), but the replay
checks that \(D(x)\) is coprime to each \(D((2/5)x)\) and
\(D((6/7)x)\) modulo 101. (Both \(a,b\) are then interior
Lobatto roots.) This last nonunit-diagonal detail is not
needed for the endpoint absence.

It follows, **without a diagonal-count assumption**, that there
is no nonliteral zero-diagonal endpoint in the zero-pool
branch. Indeed there is no nonliteral clock-zero stage.
If \(\tau\ne1\), there is no nonliteral unit stage. If
\(\tau=b=1\), \(b\) is the **first chronological unit
occurrence**, strictly before the literal terminal. Its
diagonal has just been proved nonzero. The only other unit
occurrence is physical row 20, whose diagonal is zero by
the literal terminal identity and does **not** qualify as
nonliteral. No dead stage is at an endpoint.

The independently audited theorem
DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md, section
“A consequence at width twenty,” says that a real ordinary
width-20 order-14 tableau with **exactly five zero diagonals**
must have a nonliteral zero-diagonal stage at clock 0 or 1.
Applying it excludes the entire zero-pool eleven-dead branch
at that exact diagonal count. Alternatively the endpoint
absence refutes any chart that assumes a nonliteral zero
endpoint independently. These endpoint arguments alone do not exclude other diagonal
counts. The next section removes the diagonal-count assumption.

### Exact replay

The [Python replay](dirk14-eleven-dead-terminal-pools-replay.py) uses rational arithmetic for the
moment determinant and only a 14-by-14 padded Sylvester
determinant at 50 distinct field samples for the modular
resultant. Degree at most 49 follows because seven Sylvester
rows have entries of degree at most seven in the ratio.
Finite differences interpolate the full degree-49 polynomial
modulo 101, including any degree-drop specialization in a
matrix row (e.g. \(t=0\)). The following expected output
is sealed with the replay:
\[
 (\deg {\rm Res},\,{\rm Res}\bmod P)=(49,\,(70,11,69,39)),
 \qquad \gcd=1 .
\]
It is an arithmetic check of the scalar exclusions, not a
native Lean verification or a search over tableaux.

## 5. Excluding the zero-pooled branch without counting diagonals

In the zero-pooled branch, §4 gives \(\tau=b\), so every seventh pure vanishes at the physical row \(r\) of the first outside clock \(a\). The commutator gives \(a_{rr}=0\), and all earlier clocks belong to \(\{0\}\cup\Lambda\). By §3, \(F_5^+\) is contained in the clock-invariant space \(U\subset F_6^+\). We show that these statements already contradict the paid primitive identities.

Put \(Q(x)=x\prod_{\lambda\in\Lambda}(x-\lambda)\), of degree
four. The scalar primitive discrepancy
\[
                 v=AQ(c)-(JQ)(c)
\]
is a genuine fifth pure, hence belongs to \(U\). Every entry
of \(Q(c)\) before \(r\) is zero, so triangularity gives
\[
                         v_j=-JQ(c_j)\quad(j<r).
\]
For \(\lambda\in\Lambda\), let \(P_\lambda\) be the ordinary
coordinate projection to the full physical clock block
\(c_j=\lambda\). It equals a polynomial in the actual
diagonal clock matrix by finite spectral interpolation.
Because \(U\) is invariant, \(P_\lambda v\in U\subset F_6^+\);
no polynomial degree is charged for this projection. Its
actual primitive therefore lies in \(F_7^+\), whose \(r\)-read
is zero. The projected entry at \(r\) also vanishes as
\(c_r=a\notin\Lambda\). Consequently
\[
 0=(A P_\lambda v)_r
  =-JQ(\lambda)
       \sum_{\substack{j<r\\c_j=\lambda}}a_{rj}.
\]
Every displayed raw tap pool is nonzero. Indeed the exact
primitive through input degree five at this row, applied to
\(x\prod_{\mu\in\Lambda,\,\mu\ne\lambda}(x-\mu)^2\), sees
just that pool: the polynomial vanishes on every other
earlier clock and the diagonal is zero. Its integral from
0 to \(a\) is strictly nonzero (rescale \(x=at\) to get
\(a^6\) times the integral of \(t\) times a square on \([0,1]\)).
The factor evaluated at \(\lambda\) is also nonzero.

Thus \(JQ(\lambda)=0\) for all three dead labels. Together
with \(JQ(0)=0\) and the derivative \(Q\) vanishing at these
four distinct points, this gives four double roots for the
nonzero degree-five polynomial \(JQ\), a contradiction.

## 6. Two mandatory stages between the first outside receivers

Let \(i<j\) be the first two distinct nonzero clocks outside the dead set, as in §4. The zero-pooled branch has been excluded. We prove that every row between \(i,j\) is dead, and that at least two distinct dead clocks in this gap contribute nonzero two-step products from \(i\) to \(j\). In particular \(j\ge i+3\).

### Paid normalization and actual row pools

Scale the clock and primitive by \(a=c_i\ne0\), writing
\(x=c/a,\ X=C/a,\ N=A/a\). This is an algebraic scale of the
rooted profiles, not an assertion of global order at a new
endpoint. The same pure spaces contain the deviations
\[
                     \Delta(p)=Np(x)-(Jp)(x),\qquad
                     Jp(y)=\int_0^y p(u)\,du ,
\]
through grade \(\deg p+1\), and both advances preserve the
usual grade increments. Write \(t=x_j\), \(x_i=1\), and write
\(\Lambda\) for the three scaled dead labels. Then
\(t,1,0\) are distinct, neither \(1\) nor \(t\) lies in
\(\Lambda\), and \(0\notin\Lambda\). Put
\[
 W=w_j/w_i,\quad H(x)=\prod_{\lambda\in\Lambda}(x-\lambda),
 \qquad Q=xH,\qquad R=(x-1)Q .
\]
The clock \(1\) of this normalization is the clock of \(i\),
not the literal RK terminal clock in the original variable.
It occurs only at row \(i\): its clock is absent from the
dead set, the literal live first clock is zero, and the
other eight live clocks are distinct. All entries of
\(Q(x)\) strictly before row \(i\) are zero, and on the
strict prefix before \(j\) its only possible nonzero entry
is at row \(i\). This follows from the chronology defining
the two selected labels; an earlier repeat at zero or at a
dead label would still have \(Q(x)=0\).

The paid \(\Delta(Q)\) and \(\Delta(xQ)\) vanish at the live
witnesses. The zero diagonals give
\[
 JQ(1)=J(xQ)(1)=0,\qquad
 N_{ji}Q(1)=JQ(t)=J(xQ)(t),\qquad JR(1)=JR(t)=0.
\]
The seventh pure \(\Delta(x^2Q)\) has row reads
\(-J(xR)(1)\) and \(-J(xR)(t)\), so
\(J(xR)(t)=WJ(xR)(1)\). In fact \(J(xR)(1)\ne0\), by the
nonzero-pool terminal note: otherwise the moment at row
\(i\) fixes \(H=H_1\) below and the zero live image of
\(\Delta(x^2Q)\) gives the incompatible two roots at \(t\).
For later use define the signed integral
\[
         {\cal I}(p)=Jp(t)-WJp(1).
         \qquad {\cal I}(R)={\cal I}(xR)=0.               \tag{1}
\]

For a dead clock label \(\lambda\), let \(\kappa_{i\lambda}\)
be the sum of the entries of row \(i\) of \(N\) at that
clock, and similarly \(\kappa_{j\lambda}\); lower triangularity
and \(\lambda\ne1,t\) place those entries in the strict
respective prefixes. The degree-three polynomial
\(L_\lambda=Q/(x-\lambda)\) is \(Q'(\lambda)\) at its own
label and zero at the other old labels and at zero.
Its truly paid primitive reads give
\[
 \begin{aligned}
 Q'(\lambda)\kappa_{i\lambda}&=J L_\lambda(1),\\
 Q'(\lambda)\kappa_{j\lambda}
     &=J L_\lambda(t)-N_{ji}L_\lambda(1).
 \end{aligned}
\]
It follows that
\[
 (1-\lambda)Q'(\lambda)(\kappa_{j\lambda}-W\kappa_{i\lambda})
                    =-{\cal I}(R/(x-\lambda)).            \tag{2}
\]
Indeed \((1-\lambda)L_\lambda-Q=(1-x)L_\lambda\);
the tap term multiplied by \(1-\lambda\) is \(JQ(t)\),
and \(JQ(1)=0\).

### Two pool mismatches for every real ratio and weight contrast

The equality \(\kappa_{j\lambda}=W\kappa_{i\lambda}\)
can hold at **at most one** dead label. Otherwise, on naming
the other label \(\nu\), equations (1) and (2) would show
\({\cal I}(G p)=0\) for every \(p\in\mathcal P_2\) with
\(G=x(x-1)(x-\nu)\). To see the span explicitly: the two
divided polynomials \(R/(x-\lambda)\) span \(G,xG\),
and adjoining \(R\) fills \(G\mathcal P_2\) by the different leading degrees.

Here is a direct sign contradiction, valid for arbitrary
real \(W\), including zero, and all real \(t\ne0,1\).
Start with multiplier \(p=x-\nu\). Then
\(Gp=x(x-1)(x-\nu)^2\). In the following cases the density
of \({\cal I}\) is constant on each indicated open
interval; if the products have opposite signs, use the
specified extra factor (otherwise omit it):
* If \(t>1\), the density on \((0,1)\), \((1,t)\) is
  respectively \(1-W,1\). The extra factor \(x-1\) flips
  exactly the first interval.
* If \(0<t<1\), the density on \((0,t)\), \((t,1)\) is
  respectively \(1-W,-W\). The extra factor \(x-t\) flips
  exactly the first interval.
* If \(t<0\), the density on \((t,0)\), \((0,1)\) is
  respectively \(-1,-W\) (the first integral is reversed).
  The extra factor \(x\) flips exactly the first interval.

At least one density is nonzero and both intervals have
positive length. A zero density needs no sign choice.
Thus the modified integrand has a fixed sign and is
nonzero off finitely many points in a nonzero interval,
a contradiction. The chosen multiplier has degree at most
two, which is within the available degree.

### Spectral localization upgrades both mismatches to retaps

A mismatch on \(\lambda\) cannot be hidden by a zero
primitive value. The two equations at \(1\) give
\(H=H_1+\rho H_2\), where
\[
 H_1=x^3-12x^2/7+6x/7-4/35,\qquad
 H_2=x^2-6x/5+3/10 .
\]
Both have the required orthogonality to \(1,x\) for \(x\,dx\)
on \([0,1]\); positive Gram for linears gives uniqueness of
the indicated affine line of monic cubics. For \(P_k=J(xH_k)\),
\[
 P_1=x^2(x-1)(7x^2-8x+2)/35,\quad
 P_2=x^2(x-1)(5x-3)/20,\quad
 H_2P_1-H_1P_2=-x^3(x-1)^2(5x^2-6x+2)/100 .
\]
The last quadratic has discriminant \(-4\), so the determinant
is nonzero at every real \(\lambda\ne0,1\). Simultaneous
\(H(\lambda)=0,\ JQ(\lambda)=P_1(\lambda)+\rho P_2(\lambda)=0\)
is impossible.

Let \(P_\lambda^{\mathrm{clk}}\) be the diagonal spectral
projection onto the **entire physical** clock block \(\lambda\);
it is not a projector onto dead indices alone. As in the
invariant primitive argument,
\(\Delta(Q)\in F_5^+\subset U\) and
\(P_\lambda^{\mathrm{clk}}\Delta(Q)\in U\subset F_6^+\).
Its actual \(N\)-advance belongs to \(F_7^+\). Thus its two
live reads at \(i,j\) have ratio \(W\) (in the sense of a
linear equality even if both vanish). The first is
\(-JQ(\lambda)\kappa_{i\lambda}\); the second is
\[
 Q(1)\!\!\sum_{\substack{i<k<j\\x_k=\lambda}}
       N_{jk}N_{ki}-JQ(\lambda)\kappa_{j\lambda}.
\]
Here on that block prior to \(j\),
\(\Delta(Q)_k=N_{ki}Q(1)-JQ(\lambda)\), with \(N_{ki}=0\)
if \(k<i\); the block excludes \(i,j\) themselves. Therefore
\[
 \sum_{\substack{i<k<j\\x_k=\lambda}}N_{jk}N_{ki}
  =\frac{JQ(\lambda)}{Q(1)}
     (\kappa_{j\lambda}-W\kappa_{i\lambda}).                \tag{3}
\]
Every nonzero mismatch pays a genuine nonzero two-hop sum;
there are at least two such labels. Nonzero of these sums
is scale invariant in the original \(A\).

### Every strictly intervening physical stage is dead

Any physical clock strictly between the two selected rows
is zero, a dead label, or \(1\), by the definition of the
second distinct outside witness. Clock \(1\) cannot repeat
as shown above. If a live intervening row \(k\) were at
zero, \(\Delta(Q)_k=0\) forces \(N_{ki}Q(1)=0\), since the
polynomial read at zero is zero and \(i\) is the only
earlier nonzero input. Then \(\Delta(x^2Q)_k=0\) as well.
This is impossible because that seventh pure has nonzero
live image (its \(i\)-read is nonzero), and all nonorigin
live rows have nonzero read on the image line. A zero
clock cannot occur on a dead row because \(0\notin\Lambda\).

If instead an intervening **live** row \(k\) were at
\(\lambda\in\Lambda\), the equations
\(\Delta(Q)_k=\Delta(xQ)_k=0\) give
\(JQ(\lambda)=N_{ki}Q(1)=J(xQ)(\lambda)\). They are valid
even if \(k\)'s diagonal is nonzero because both current
polynomial inputs vanish at \(\lambda\).
Thus \(JR(\lambda)=0\). But \(JR\) already has double roots
at 0 and 1 (since \(R(0)=R(1)=0\)) and another distinct
root at \(t\) from (1). The root at \(\lambda\ne0,1,t\)
would be double since \(R(\lambda)=0\). This gives at
least seven roots counted with multiplicity for the
nonzero degree-six primitive. Contradiction.

Thus the interveners in (3) at the at least two different
labels are necessarily output-dead physical rows. This
conclusion does not depend on which of the relevant real
clock values lie between 0 and 1.

The strict prefix at \(i\), with its stage matrix and row-\(i\) output weights both divided by \(c_i\), is an actual order-six DIRK method: all forward rooted pure profiles through grade six vanish at \(i\), and the diagonal there is zero. Homogeneity in \(A\) divides the order-\(k\) condition by \(c_i^k\). The nonzero grade-seven bush discrepancy \(\Delta(x^2Q)_i\) shows that this prefix has exactly order six. The [native order-six lower bound](../lean/RKCert/ReviewedNative/DIRKOrderSix.lean) gives \(i-1\ge5\), hence \(i\ge6\) and \(j\ge9\).

## 7. The surviving branch has nine distinct live clocks

### The native receiver ratio

Write \(a,b\) for the **physical** clocks at the two proper
live receiver rows \(i<j\) outside the three dead labels.
Use \(t=b/a\ne0,1\) and \(W=w_j/w_i\). In the normalization of §6 the dead monic hull is \(H_1+\rho H_2\),
with
\[
 H_1=x^3-\frac{12}{7}x^2+\frac67x-\frac4{35},\qquad
 H_2=x^2-\frac65x+\frac3{10}.
\]
Put \(R_k=x(x-1)H_k\), \(R=R_1+\rho R_2\), and \(Jp(x)=\int_0^x p\).
The paid row comparisons give \(JR(t)=0\) and
\(J(xR)(t)=WJ(xR)(1)\); the latter denominator \(J(xR)(1)\)
is nonzero because the seventh pure used has nonzero live
read at row \(i\). Direct integration, with \(y\) a variable,
gives
\[
 \begin{array}{ll}
 JR_1(y)=y^2(y-1)^2(5y-2)(7y-6)/210,&
 JR_2(y)=y^2(y-1)^2(4y-3)/20,\\
 J(xR_1)(y)=y^3(y-1)^2(30y^2-35y+8)/210,&
 J(xR_2)(y)=y^3(100y^3-264y^2+225y-60)/600.
 \end{array}
\]
Thus \(J(xR)(1)=\rho/600\ne0\). The factor \(4t-3\) is
nonzero: at \(t=3/4\) the first integral \(JR_1(t)\) is
nonzero while \(JR_2(t)=0\). We may solve
\[
 \rho=-\frac{2(5t-2)(7t-6)}{21(4t-3)}.
\]
In particular both \(5t-2,7t-6\) are nonzero. Substitution
gives
\[
 W=-\,\frac{t^4 P(t)}{(5t-2)(7t-6)},\qquad
 P(t)=100t^4-460t^3+819t^2-672t+210.                       \tag{1}
\]
The printed polynomial identity is checked in the exact
replay. No ordering of \(a,b\) by value was imposed.

### Excluding the fixed Lobatto inventory

If \(b_{20}=1/56\), the terminal pool split gives exactly the
eight Lobatto nodes as live numerical clocks, with the
literal origin doubled by one other live stage and no other
repeat. Its monic scale is immaterial; write
\[
  D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1,
  \qquad F_8(x)=x(x-1)D(x).
\]
Both \(a,b\) are proper and hence distinct roots of \(D\).
Define the polynomial
\[
               K(z)=\int_0^1 \frac{F_8(x)-F_8(z)}{x-z}\,dx .
\]
At any root \(\theta\) of \(F_8\), scalar output order
through degree seven gives
\(\beta_\theta F_8'(\theta)=K(\theta)\), by quadrature of
the indicated quotient. Here \(\beta_\theta\) is the raw
quadrature pool. At \(a,b\) it is the individual nonzero
live weight. The six interior roots are simple (positive
Jacobi orthogonality), none is 0 or 1, and \(F_8'\) is
nonzero there; thus \(K(a),K(b)\ne0\).

The unique live seventh direction has one nonzero read on
each numerical node after omitting literal row 1 (the
other origin read remains). Its weighted pools through
degree six vanish. The moment kernel on eight distinct
nodes is one-dimensional, with coordinates
\(1/F_8'(\theta)\) by the leading-coefficient identity in
ordinary Lagrange interpolation. Hence
\(W=K(a)/K(b)\).
With (1) and \(t=b/a\) this implies \(E(a,b)=0\), where
\[
 E(s,u)=s^6(5u-2s)(7u-6s)K(s)+u^4P_h(s,u)K(u),\qquad
 P_h(s,u)=s^4 P(u/s).
\]
This polynomial equation contains no division by a clock
difference.

**Finite-free exact guard.** At the prime \(p=1237\) all
coefficients have well-defined reductions. In particular
constructing \(K\) involves only division by the integers one through eight, and the leading coefficient \(429\) of \(D\)
is a unit. Let \(d=D/429\), monic over \(\mathbb Z_{(p)}\),
and let \(B(s,u)=(d(u)-d(s))/(u-s)\), a monic polynomial
of degree five in \(u\). Then
\[
 \mathcal R=\mathbb Z_{(p)}[s,u]/(d(s),B(s,u))
\]
is finite free of rank thirty; both monic reductions are
available in order. Modulo 1237 the six roots of \(d\)
are distinct and equal to
\(\{184,435,507,731,803,1054\}\). Thus the field reduction of
\(\mathcal R\) is the product of the thirty copies of
\(\mathbb F_{1237}\) indexed by the ordered distinct root
pairs (at \(s\) a fixed root, \(B(s,u)=d(u)/(u-s)\)).
The [exact replay](dirk14-eleven-dead-no-lobatto-replay.py) evaluates \(E\) at all thirty pairs; the
product is \(422\ne0\). Consequently multiplication by
\(E\) has nonzero determinant over the rationals, and \(E\)
is a unit in \(\mathcal R\otimes\mathbb Q\).
Any distinct real \(D\)-root pair with \(E=0\) would give
an evaluation homomorphism from this rational algebra
sending a unit to zero, impossible. This proves the
Lobatto exclusion. It is a finite scalar certificate,
not a search over coefficients of Runge–Kutta tableaux.

### An earlier zero-diagonal pivot

The remaining nine-live-clock case has both proper live
receiver diagonals zero. In fact independently of the
Lobatto calculation, any nonzero-pool eleven-dead case
requires a third interior zero diagonal strictly before
row \(i\).

By the anchored kernel lemma in
DIRK-EVEN-TIGHT-BORDERS.md, the forward anchored grade-three
kernel of \({\cal L}=CA-AC-A^2\) has dimension at least
\(4-f_5^+=1\). Its nonzero columns are
\(u=G(c)+\alpha d\), with \(\deg G\le3\), \(G(0)=0\), and
\(d=Ac^2-c^3/3\). The genuine pure cubic \(d\) is on the
single dead label \(\lambda_0=c_2\) by the eleven-dead
flag. At row two \(d_2=c_2^3/6\ne0\) and
\(({\cal L}d)_2=-a_{22}^2d_2\ne0\) since
\(a_{22}=c_2/2\); the first row is zero. Thus a nonzero
kernel column is nonpure.

Suppose its onset were at or after row \(i\). All three
nonzero dead labels occur strictly before \(i\) by the
first receiver clock-inventory lemma. At the two labels
other than \(\lambda_0\) this yields zeros of \(G\).
If \(\alpha=0\), \(G\) has a fourth root at \(\lambda_0\)
in addition to those two and zero, impossible. Otherwise
at every earlier \(\lambda_0\) occurrence, \(d\) is a
common constant, necessarily \(d_2\ne0\). The genuine
\(Ad\in F_4^+\) vanishes at live row \(i\); but its row-\(i\)
value is then \(d_2\) times the total earlier raw tap pool
at \(\lambda_0\), nonzero by the paid degree-five test
\(x\prod_{\mu\ne\lambda_0}(x-\mu)^2\) at that zero-diagonal
receiver. Contradiction. Therefore every nonzero anchored
grade-three kernel column starts before \(i\). Its first
read is at an interior zero diagonal by lower triangularity
and the commutator diagonal \(-a_{kk}^2\) (the anchor
excludes literal row one).

The literal endpoints, this earlier pivot, and the two
proper live receiver zeros are distinct; at least five
diagonals vanish. If exactly five vanish, the endpoint
theorem in DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md forces a
nonliteral zero-diagonal endpoint. All nine live clocks
are now distinct, and the dead clock set omits zero.
Therefore the earlier pivot is a dead unit-clock stage
and is the unique extra interior zero. This does not
exclude exactly five: the surviving dead-unit placement
is an additional restriction.

## 8. At least six diagonal zeros in the eleven-dead case

Assume exactly five diagonals vanish. By the independently
audited endpoint theorem, DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md,
the one remaining interior zero, say \(k<i\), is a dead
clock-one stage: there is no dead clock-zero stage, and the
nine live labels are distinct. Thus the three interior zero
diagonals are precisely \(k<i<j\), and
\[
             P_3^+=\{k\},\qquad k\in P_5^+ .
\]
Here and below \(P_\ell^\pm\) are the genuine anchored
commutator kernel pivots from DIRK-EVEN-TIGHT-BORDERS.md, not
pivots of a normalized or folded tableau. The subsequent
contradiction uses the endpoint **clock value** \(c_k=1\);
it does not assume that stage \(k\) is live.

### Contact and visibility guards

Write \(L=CA-AC-A^2\). Anchoring removes exactly one
dimension from either grade kernel, by \(L\mathbf1=0\) and
\(L^{\mathsf T}b=0\) with nonzero anchor entries.
When \(f_5^\pm=3\), a singleton \(P_5^\pm\) therefore gives
unanchored grade-five kernel dimension two, while
\(\dim E_5^\pm=9\). The commutator image has dimension
seven and fills the corresponding \(F_7^\pm\) (actual
inclusion by the scalar \(xJ-Jx-J^2=0\)). If \(f_5^\pm=4\)
there are at least two anchored fifth pivots, since the
unanchored grade-five kernel has rank at least \(10-7=3\).
Both directions have at least one fifth pivot.

For the true ungraded kernel, remove the literal endpoints
from the interior matrix. In the right anchored system
the first coordinate is zero, the terminal axis is free,
and the terminal equation follows from \(b^{\mathsf T}L=0\),
\(b_{20}\ne0\). In the left anchored system the last
coordinate is zero, the origin axis is free, and the first
equation follows from \(L\mathbf1=0\). We may set both free
remote-axis coordinates to zero in finding interior pivots.
Eliminate the invertible lower triangular block on the
remaining nonzero diagonal positions \(D\); its diagonal is
\(-a_{rr}^2\). With \(Z=\{k,i,j\}\), the Schur matrix is
\[
                  K=L_{ZZ}-L_{ZD}L_{DD}^{-1}L_{DZ}.
\]
It is strictly lower triangular on the ordered three slots:
each product contribution from zero slot \(r'\) to \(r\)
requires \(r'<d'\le d<r\). Substituted right coordinates
at \(D\) only read strictly earlier zero slots; substituted
left coordinates only strictly later ones. Thus the
right first and left last true interior pivot sets are
**equal** to those read in \(\ker K,\ker K^{\mathsf T}\),
respectively. In particular \(k\) is a true left pivot
and \(j\) a true right pivot, regardless of Schur rank.

If \(LE_5^+=F_7^+\), any true left pivot column is in
\((F_7^+)^\perp=E_6^-\oplus\mathbb R e_1\), so after
subtracting its remote origin-axis component it still
has its same last interior pivot in \(E_6^-\).
If \(L^{\mathsf T}E_5^-=F_7^-\), the symmetric argument
subtracts the remote terminal axis from
\((F_7^-)^\perp=E_6^+\oplus\mathbb R e_{20}\)
and keeps the true right first pivot in \(E_6^+\).
Both are actual tight-middle seams, with no low-grade
assumption on the original true kernel vector.

**Low-side top-mark test at the clock-one pivot.** At a
matched pivot the supports meet only at its site; the
unmarked scalar product is \(S\ne0\). Take the orientation
in which the grade-three model is \(G(x)\), with at most
three occupied positive exponents (the anchoring removes
the constant). With \(\ell=13-(\text{sum of the grades})\)
and occupied exponents \(h\), put
\(u_h=g_h\int_0^1 x^{h+\ell}H(1-x)\,dx\). Each of the
\(\ell\) one-primitive tests of total advance length
\(\ell\) is zero because \(a_{rr}=0\), and gives
\(\sum_hu_h/(h+m)=0,\ 1\le m\le\ell\).
When \(\ell\ge3\), a square initial minor of this Cauchy
matrix separates all the occupied exponents, so
\(\sum_hu_h=0\). But the clock-only test gives
\(\sum_hu_h=\mu^\ell S\), where \(\mu\) is the clock in
the **grade-three orientation**. This contradiction only
requires \(\mu\ne0\), not \(1-\mu\ne0\).
In particular at \(k\) take the grade-three side
**forward**, with \(\mu=c_k=1\), and this forbids its
matching reverse grades five and six. No proper-contact
lemma requiring both clocks nonzero is used at the unit
stage. At proper \(j\) the same test with low side
reflected forbids \((6,3)\), since there
\(\mu=1-c_j\ne0\).

At the proper sites \(i,j\) we also use the published
(5,5) exclusion. For strictly disjoint supports of a
nonpure grade-three column and an opposite grade-five
column, use the disjoint scalar test if the other model
is nonzero, and the localized five-input test if the
opposite column is pure. These are the “Disjoint
constraint” and “Localized test for a pure opposite
column” in DIRK14-TEN-CLOCK-BB.md, and are used with the
grade-three side in its own orientation. Both tests were
already used with these scopes in the all-placement
five-zero theorem.

### Two cases exhaust the anchored fifth pivots

**If \(P_5^+=\{k\}\):** the forward image fills \(F_7^+\).
The true left pivot \(k\) is therefore visible at grade six
by the seam. It meets the forward grade-three pivot
\(k\) at forward clock one, forbidden by the low-side test.

**Otherwise:** \(P_5^+\) contains some proper pivot
\(l\in\{i,j\}\) as well as \(k\). Reverse \(P_5^-\)
cannot contain \(k\), by the forward-low \((3,5)\) test
at \(k\), and cannot contain \(l\), by the proper
\((5,5)\) theorem. Hence it is the singleton at the
remaining proper site \(s\). (If the forward set
contained both proper sites, the reverse set would be
empty and already impossible.) Thus \(f_5^-=3\) and the
reverse \(P_3^-\) is also the singleton at \(s\), since
\(|P_3^-|\ge4-f_5^-=1\). Its grade-three pivot is nonpure:
at the first nonzero clock mark of the reflected seed,
the actual second primitive condition gives the
diagonal as half the nonzero clock, the cubic
discrepancy is nonzero there, and the commutator cannot
kill that leading cubic entry. The pure grade-three
space is just that cubic line.

The forward fifth pivot \(l\) must precede \(s\), by
the disjoint support tests (a forward column starting
after the reflected column ends cannot pair). Since
\(\{l,s\}=\{i,j\}\), it follows that \(s=j\).
The reverse singleton fills \(L^{\mathsf T}E_5^-=F_7^-\),
so the true right pivot \(j\) is visible at forward
grade six and meets the reverse grade-three pivot
at proper \(j\). The low reflected clock \(1-c_j\ne0\)
makes the top-mark test a contradiction.

Thus in the eleven-dead case at least six diagonals vanish.
This does not exclude six or more, or all width-twenty tableaux.

## 9. Exact six zeros force a late unit clock

Keep only the real ordinary
DIRK14 width-twenty eleven-dead survivor with three dead numerical
labels, nonzero pools of the live seventh line, and nine distinct
live clocks. Use §§3–7 for the count, terminal inventory, two retaps and non-Lobatto conclusion. Let \(i<j\) be the two proper
live zero-diagonal receivers (the first two distinct nonzero
labels outside the dead hull).

The following restrictions are new:
1. \(j\) is always an actual anchored forward grade-five
   commutator-kernel pivot, represented by a degree-five clock-polynomial column.
2. No anchored forward grade-four kernel pivot can be at or
   after \(j\).
3. If exactly six primitive diagonals vanish, the four
   interior zero-diagonal rows must have order \(k<i<j<r\)
   with \(k\) an earlier forward grade-three pivot and
   \(r\) a **dead unit-clock stage** that is the sole reverse
   fifth pivot, also the reverse grade-three pivot.
   Both \(k\) and \(r\) are real physical rows. This leaves the late-unit placement to be treated in §10.

### 1. The one sixth direction first exposed inside the dead gap

Work in the normalized variable \(x=c/c_i\) and primitive
\(N=A/c_i\), so \(x_i=1,\ x_j=t\), with distinct nonzero
\(t,1\). Let \(\Lambda\) denote the three scaled dead labels.
The normalized clock \(1\) is the clock of \(i\), not the
original unit. Use
\[
 H(x)=\prod_{\lambda\in\Lambda}(x-\lambda),\quad Q=xH,\quad
 R=(x-1)Q,\quad Jp(y)=\int_0^y p,\quad
 \Delta(p)=Np(x)-(Jp)(x).
\]
Let \(Z\) be the full dead-axis space and \(U\subset F_6^+\)
its rank-four invariant core containing \(F_5^+\).
The live seventh image generates a line \(w\), and its
reads at both receivers are nonzero. All forward pures
through grade six vanish on the live set.
For a numerical label \(\lambda\), let \(P_\lambda\)
denote its **full** spectral projection. Let
\(\kappa_{i\lambda},\kappa_{j\lambda}\) be the native pools
of the two normalized rows over that clock and put
\(W=w_j/w_i\).

The prior retap proof gives the following paid inputs:
* \(JR(1)=JR(t)=0\). At every dead label
  \(JR(\lambda)\ne0\): a zero there would be double, as
  \(R(\lambda)=0\), giving a seventh root with the double
  roots 0 and 1 and the root \(t\) of this nonzero degree-six
  primitive. Also \(JQ(\lambda)\ne0\) by the real
  \(H_1,H_2\) determinant.
* At least two dead labels have
  \(\kappa_{j\lambda}\ne W\kappa_{i\lambda}\), and along
  each of those labels there is a strictly intervening row
  with \(N_{\ell i}\ne0\), by the actual two-hop formula.
* The input \(R(x)\) vanishes on every physical row
  strictly before \(j\); \(Q(x)\) vanishes before \(i\)
  and is zero on the prefix before \(j\) except at row
  \(i\). Row \(i\) is the only physical occurrence of
  its label because it is outside the dead labels and
  all live labels are distinct.

The restricted \(U\) is injective **before row \(i\)**.
In fact \(\Delta(Q)\in F_5^+\subset U\), and the first
row pool proof shows all three labels occur before \(i\).
Since \(Q(x)\) vanishes on that prefix, the three
\(P_\lambda\Delta(Q)\in U\) give the three independent
clock indicators there, with nonzero coefficients
\(-JQ(\lambda)\). The forward cubic \(d\in U\) gives a
fourth independent direction: it is supported on one
label \(\lambda_0\), with \(d_2\ne0\) before \(i\), and is
not constant on the earlier occurrences of that label.
If constant there, \( (N d)_i\) would be that same
nonzero \(d_2\) times the nonzero isolated raw pool
\(\kappa_{i\lambda_0}\). The pool is nonzero by testing
the degree-five \(x\prod_{\mu\ne\lambda_0}(x-\mu)^2\)
at the zero-diagonal row \(i\). But \(Nd\in F_4^+\)
has zero live read. This proves the injectivity.

The new sixth direction is given by
\[
 v_*=\Delta(R)-
       \sum_{\lambda\in\Lambda}
          \frac{JR(\lambda)}{JQ(\lambda)}
                     P_\lambda\Delta(Q).
\]
Indeed \(\Delta(R)\in F_6^+\) and is **not** in \(U\).
Otherwise each \(N P_\lambda \Delta(R)\) would be a
seventh pure. Since \(\Delta(R)=-JR(x)\) before
\(j\) and the block excludes both witnesses, their
two live reads would give
\(JR(\lambda)(\kappa_{j\lambda}-W\kappa_{i\lambda})=0\)
at every dead label, contradiction. Thus
\(F_6^+=U+\mathbb R v_*\). The vector \(v_*\) vanishes
before \(i\); at an intermediate stage \(\ell\) on a
dead label \(\lambda\) its true read is
\[
             (v_*)_\ell=-
              Q(1)\frac{JR(\lambda)}{JQ(\lambda)}N_{\ell i}.
\]
This follows by taking \(\Delta(R)=-JR(\lambda)\)
there and using the only earlier possible nonzero
\(Q\)-input at \(i\). Thus \(v_*\) has nonzero
intermediate reads on at least two different numerical
labels. In particular the restrictions of \(v_*,Xv_*\)
to that gap are independent, where \(X=\operatorname{diag}(x)\).

Both \(v_*,Xv_*\) and \(U\) lie in \(F_7^+\cap Z\).
They are independent: restriction before \(i\) first kills
the \(U\) part, and restriction to the gap then kills
the two remaining coefficients. The audited mask formula
\(\dim(F_7^+\cap Z)=11-5=6\) therefore gives
\[
             F_7^+\cap Z=U\oplus\operatorname{span}(v_*,Xv_*).
\]
The restriction of this six-dimensional space to the prefix
**strictly before \(j\)** is injective by the same
independent reads.

Now view \(R(x)\) as an actual numerical scalar column.
Its onset is exactly row \(j\), because \(R(t)\ne0\).
The clock–primitive commutator \({\cal L}=XN-NX-N^2\)
takes it into \(F_7^+\) (input degree five). Its read
at live row \(i\) is zero by its causal support, so its
whole live image is zero because \(w_i\ne0\). Thus
\({\cal L}R(x)\in F_7^+\cap Z\); it vanishes before \(j\)
and the injectivity just proved forces it identically zero.
This proves the grade-five pivot \(j\). The normalized
commutator has the same kernel as the physical one, since
their ratio is the nonzero scalar \(c_i^{-2}\).

### 2. No forward grade-four pivot at or after the second receiver

Suppose \(u=G(x)+f\in E_4^+\) is anchored and supported at
or after \(j\), where \(\deg G\le4,\ G(0)=0,\ f\in F_4^+\).
If \(G=0\), then \(f\in U\) vanishes before \(i\), hence
\(u=0\). Otherwise \(G(1)=0\) because \(u_i=0\) and \(f\)
is dead. On the whole prefix before \(j\), \(f=-G(x)\).
Spectral projection \(P_\lambda f\in U\) followed by \(N\)
gives a seventh pure and comparison at the two live
receivers forces
\[
                  G(\lambda)
                     (\kappa_{j\lambda}-W\kappa_{i\lambda})=0 .
\]
Here the \(j\) diagonal is zero and its own clock is not a
dead label. There are two mismatches, hence \(G\) has the
four distinct roots \(0,1,\lambda,\mu\) and is a nonzero
multiple of \(x(x-1)(x-\lambda)(x-\mu)\).

Both \(Nu\) and \(NXu\) have zero reads at \(i,j\) by the
support of \(u\) and the zero diagonal at \(j\).
The contribution of \(f\) or \(Xf\) to those reads is zero
since \(Nf\in F_5^+\), \(NXf\in F_6^+\). The scalar
primitive defects of \(G,xG\) are also in \(F_6^+\).
Therefore \(JG,J(xG)\) each vanish at \(1,t\).
The two moment equations at 1 force the normalized monic
quadratic \((x-\lambda)(x-\mu)=x^2-x+1/5\) by the positive
\(x(1-x)\) Gram on linears. The primitives, after omitting
the nonzero scale of \(G\), are
\[
       \frac{x^2(x-1)^2(2x-1)}{10},\qquad
       \frac{x^3(x-1)^2(5x-2)}{30}.
\]
They have no common root other than \(0,1\), contradiction.
This rules out any nonzero anchored \(E_4^+\) column
supported at or after \(j\), not just a kernel column.

### 3. Exact six: position and clock of the last extra zero

Work now in the original clock values and write \(P_d^\pm\)
for the actual anchored right and left pivot sets, using
DIRK-EVEN-TIGHT-BORDERS.md. The proved earlier-pivot
condition gives at least one forward \(P_3^+\) member
strictly before \(i\), and all such members are there.
All **interior** clocks are nonzero: the dead labels
omit zero, and the nine distinct live clocks give no
extra live origin. Thus at any interior site the top
shift separates the low **forward** exponents for
\((3,5),(3,7),(4,5)\), since those low-side degrees
are at most their budgets \(5,3,4\). No reflected
nonzero-clock assumption is needed for these tests.
The proper \(j\) match \((5,5)\) is forbidden by the
published proper contact theorem. Disjointness of the
supports of a nonpure grade-three column and an opposite
grade-five column uses the published disjoint/localized
five-input tests. This makes every reverse \(P_5^-\)
member strictly later than **each** forward \(P_3^+\)
member. The forward low model is nonpure as its known
cubic does not lie in the commutator kernel.

The reverse \(P_5^-\) is nonempty. It cannot be a
singleton strictly before \(j\). Indeed a singleton
forces \(f_5^-=3\), then a reverse anchored grade-three
pivot at exactly that site by \(|P_3^-|\ge4-f_5^-\).
It is nonpure: the reflected cubic's first nonzero
seed-clock read has nonzero diagonal from the exact
first two primitives, so the commutator does not
annihilate that cubic. This reverse grade-three column
would be disjoint from the nonpure forward scalar
quintic beginning at \(j\), forbidden by the disjoint test.

Suppose exactly six diagonals vanish, so there are four
interior zero slots. If the fourth slot besides \(i,j\)
and an earlier forward low pivot is before \(j\), then
\(j\) is the latest interior zero slot. It is omitted
from \(P_5^-\) by the proper (5,5) test. Consequently
\(P_5^-\) has at least two sites among the three earlier
slots, and they must follow every forward grade-three
pivot. Thus \(P_3^+\) is the singleton earliest slot \(k\),
and the reverse fifth set is the other two earlier slots.

But \(P_4^+\) cannot be the singleton \(\{k\}\).
Otherwise \(E_4^+\) has dimension seven, with
unanchored kernel dimension two; its image is all of
\(F_6^+\) (dimension five). The true earliest left
pivot \(k\) is then visible in \(E_7^-=(F_6^+)^\perp\)
and matches the forward grade-three pivot at \(k\).
This is the forbidden forward-low \((3,7)\) contact,
even if \(c_k=1\). The earliest left pivot follows from
the strictly lower Schur complement on the ordered zero
slots: after eliminating the nonzero diagonals, any
back-substituted left entry reads only later zero
slots, so the earliest zero slot itself is a true left
last pivot. This is the same genuine-pivot calculation
in §8 and holds for four slots as well.
Therefore \(P_4^+\) has another member before \(j\),
which must meet one of the two reverse fifth pivots,
contradicting the forward-low \((4,5)\) test.

It follows the fourth zero is **strictly after \(j\)**.
Thus there is now exactly one interior zero slot \(k\)
before \(i\), and the ordered four are \(k<i<j<r\).
The same grade-three/grade-seven argument rules out a
singleton \(P_4^+\), and Section 2 puts all its pivots
before \(j\); therefore \(P_4^+=\{k,i\}\). Reverse
\(P_5^-\) excludes \(k\) by (3,5), excludes \(i\) by
(4,5), and excludes \(j\) by proper (5,5). It is
therefore the singleton \(\{r\}\), also the reverse
grade-three set. Its fifth commutator image is all
of \(F_7^-\) (dimension \(9-2=7\) after anchor).
The true latest right pivot \(r\) is then visible at
forward grade six by the swapped seam, subtracting
the remote terminal axis if needed. If \(r\) were
proper, the reverse-low (3,6) top-shift test with
\(1-c_r\ne0\) would exclude this match. It cannot be
at clock zero, as all interior clocks are nonzero.
Thus \(c_r=1\), and it is dead because the only
live unit stage is the literal terminal.

This last step leaves an actual endpoint contact in
the reflected low clock zero, so the proper and
unit-safe forward-low tests used earlier do not
close this final placement.

## 10. The remaining exact-six unit endpoint is impossible

Suppose exactly six primitive diagonals vanish. The placement
proof leaves interior zero slots \(k<i<j<r\). Rows \(i,j\)
are the two proper live outside receivers at physical clocks
\(a,b\) respectively; the late row \(r\) is dead at physical
clock 1. The reverse anchored grade-three pivot is \(r\),
and the true right pivot \(r\) is visible in forward grade six.
Use actual supported columns with those pivots, not arbitrary
profiles with matching scalar models. Their one-site product
is nonzero, both scalar models are anchored at their own
literal origins, and their unmarked scalar pairing is paid.
In particular both models are nonzero.

### 1. What the asymmetric low unit contact pays

Use the **reflected** variable \(y=1-x\), in which the
grade-three model \(H_-(y)=\sum_{h\in I}q_hy^h\) is low,
\(I\subset\{1,2,3\}\), and pivot clock is zero. The high
forward model is \(G(x)\), degree at most six and \(G(0)=0\).
Define
\[
                         m_v=\int_0^1 y^vG(1-y)\,dy.
\]
The advance budget is \(13-3-6=4\). For every
\(1\le n\le4,\ 0\le d\le n\) the fixed-shift read is zero:
\[
           \sum_{h\in I}
                  \frac{q_h m_{h+n}}{(h+1)\cdots(h+d)}=0 .
\]
For \(d=0\) this is the \(n\)-th clock advance, zero at the
**reflected** clock 0. For \(d\ge1\) a primitive in the
word kills the supported corner since the shared diagonal
is zero. In particular no nonzero-coordinate argument is
being used on the reflected low side. For
\(n\ge\max(1,|I|-1)\), the first \(|I|\) such reads separate
all the occupied exponent variables by the same cleared
Cauchy matrix as the fixed-shift bank.

If \(I=\{1,2,3\}\), shifts 2–4 kill \(m_3,\ldots,m_7\),
and the shift-one clock read then also kills \(m_2\).
If \(I=\{1,3\}\), shifts 1–4 directly kill \(m_2,\ldots,m_7\).
Writing \(G(x)=xK(x)\), \(\deg K\le5\), these six
consecutive moments would give a positive weighted Gram
contradiction for \(K\): in reflected variable they test
\(K(1-y)\) against \(\mathcal P_5\) with
\(y^2(1-y)\,dy\). Thus those support patterns are impossible.

The remaining patterns are a monomial at \(s=1,2,3\), or an
adjacent pair starting at \(s=1,2\). Shifts 1–4 kill at
least \(m_{s+1},\ldots,m_{s+4}\). Equivalently \(K(x)\) is
orthogonal to \(\mathcal P_3\) for
\(x(1-x)^{s+1}\,dx\). Hence it lies in the two-dimensional
span of Jacobi degrees four and five for this weight.
Use the polynomials normalized at zero by
\[
 J_{s,n}(x)=
  \sum_{h=0}^n(-1)^h\binom nh\frac{(n+s+3)_h}{(2)_h}\,x^h
       \qquad(n=4,5);
\]
their relevant exact beta moments are verified in the
replay. Positive Gram gives the two-dimensional span
assertion also if \(K\) drops a degree. This treatment
includes all three possible starts \(s=1,2,3\).

Both actual rows \(i,j\) precede the high forward pivot
\(r\). At them the high column has zero read, and its
zero-model grade-six defect has zero read because both
rows are live. Thus \(G(a)=G(b)=0\), and \(K(a)=K(b)=0\)
since \(a,b\ne0\). A nonzero combination of the two
Jacobi polynomials can have these zeros only if
\[
         J_{s,4}(a)J_{s,5}(b)-J_{s,4}(b)J_{s,5}(a)=0.    \tag{1}
\]

### 2. The two actual receiver equations with a dead unit

Put \(\xi=1/a,\ t=b/a\), so \(t\ne0,1\), \(\xi\ne0\).
Normalize the two receiver moments by \(a\) as in
§7. To avoid confusing the
low contact model with the dead hull, call the latter
\(H_D=H_1+\rho H_2\), where
\[
 H_1=x^3-12x^2/7+6x/7-4/35,\qquad
 H_2=x^2-6x/5+3/10 .
\]
Write
\[
 \begin{split}
 D_t&=(5t-2)(7t-6),\\
 P(t)&=100t^4-460t^3+819t^2-672t+210,\\
 D(x)&=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1.
 \end{split}
\]
The native first two row ratios have already given
\[
        \rho=-\frac{2D_t}{21(4t-3)},\qquad
        W:=w_j/w_i=-t^4P(t)/D_t .
\]
These equations were earned at actual proper live receiver
rows, without ordering the real clocks. The guards
\(4t-3\ne0,D_t\ne0\) follow from the paid row integrals
in that note; \(t=0,1\) is excluded by first distinct
nonzero witnesses.

The dead clock of \(r\) is literally 1 in the original
tableau, hence \(\xi\) is a root of \(H_D\). Clearing the
displayed denominator gives \(U(\xi,t)=0\), where
\[
 U(\xi,t)=3(4t-3)(35\xi^3-60\xi^2+30\xi-4)
                   -D_t(10\xi^2-12\xi+3).
\]
The tight terminal model is \(\Phi(x)=56b_{20}xD(x)\).
Its axis discrepancy \(e_{20}-\Phi(c)\) is a seventh
pure. Its terminal read is \(1-56b_{20}\ne0\) in the
non-Lobatto branch, so its actual live image spans \(w\).
Both proper live receivers are nonterminal and
\(w_i,w_j\ne0\), hence
\[
                     W=\Phi(b)/\Phi(a)=tD(b)/D(a),
                     \qquad D(a)D(b)\ne0 .
\]
No Lobatto-node or distinct-position permutation assumption
is used here. Put
\[
       F(\xi,z)=\xi^6 D(z/\xi),\qquad
       V(\xi,t)=D_t F(\xi,t)+t^3P(t)F(\xi,1).
\]
The terminal relation gives \(V(\xi,t)=0\).

Finally take the polynomial \(M_s(\xi,t)\) obtained from
(1) by writing \(a=1/\xi,b=t/\xi\) and multiplying by
\(\xi^9\). Clear the rational constant denominators of
the two Jacobi polynomials individually if desired.
This leaves the same zero condition, so \(M_s=0\) for
one of \(s=1,2,3\). Because the terms of degree nine
in \(\xi\) cancel, \(M_s\) has \(\xi\)-degree at most
eight and \(t\)-degree at most five.

### 3. Exact arithmetic obstruction and specialization

The attached pure-Python replay uses padded Sylvester
determinants at enough integer samples to interpolate
each exact resultant, with one extra sample verification.
It uses fraction-free Bareiss integer determinants and
rational finite-difference interpolation; there is no
floating-point or third-party polynomial library dependency.
The degrees are bounded through interpolation by
\(6\cdot2+3\cdot8=36\) for \(\operatorname{Res}_\xi(U,V)\)
and \(8\cdot2+3\cdot5=31\) for
\(\operatorname{Res}_\xi(U,M_s)\).
The padded sizes are fixed, including specializations
where one coefficient vanishes.

The computed first primitive resultant has degree 35
and has **exact integral divisions** by \(t^3\) and
\((t-1)^3\); quotient \(B(t)\) has degree 29, with
\(B(0),B(1)\ne0\). An actual receiver ratio cannot be
one of the removed roots 0 or 1, so it would satisfy
\(B(t)=0\). The three primitive auxiliary resultants
\(A_s(t)=\operatorname{Res}_\xi(U,M_s)\) have degree 27.
Both degree 29 and degree 27 are preserved modulo 101,
and the replay gives
\[
            \gcd(\overline B,\overline A_s)=1
                      \quad(s=1,2,3)
                 \qquad\text{over }\mathbb F_{101}[t].
\]
The preservation of the leading coefficients of the
**primitive integral** polynomials makes this a
characteristic-zero coprimality certificate: a common
nonconstant primitive factor over the rationals would
have leading coefficient a unit modulo 101 (it divides
the preserved leading coefficients up to sign), and
would remain a nonconstant common factor after
reduction. None of these checks depends on discarding a
factor merely because it appeared in a modular sample.
If a real \((\xi,t)\) satisfied the three polynomial
equations, the common \(\xi\)-root would give both
resultants zero at \(t\), irrespective of any
specialized drop in degrees. This contradicts the
certificate for its branch \(s\).

Thus the dead-unit contact at \(r\) is impossible. Combined with §9, this proves that any tableau in the eleven-dead, at-most-three-label case has at least seven zero diagonals. It excludes neither seven or more zero diagonals nor the unrestricted width-twenty case.

## 11. Ten dead weights at no more than two nonzero clocks

Real ordinary DIRK14,
width twenty. Assume exactly ten zero weights, at at most two
nonzero numerical clock labels with clock zero also allowed.
Then the literal origin is dead. The nonzero dead clocks are
exactly two, and the grade-seven dead-supported space contains
a nonpure Legendre direction. The following classifies the
resulting live-clock budget; it is not an exclusion of the
dead-origin case.

The audited inputs are
§§1–3, and the
terminal axis model in DIRK-EVEN-TIGHT-BORDERS.md. Write \(Z\)
for the full dead-axis space, \(B=\operatorname{diag}(b)\),
\(h=\dim(F_6^+\cap Z)\), \(q=\operatorname{rank}(F_6^-|_Z)\).
For the given mask \(h\le4\) and \(z\le h+q+2\), \(q\le h\).
With \(z=10\) equality gives \(h=q=4\) and the image \(BF_6^+\)
equals the full restriction kernel of \(F_7^-\) on \(Z\),
of dimension one. Indeed the latter dimension is
\(7-(z-h)=1\). The advance of \(BF_6^+\) by \(C\) lies in
that same kernel, since \(BF_6^+\subset F_6^-\) and the
dead-mask entries stay zero. Thus \(BF_6^+\) is a genuine
clock-eigenline, not merely a rank-one trace; its sole clock
\(\nu\) is also the actual live support clock of \(F_6^+\)
because multiplication by the nonzero individual weights
is invertible on the live coordinates. The sixth support
test forces the two dead nonzero labels to occur and
\(\nu\) to be a third nonzero label disjoint from them.
Use \(v_\nu\) for a nonzero forward live sixth profile
spanning that line on live sites. Its read at row twenty
vanishes by the literal terminal and the order-six stage
property.

### Origin test and the exact Legendre escape

The seam \(E_7^+=(F_6^-)^\perp\) gives
\(\dim(E_7^+\cap Z)=z-q=6\).
The scalar model of any \(u\) in this intersection is
orthogonal to \(\mathcal P_6\) by the paid pairs with
weighted scalar powers. Thus its model is a multiple of
the shifted Legendre polynomial \(L_7\), normalized by
\(L_7(1)=1\) and \(L_7(0)=-1\).
If the origin is live, every such vector has zero read
there, forcing its model zero. Then
\(\dim(F_7^+\cap Z)=6\), and the live image of \(F_7^+\),
of dimension one, must **equal** the live sixth image
\(\mathbb R v_\nu\) because \(F_6^+\subset F_7^+\).
In particular it has exactly the same single live support
clock \(\nu\), not an arbitrary one-dimensional image.
The entire \(F_7^+\) would then be supported on zero and
the three nonzero labels (the two dead nonzero labels and
\(\nu\)); the audited seventh support test excludes this.
Hence the literal origin is dead. If the model line in
\(E_7^+\cap Z\) vanished there as well, the same argument
would apply. In the remaining case the image of the
model map is exactly \(\mathbb R L_7\),
\(\dim(F_7^+\cap Z)=5\), and the seventh live image has
dimension two.

In particular there is a genuine \(\zeta\in E_7^+\cap Z\)
with model \(L_7\), nonzero literal origin read, unique
modulo that rank-five pure supported space. The live
restriction of \(\zeta-L_7(c)\in F_7^+\) is \(-L_7(c)\).
These two directions are independent by the literal
terminal read: \(L_7(c_{20})=1\) whereas \(v_{\nu,20}=0\).
Thus
\[
               F_7^+|_{\rm live}
                   =\operatorname{span}(v_\nu,L_7(c)|_{\rm live}).
\]
As an optional exact restriction on the reflected side,
remove literal row 1 from \(Z\), calling the resulting
coordinate set \(Z'\). Since forward pures vanish at the
literal origin, \(F_7^+\cap Z'=F_7^+\cap Z\).
Every vector in \(E_7^+\cap Z'\) is pure by the same
Legendre-origin argument, hence the reflected sixth
restriction still has rank \(9-5=4\). In contrast the
reflected seventh restriction rank is \(9-4=5\) on \(Z'\)
and \(10-4=6\) on \(Z\). Thus an additional reflected
seventh kernel direction becomes visible at literal
row 1, not at any other dead row.

### Terminal inventory and signed slack

Write \(\Phi(x)=56b_{20}xD(x)\) for the forward terminal
model, \(D(1)=1\) the normalized Jacobi sextic of the
tight borders. Put
\[
                  P(x)=\Phi(x)+(1-56b_{20})L_7(x).
\]
The pure \(e_{20}-\Phi(c)\) has live image in the displayed
two-dimensional space. Its terminal read is
\(1-56b_{20}\), while \(v_{\nu,20}=0\).
Consequently
\[
                  (e_{20}-P(c))|_{\rm live}\in\mathbb R v_\nu,
                  \qquad P(1)=1.
\]
All live **nonterminal** clocks outside \(\nu\) are roots
of \(P\). There are at least seven nonunit aggregate
quadrature labels with nonzero pooled weight: the square
of the hull of at most six, times \(1-x\), would be
degree at most thirteen and would contradict positive
exact scalar integration. This uses only nonzero pools,
not their signs. Ten live sites then allow precisely the
following clock multiplicities:

* If \(\nu\ne1\) and \(e_{20}-P(c)\) has nonzero live
  restriction, its reads there are a nonzero constant
  on all live occurrences of \(\nu\), and zero
  elsewhere. The pure line's zeroth moment cancels
  the total pool at \(\nu\). There must be at least
  two live occurrences there, and seven nonunit nonzero
  pools elsewhere plus the terminal already consume
  eight sites. Thus \(\nu\) is a canceled live double
  with \(P(\nu)\ne0\); the other eight live clocks are
  distinct and only the terminal is at unit.
* If \(\nu\ne1\) and \(e_{20}-P(c)\) has zero live
  restriction, every nonterminal live label is among
  the at most seven roots of \(P\). Hence all seven
  are distinct nonunit pooled labels with nonzero
  weights, and there is just one live unit stage.
  The line at \(\nu\) now needs at least three live
  sites: with two, its paid weighted mean and square
  would force equal nonzero reads and cancel the
  aggregate \(\nu\) weight. (The square has grade
  twelve.) The budget leaves exactly a triple at
  \(\nu\) and all other live labels single.
* If \(\nu=1\), its terminal read is zero and its
  mean needs at least two nonterminal live sites at
  one. The same seven-nonunit-label budget leaves
  exactly that unit triple and all other live
  labels single. In this case \(e_{20}-P(c)\) reads
  \(-1\) at both extra unit stages, so it is nonzero
  on the live set and their two output weights
  cancel. The pooled unit weight is the literal
  terminal weight.

In each case the seven distinct nonunit labels with
nonzero pools are precisely the seven roots of \(P\).
(Additional \(\nu\) in the first case is not a root and
has zero pool.) This is the exact signed budget; it
does not by itself contradict scalar quadrature. For
example multiplying \(P\) by \((1-x)\) and any degree
at most five polynomial gives a zero numerical and
exact integral. Thus \(P\) is a monic up to scale
two-band polynomial for the positive weight \(1-x\),
orthogonal through degree five; no fixed seven-root
inventory or individual sign assumption follows.


### Earliest actual reads and the nonliteral dead origin

Let \(r\) be the first physical stage whose clock is nonzero
and outside the two nonzero dead labels \(\lambda,\mu\).
Its clock must be \(\nu\), and a true sixth pure has a
nonzero read there. Indeed, if all sixth pures vanished
at \(r\), put \(Q=x(x-\lambda)(x-\mu)\) in the original
clock variable. Every earlier stage is at one of
\(0,\lambda,\mu\), since \(r\) is the first *actual*
outside occurrence. This includes any earlier live or
dead repeat of zero: \(Q\) has its literal factor \(x\).
The grade-five commutator on \(Q(c)\) would kill the
diagonal at \(r\). Apply the paid degree-five
\(x(x-\lambda)^2(x-\mu)^2\) primitive at that row. Its
numerical value would be zero, but its integral to the
nonzero clock at \(r\) is nonzero: rescaling gives the
sixth power of that clock times a positive integral of
\(x\) times a square. Thus the sixth read is nonzero,
and its unique possible live clock is \(\nu\). The row
itself is live because its clock is outside the dead
set. This is a statement about first physical occurrence,
not a numerical ordering of \(\lambda,\mu,\nu\).

Let \(s>r\) be the first physical row with a nonzero
clock outside \(0,\lambda,\mu,\nu\). It exists because at
least eight distinct live labels are needed by the
nonunit quadrature count, and its row is itself live
by the mask. At every earlier physical row the clock
belongs to those four labels; all repeats of zero,
whether at a live or dead site, are included. Every
sixth pure vanishes at row \(s\), because its sole
live support is \(\nu\).

**The fifth pure space already has nonzero live image.**
Otherwise at the first \(\nu\) row all fifth pures vanish.
Scale clocks and primitive by \(\nu\ne0\); write \(x\)
for the normalized clock and \(N=A/\nu\). The marks
scale homogeneously, so all genuine grade inclusions
are unchanged (this is not a claim of whole-tableau
order at a new endpoint). Put
\(Q=x(x-\lambda/\nu)(x-\mu/\nu)\). The grade-five
commutator on \(Q\) forces the \(r\)-diagonal zero,
and the genuine primitives of \(Q,xQ\) (grades four
and five) have zero defect at \(r\). Therefore the
normalized monic quadratic in \(Q\) is
\(H_2=x^2-6x/5+3/10\): it is orthogonal to \(1,x\) for
\(x\,dx\) on \([0,1]\), a positive Gram condition.
Let \(R=(x-1)Q\). Before the row \(s\), \(R(x)\) is zero
at **all** stages, because it vanishes at
\(0,\lambda/\nu,\mu/\nu,1\); in particular any hidden
repeat at zero or \(\nu\) makes no input. The commutator
on \(R\) is paid at grade six and forces the \(s\)-diagonal
zero. The paid primitive defects of \(R,xR\) also vanish
there, so at \(t=c_s/\nu\ne0,1\) both exact integrals
must vanish:
\[
 JR(t)=\frac{t^2(t-1)^2(4t-3)}{20},\qquad
 J(xR)(t)=\frac{t^3(100t^3-264t^2+225t-60)}{600}.
\]
The first allows only \(3/4\), where the last cubic has
value \(39/16\ne0\). Contradiction. This normalization
and root argument permit negative real ratios as well.

Let \(H=F_6^+\cap Z\), dim four, and choose \(v\in F_5^+\)
with nonzero live image. Then \(F_6^+=H+\mathbb R v\).
Also \(Cv-\nu v\in H\) because \(Cv\) is sixth pure and
its live image is the \(\nu\)-eigenline. If \(H\) were
clock invariant then \(F_6^+\) would be invariant,
forbidden by the published invariant-enlargement guard
replayed in the audited two/three-clock note. Hence
\[
                       H+CH=F_7^+\cap Z,\quad\dim=5.
\]
This space is not invariant either: otherwise adjoining
\(v\) would give an invariant enlargement of \(F_6^+\)
inside \(F_7^+\), using \(Cv-\nu v\in H\) again. Thus the
spectral hull \(H_2=H+CH+C^2H\) has dimension six
(the second increase is at most the first, one), and is
invariant since \(C\) has only three numerical values on
the full dead set. It must use all three of those labels:
on two labels the hull would already close after one
clock advance. In particular a dead clock-zero direction
in \(H_2\) is nonzero. It cannot use literal row 1, on
which all true forward pures vanish and all clock
advances of them still vanish. This proves there is a
**nonliteral dead clock-zero stage**. Its primitive
diagonal is not asserted to be zero.

The resulting global clock hull \(H_2+\mathbb R v\) has
rank seven and sits in the actual forward eighth pure
space. As one more rank consequence, the reflected
fifth dead restriction has rank at most three. Indeed
\(F_5^-\) kills the pure grade-eight space \(H_2\) by
the paid \(8+5\) pairing and also kills the dead
Legendre vector \(\zeta\) by the middle seam.
The latter has a nonzero literal first read and \(H_2\)
has zero there, so they give seven independent
dead-supported columns, against the ten dead indices.
If \(f_5^-=4\), the resulting reflected live-supported
fifth direction is exactly the line \(B F_6^+\),
by the rank-four sixth restriction and its
one-dimensional kernel. None of these extensions
requires a global diagonal count or an additional
moment at order fifteen.

## 12. The ten-dead case is not terminal-pinned Lobatto

Keep exactly ten dead
weights with at most two nonzero dead labels (zero allowed),
in real ordinary order-fourteen DIRK at width twenty. The
ten-dead Legendre and receiver note supplies the specific
remaining mask: the literal origin is dead, the three dead
labels are \(0,\lambda,\mu\) (nonzero \(\lambda,\mu\)), and
\(F_6^+\) is live on a single line at one new nonzero
clock \(\nu\), disjoint from those labels. The live seventh
space is
\(\operatorname{span}(v_\nu,L_7(c)|_{\rm live})\), where
\(v_\nu\) is supported just at \(\nu\) and vanishes at
the literal terminal. Its terminal profile gives
\[
 P(x)=56b_{20}xD(x)+(1-56b_{20})L_7(x),\quad
 D=L_7'/56,\quad L_7(1)=1.
\]
All nonterminal live clocks outside \(\nu\) are roots of
\(P\); all live clocks outside \(\nu\) occur only once.
These are the prior exact signed-budget conclusions.

**Result.** The ten-dead mask above requires
\(b_{20}\ne1/56\). In particular every clock-zero
stage is dead, the first physical \(\nu\) stage is the
first live stage, and the first two distinct nonzero clocks
outside \(\{0,\lambda,\mu,\nu\}\) occur at proper live
zero-diagonal receivers. This does not exclude the general
non-Lobatto ten-dead case.

### Actual rows outside the enlarged hull

Let \(a,b\) be the first two distinct nonzero clocks outside
\(\{0,\lambda,\mu,\nu\}\) in forward chronology, with physical
rows \(i<j\). At least eight distinct live clocks exist by
the quadrature pool count, so at least four remain outside
that four-label set. Rows \(i,j\) are live, and their clocks
are proper. Indeed any live repeat of the unit in the
ten-dead inventory is at \(\nu=1\) (then inside the
excluded set), while otherwise the sole live unit clock is
literal row 20, which cannot be either of the first two
outside labels. Both marks are nonzero by their choice.

At these receivers \(L_7(a),L_7(b)\ne0\): the clock is
nonzero and \(P\) vanishes there, so a zero of \(L_7\)
would also give a zero of \(D\), its normalized derivative.
This is impossible because the shifted Legendre
polynomial has simple roots. Thus a seventh pure with zero
read at \(i\) has zero reads at **all** live sites outside
\(\nu\); it need not be zero at live \(\nu\).

Normalize \(x=c/a,N=A/a\), so \(x_i=1,\ x_j=t=b/a\ne0,1\),
and let \(H\) be the monic cubic hull of the three scaled
nonzero labels \(\lambda/a,\mu/a,\nu/a\). Put
\(Q=xH,\ R=(x-1)Q,\ Jp(z)=\int_0^z p\).
Both primitives and defects scale in the genuine word
spaces; no claim of whole-tableau order at a new endpoint
is involved. The input \(Q\) vanishes on the strict prefix
before \(i\), and before \(j\) its only nonzero input
can be at row \(i\): zero and all repeats of the three
old labels are roots, the chronological first distinct
label \(1\) has only the one physical row (no dead
label there and live clocks outside \(\nu\) are single),
and the next distinct nonzero outside label has not
yet occurred. The input \(R\) vanishes strictly before
\(j\), including row \(i\).

The commutator on \(Q\) has grade six and zero read at
\(i\), which forces \(N_{ii}=0\). The commutator on \(R\)
has grade seven and zero read at \(i\) by causality.
Thus it has zero read at \(j\) by the live image above,
forcing \(N_{jj}=0\). This uses neither sign nor
numerical order of \(a,b\).

### Receiver ratio and the finite terminal exclusion

Write \(t=b/a\). The two actual scalar primitive conditions
on \(Q,xQ\) at \(i\) give \(JQ(1)=J(xQ)(1)=0\).
Write \(H=H_1+\rho H_2\) for the exact same affine
cubic family as in §7,
where \(H_1=x^3-12x^2/7+6x/7-4/35\),
\(H_2=x^2-6x/5+3/10\).
At \(j\) the grade-six primitive of \(R\) gives \(JR(t)=0\).
The seventh pure \(\Delta(xR)=N(xR)(x)-(J(xR))(x)\)
has reads \(-J(xR)(1),-J(xR)(t)\) (both actual input
prefixes and the row diagonals were just checked).
Its first read is nonzero: otherwise \(J(xR)(1)=\rho/600\)
forces \(\rho=0\), and its \(j\)-read also vanishes by
the live comparison. The explicit \(H_1\) factors
\[
 JR_1(t)=t^2(t-1)^2(5t-2)(7t-6)/210,\qquad
 J(xR_1)(t)=t^3(t-1)^2(30t^2-35t+8)/210
\]
do not have a common root outside 0 and 1. Thus \(\rho\ne0\).
Exactly the paid primitive ratio and calculation in that
eleven-dead note now give
\[
 \frac{L_7(b)}{L_7(a)}
 =\frac{J(xR)(t)}{J(xR)(1)}
 =-\frac{t^4P_4(t)}{(5t-2)(7t-6)},\qquad
 P_4(t)=100t^4-460t^3+819t^2-672t+210.
\]
For clarity, \(JR(t)=0\) gives
\(\rho=-(2/21)(5t-2)(7t-6)/(4t-3)\); at \(t=3/4\),
\(JR_2=0\) and \(JR_1\ne0\), so this division is paid.
The other two denominator factors are then nonzero since
\(\rho\ne0\). The numerator identity is in the checked
eleven-dead no-Lobatto replay.

If \(b_{20}=1/56\), \(P=xD\) and proper \(a,b\) are
distinct roots of the interior Jacobi sextic \(D\).
Clearing the previous ratio gives
\[
 E(a,b)=a^6(5b-2a)(7b-6a)L_7(b)
        +b^4 P_{4,h}(a,b)L_7(a)=0,\qquad
 P_{4,h}(a,b)=a^4P_4(b/a).
\]
This is a polynomial relation even before any
denominators are evaluated. The finite-free proof is the
same as for the eleven-dead no-Lobatto test: \(D/429=d\)
is monic over \(\mathbb Z_{(1237)}\), with six distinct
roots \(184,435,507,731,803,1054\) modulo 1237. Adjoin
\(a\) with \(d(a)=0\), then \(b\) with
\((d(b)-d(a))/(b-a)=0\), the latter being a monic
polynomial of degree five in \(b\). This is finite free
of rank 30, and reduction is the product algebra over
the ordered distinct six-root pairs. The new pure-Python
replay verifies that the product of the thirty \(E\)
residues is \(1053\ne0\). Hence multiplication by \(E\)
is invertible after tensoring with the rationals; such
a distinct real root pair cannot have \(E=0\).
This excludes \(b_{20}=1/56\).

### First live stage

Now \(P(0)=-(1-56b_{20})\ne0\). Zero is outside \(\nu\),
since \(\nu\ne0\), and any live origin there would have
had to be a root of \(P\); hence all clock-zero stages
are dead. Prior to the first actual \(\nu\) row, all
clocks are zero or \(\lambda,\mu\) by the receiver note.
If there were a live row before it at one of the latter
nonzero labels, use \(Q_2=x(x-\lambda)(x-\mu)\) in the
physical variable. Its input and that of \(xQ_2\) vanish
on that entire prefix, including that row; their true
primitive defects, of grades four and five, also must
vanish at every live clock outside \(\nu\). Thus both
integrals at that nonzero old clock would vanish. Scaling
that clock to one and writing \(u\) for the other
scaled dead label, the integrals of
\(x(x-1)(x-u)\) and \(x^2(x-1)(x-u)\) to one are
\((2u-1)/12\) and \((5u-3)/60\); they have no common
root. This argument includes all old-label and zero
repeats. Therefore no preceding row can be live and the
first actual \(\nu\) row is the first live stage.

The non-Lobatto ten-dead case remains open; no global
stage lower bound has changed.

## 13. A spectral restriction excludes the pinned twelve-dead four-label case

The spectral read lemma
below is independent of placement and can be reused for other
mask counts. Its new application: a real ordinary DIRK14
tableau of width twenty cannot have twelve dead stages at
exactly four numerical labels with the terminal-pinned
Lobatto inventory. In particular this excludes the **live
literal origin** four-label case, or whenever all forward
seventh pures are dead. Section 14 treats the dead literal origin with a nonpure
escape and a non-Lobatto terminal weight. Masks with five
or more labels remain open here. No unrestricted
absolute zero-weight cap smaller than twelve is claimed.

### 1. Krylov and dual detection lemmas

Write \(Y=I-C\) for the reflected clock, \(N=A^{\mathsf T}\)
for the primitive with physical order reversed, \(g=b\) for
the seed, and \(F_d^-\) for the actual reflected pure space.
It has \(YF_d^-\subseteq F_{d+1}^-\).
Let \(Z\) denote the set of dead coordinates, \(\Lambda\)
their numerical **reflected** clock labels, and \(\pi_Z\)
their coordinate restriction. The restriction commutes
with the diagonal clock on its coordinate set.

If \(\pi_Z\) is injective on \(F_j^-\), then for any
\(u\in F_d^-\) with \(d\le j\) it is injective on the full
Krylov span \(u,Yu,\ldots,Y^{j-d}u\). If \(m\) is the
number of nonzero clock blocks of \(u\) and \(m_Z\) the
number of those blocks with a nonzero actual read on
\(Z\), this gives the exact rank equality
\[
                   \min(m,j-d+1)=\min(m_Z,j-d+1).
\]
Indeed the independent block vectors reduce both rank
computations to the ordinary Vandermonde rank on their
distinct clock labels. More generally the difference of
the two ranks is at most \(\dim\ker(\pi_Z|_{F_j^-})\);
the injective statement applies to a whole multivector
span \(\sum_{h=0}^{j-d}Y^h F_d^-\) as well. In particular,
if \(d+|\Lambda|\le j\), the full dead-label hull
\(Q_\Lambda(Y)\) annihilates \(F_d^-\): it gives a paid
\(F_j^-\) column vanishing on the mask. These assertions
are only for pure spaces: the weighted polynomial
seed columns already vanish on dead coordinates, so one
cannot transfer injectivity to \(E_j^-\).

One can exceed that restriction grade using paid dual
scalar powers, **without asserting injectivity at the
higher grade**. Let \(m_\Lambda=|\Lambda|\) and
\(u\in F_d^-\). The column \(Q_\Lambda(Y)u\) is a genuine
pure of grade at most \(d+m_\Lambda\) and is supported
only on live rows outside \(\Lambda\). It also has zero
read at the literal terminal stage: in the reflected
orientation that is the literal origin, \(y_{20}=0\)
and the first primitive row is zero, so every reflected
zero-model column has zero first read. In the paid range \(d+m_\Lambda\le13\), if the remaining
candidate live sites have distinct numerical clocks
and at most \(14-d-m_\Lambda\) of them survive, the
column must be zero. Indeed a grade-\((d+m_\Lambda)\)
reflected pure has paid unweighted clock moments of
powers 0 through \(13-d-m_\Lambda\), and the resulting
Vandermonde on those sites has full column rank.
When there are repeated live sites, this test kills
only the pools and is not independent coordinate
injectivity. Nor does it detect a missing block once
the number of candidate live labels exceeds its
actual degree budget without more information.

### 2. Actual injectivity and actual Lobatto inventory

Now suppose \(z=12\). The audited identity
\(\operatorname{rank}(F_7^-|_Z)=z-h\) and
\(z\le2h+2,\ h\le5\) give \(h=5\) and reflected
grade-seven injectivity. Restriction to **each** earlier
pure space is therefore injective, in particular
\(F_6^-\) has rank five on the dead mask. This does
not give injection on \(F_8^-\) or above.
If the literal origin is live, then
\(\dim(E_7^+\cap Z)=z-5=7\) by the middle seam, and
any dead-supported grade-seven model is orthogonal
to \(\mathcal P_6\) and vanishes at the literal origin.
Test the model \(x P(x)\) against \(P\) to see it
is pure. Thus \(F_7^+\subset Z\) in that case.

The terminal axis model is \(\Phi(x)=56b_{20} xD(x)\),
with \(D(1)=1\) the degree-six Jacobi polynomial at the
tight seam. If \(F_7^+\subset Z\), independently of whether
the literal origin is live, its pure difference
\(e_{20}-\Phi(c)\) vanishes on live rows; its terminal read
then gives \(b_{20}=1/56\). Conversely, even if \(F_7^+\)
is not all dead, a pinned \(b_{20}=1/56\) still makes this
difference vanish on live rows. Indeed the dead-supported
space \(E_7^+\cap Z\) has dimension seven; its model is at
most a line, since the only polynomial of degree at most
seven orthogonal to \(\mathcal P_6\) is a multiple of
shifted \(L_7\). If that model line does not vanish, the
live seventh image is one-dimensional and contains
\(L_7(c)|_{\rm live}\), by subtracting the model polynomial
from a dead-supported column. The live image has nonzero
terminal read, while the axis difference has zero terminal
read at the pinned weight. Thus in each pinned case all
nonterminal live clocks are
roots of \(xD(x)\). There are at least seven distinct
nonunit labels with nonzero scalar pools by the exact
degree-thirteen test \((1-x)\) times the squared hull
of at most six such labels. There are exactly eight
live positions including the literal terminal, so all
these seven nonunit sites are live, distinct, and exactly
the seven roots of \(xD(x)\); the unit clock is unique
among live positions. The signed individual weights are
fixed as their degree-seven cardinal integrals, since
all eight live numerical clocks are distinct and the
scalar quadrature is exact through degree thirteen.
They are positive: at an interior node use \(x(1-x)\)
times the squared hull of the other five interior nodes;
at 0 or 1 use respectively \((1-x)D(x)^2\) or \(xD(x)^2\).
These polynomials have degrees at most thirteen and
isolate the indicated node with strictly positive integral.
Reflection yields the same
eight Lobatto labels, since \(D(1-y)=D(y)\). The seven
nonzero live labels in reflected coordinates are the
six interior roots and 1. They need not occur in
numerical order. In particular one of those labels may
be original clock zero at a nonliteral live row if the
literal origin is dead; the arithmetic below includes it.

### 3. Four dead labels force five shared live labels

Suppose exactly four dead numerical labels, so
\(Q_\Lambda\) has degree four. The spectral mask lemma
with \(d=3,j=7\) forces \(F_3^-\) to be supported on
\(\Lambda\). Let \(u_1\) be the first nonzero reflected live clock in physical order. If \(u_1\notin\Lambda\), both primitive discrepancies on \(y\) and \(y^2\) vanish at its row. The earlier marked seed inputs are zero, so the first identity gives \(N_{ii}=u_1/2\); the second discrepancy is then \(g_i u_1^3/6\ne0\). Thus \(u_1\in\Lambda\).
This initial fact does not assume the backward
cubic has an ordinary weighted square identity.

Inductively assume the first \(k\) nonzero live
reflected labels are shared with the dead set, for
\(1\le k\le4\). For any \(u\in F_{3+k}^-\),
\(Q_\Lambda(Y)u\) is a genuine \((7+k)\)-pure.
Its surviving live support excludes the literal
terminal and the \(k\) known shared live labels.
There are at most \(7-k\) surviving live rows, all
with distinct clocks. The \(7-k\) paid scalar powers
(degrees 0 through \(6-k\)) force it to vanish by
the dual detection lemma. Thus \(F_{3+k}^-\) is
supported on \(\Lambda\).

If the next live nonzero label \(u_{k+1}\) were outside
\(\Lambda\), the first \(3+k\) scalar primitive
discrepancies vanish at its actual row. Apply them
to the degree-\((k+2)\) polynomial
\[
                 p(y)=y\prod_{h=1}^{k+1}(y-u_h).
\]
Indeed its current and earlier seed-marked inputs
are all zero: at the earlier nonzero seed clocks
listed in the product, at the reflected origin by
the factor \(y\), and at every intervening dead
physical row because \(g=b\) is zero there,
regardless of its clock. The genuine primitive
would give \((Jp)(u_{k+1})g_{k+1}=0\), and the seed
at this live row is nonzero. The finite guard below
excludes that integral zero. Hence \(u_{k+1}\in\Lambda\).
After \(k=4\) this forces five distinct shared
labels in the four-label dead hull, contradiction.

### 4. Exact finite guard on the Lobatto tuples

Use \(D(y)=429y^6-1287y^5+1485y^4-825y^3+225y^2-27y+1\).
Over \(\mathbb Z_{(1237)}\) the polynomial
\((y-1)D(y)/429\) is monic. Its seven roots modulo
1237 are the six distinct roots
\(184,435,507,731,803,1054\) and 1. Adjoin successively
an ordered tuple of distinct roots by dividing the
remaining monic polynomial by the already adjoined
linear factors at each step. The resulting algebra
is finite free and reduces to the product of fields
over all distinct ordered residue tuples. The integral
\(\int_0^{u_{k+1}}y\prod_{h=1}^{k+1}(y-u_h)\,dy\)
is an element of this algebra (antiderivative
denominators divide integers at most seven). It is
symmetric in the first \(k\) labels. The [exact replay](dirk14-twelve-dead-four-label-lobatto-replay.py)
checks all choices of the last label and the unordered
preceding set: for tuple sizes 2,3,4,5 there are
42,105,140,105 cases, with products of residues
1192,787,994,395, respectively, all nonzero mod 1237.
Every ordered residue value is therefore nonzero.
Multiplication by the integral has nonzero determinant
after base change to \(\mathbb Q\), making it a unit;
no real ordered tuple of distinct corresponding
Lobatto roots can give zero.

The induction uses the exact restriction injection
only at grade seven for the initial cubic. Its later
steps use precisely the dual pairing budgets through
grades eight, nine, ten, and eleven, respectively.
It does not assume injectivity at those grades or
assume numerical monotonicity of the physical clocks.

## 14. The non-Lobatto twelve-dead four-label branch is impossible

In a real ordinary
DIRK14 tableau of width twenty, twelve dead stages cannot
be concentrated on exactly four numerical clocks. Section 13 excludes the terminal-pinned Lobatto subcase. This section treats its dead-origin, nonpure escape
with \(b_{20}\ne1/56\). Together with the older bound for
at most three labels the conclusion covers at most four
dead labels. Masks on five or more dead labels are not
excluded.

The extra ingredient, beyond the exact first two clean
receiver ratios, is an actual *shared nonzero nonterminal
clock*: the reflected cubic's first marked live row must
read a clock also present among the dead rows. Its cubic
hull membership and its live terminal-profile membership
give one additional scalar compatibility test.

### 1. The actual live and dead inventories

Write \(Z\) for the full twelve-axis dead space, and use the
audited tight middle mask identity. It gives
\(\dim(F_6^+\cap Z)=5\), and the restriction of \(F_7^-\)
to \(Z\) is injective (rank \(12-5=7\)), hence the restriction
of \(F_6^-\) still has rank five. Therefore
\(\dim(E_7^+\cap Z)=7\) by the middle seam.
Every such column has scalar model orthogonal to
\(\mathcal P_6\) by weighted scalar pairings, so that
model is a multiple of the shifted Legendre \(L_7\),
normalized by \(L_7(1)=1,\ L_7(0)=-1\).
If the entire dead-supported space were pure, then
the forward seventh space would be completely dead and
the pinned-case conclusion would apply. Thus the model
line is nonzero, the literal origin is dead (its read on
a nonpure \(L_7\)-model column is nonzero), and the live
image of \(F_7^+\) is the line \(L_7(c)\) restricted to
the live coordinates, by subtracting the polynomial
model of a dead-supported column. All sixth pures are dead.

Use the literal terminal model
\(\Phi(x)=56b_{20}xD(x)\), \(D=L_7'/56\), from the
tight borders. Then \(e_{20}-\Phi(c)\) is a seventh
pure with live image
\((1-56b_{20})L_7(c)\), by its terminal read. Thus
each nonterminal live clock is a root of
\[
               \Pi(x)=56b_{20}xD(x)+(1-56b_{20})L_7(x).
\]
There are at least seven distinct nonunit quadrature
labels with nonzero pools: otherwise \(1-x\) times the
squared hull of at most six such labels would violate
the degree-thirteen scalar moment test. There are
only eight live stages including the terminal, so
all eight live clocks are distinct and the terminal
is the unique live clock one. No live clock is zero
because \(\Pi(0)=-(1-56b_{20})\ne0\). Also \(L_7\)
does not vanish at any live stage: at a nonterminal
live root of \(\Pi\) this would force \(D\) to vanish
there too, contradicting the simple Legendre roots;
at the terminal \(L_7(1)=1\).
The exact four dead labels are consequently zero and
three nonzero labels, denoted by \(\Lambda\).

### 2. Two proper live receivers give two equations

Let \(a,b\) be the first two distinct nonzero labels
outside \(\Lambda\) in physical forward chronology,
with physical rows \(i<j\). They are live and proper:
there are at least five nonzero live labels outside
the three-label hull, and the sole live unit row
is the terminal. Normalize \(x=c/a,\ N=A/a\) and
\(t=b/a\ne0,1\); this scales the model discrepancies,
not the overall endpoint of the method. Let \(H\)
be the monic cubic hull of \(\Lambda/a\), \(Q=xH\),
\(R=(x-1)Q\), and \(Jp(z)=\int_0^z p(x)\,dx\).
Before row \(i\), \(Q(x)\) vanishes (the other
possible preceding clock is zero, included by its
factor \(x\)). Strictly before row \(j\) its sole
nonzero entry is at \(i\); the live clock \(a\) has
just one physical occurrence (outside the dead hull
and live distinctness), and zero-clock repeats cause
no input. The input \(R(x)\) is zero through the
strict prefix before \(j\).

The commutator on \(Q\) is sixth pure, so its read
at \(i\) is zero and the diagonal there is zero.
The commutator on \(R\) is seventh pure and zero by
causality at \(i\). Since the live seventh line is
\(L_7(c)\) with nonzero read at \(i\), it also vanishes
at \(j\), forcing that diagonal zero. Thus the fourth-
and fifth-degree inputs \(Q,xQ\) give
\(JQ(1)=J(xQ)(1)=0\). The sixth-grade primitive
of \(R\) gives \(JR(t)=0\).
The seventh pure for \(xR\) (degree-six input) reads
\(-J(xR)(1),-J(xR)(t)\) at the two stages, so their
ratio is
\[
       W=\frac{L_7(b)}{L_7(a)}
        =-\frac{t^4P_4(t)}{D_t},\quad
 P_4(t)=100t^4-460t^3+819t^2-672t+210,\quad
 D_t=(5t-2)(7t-6).
\]
For detail, the first two moments force
\(H=H_1+\rho H_2\) with
\(H_1=x^3-12x^2/7+6x/7-4/35\) and
\(H_2=x^2-6x/5+3/10\).
The primitive \(JR(t)=0\) gives
\(\rho=-2D_t/(21(4t-3))\) as in the earlier actual
two-receiver notes: \(4t-3=0\) is already impossible
in the moment equation. If \(\rho=0\), the seventh
read \(J(xR)(1)=\rho/600\) is zero and hence
\(J(xR)(t)=0\) too. The two \(H_1\) primitive factors
\((5t-2)(7t-6)\) and \(30t^2-35t+8\) have no common
root outside 0 and 1. Thus \(\rho\ne0,D_t\ne0\), and
direct integration gives the displayed ratio.
There is no inequality between the numerical clocks
\(a,b\) assumed by these equations.

As both \(a,b\) are roots of \(\Pi\), and
\(L_7(a)L_7(b)D(a)D(b)\ne0\), the same ratio also equals
\(bD(b)/(aD(a))\). Put \(\xi=1/a\) and write
\[
 F(\xi,z)=\xi^6 D(z/\xi),\qquad G(\xi,z)=\xi^7 L_7(z/\xi).
\]
Thus \(U(\xi,t)=V(\xi,t)=0\) where the two polynomials are
\[
 U=D_tG(\xi,t)+t^4P_4(t)G(\xi,1),\qquad
 V=D_tF(\xi,t)+t^3P_4(t)F(\xi,1).
\]

### 3. The shared clock supplies a third equation

Multiplying any vector in \(F_3^-\) by the four-label dead
hull in the reflected clock gives a true \(F_7^-\) pure
whose dead restriction vanishes. Exact grade-seven
injectivity makes the product zero, so all \(F_3^-\)
profiles are supported on the dead clock labels. At the first nonzero marked live clock in reverse chronology, if the clock were outside the dead hull, both marked primitive discrepancies on \(y\) and \(y^2\) would vanish. All earlier marked seed inputs are zero, so the first discrepancy forces the diagonal to be half this nonzero reflected clock. The second discrepancy is then the seed times the clock cube divided by six, which is nonzero. In original coordinates this stage therefore gives a shared clock \(\theta\) in the dead hull and the live nonterminal set. It differs from 1 because its
reflected clock is nonzero, from 0 because there is no
live zero, and from the clocks \(a,b\) because both
are outside the dead hull.

Put \(u=\theta/a\), so \(u\ne0,1,t\). The condition
\(H(u)=0\), cleared of its already nonzero denominator,
is \(H_t(u)=0\) for
\[
 H_t(u)=3(4t-3)(35u^3-60u^2+30u-4)
                  -D_t(10u^2-12u+3).
\]
Also \(\Pi(\theta)=\Pi(a)=0\) gives \(S(\xi,u)=0\), where
\[
                S(\xi,z)=zF(\xi,z)G(\xi,1)-F(\xi,1)G(\xi,z).
\]
This is divisible as an integral polynomial by \(\xi\)
(the constant in \(\xi\) cancels) and by \(z-1\)
(the evaluation at 1 cancels); the latter remains
an exact division after removing \(\xi\).
Write \(S_0(\xi,z)=S(\xi,z)/(\xi(z-1))\).
The equations \(U=V=0\) also give \(S(\xi,t)=0\)
directly, and hence \(S_0(\xi,t)=0\) since \(\xi\ne0\)
and \(t\ne1\). Use the ordinary polynomial divided
difference
\[
             T(\xi,t,z)=
                   \frac{S_0(\xi,z)-S_0(\xi,t)}{z-t}.
\]
At the shared actual clock \(u\ne t\), it is zero.
Thus \(M(\xi,t)=\operatorname{Res}_{z}(H_t(z),T(\xi,t,z))=0\),
and consequently the ratio \(t\) must be a common
root of
\[
      A(t)=\operatorname{Res}_{\xi}(U,V),\qquad
      B(t)=\operatorname{Res}_{\xi}(V,M).
\]
Padded Sylvester resultants still vanish at all these
specializations, including any specialization with a
leading-degree drop, since there is a common finite
root at each required eliminating step.

### 4. Exact and modular finite certificate

The [standalone Python replay](dirk14-twelve-dead-four-label-generic-replay.py) uses fraction-free
integer Bareiss determinants and exact Newton
interpolation to compute the principal resultant \(A\).
Its interpolation degree bound is \(6\cdot9+7\cdot8=110\).
The primitive integral polynomial has degree 104 and
admits exact integral removal of \(t^{21}(t-1)^{13}\).
The quotient \(A_0\) has degree 70 and nonzero reads at
0 and 1. No factor chosen from a modular degeneration
is discarded. The actual \(t\) differs from 0 and 1,
so it must be a zero of this quotient.

For the modular check of \(B\), work in the single
prime field \(\mathbb F_{449}\). The degree bounds for
\(T\) in \((\xi,t,z)\) are \((12,5,5)\).
The degree bounds for \(M\) are \((36,25)\) in
\((\xi,t)\), since \(H_t\) has degrees \((2,3)\) in
\((t,z)\). Hence \(B(t)\) has degree at most
\(36\cdot8+6\cdot25=438<449\). Exact interpolation
of all padded modular Sylvester samples at 439
distinct ratios therefore computes the whole
modular resultant, with no omitted infinite-root
or degree-drop specializations. An extra independent
sample is checked. The modular result is
\[
       \deg(\overline{A_0})=70,\qquad
       \deg(\overline B)=390,\qquad
       \gcd(\overline{A_0},\overline B)=1 .
\]
The leading coefficient of \(A_0\) is preserved
modulo 449. Thus a nonconstant primitive rational
common factor (after Gauss) would have a leading
coefficient dividing that unit and would remain a
nonconstant common factor modulo 449. This contradiction
does not require knowing the exact degree of \(B\);
the interpolation degree bound and its nonzero
modular reduction suffice. In particular neither
a hidden \(t=0,1\) factor nor a lost leading term
can account for the gcd test.

This excludes the non-Lobatto exact-four case. It
uses the exact initial reflected restriction injection
at grade seven and the two actual outside receivers,
not an asserted generic grade-eight injection or any
assumption on five or more dead labels.

## 15. Fully shared twelve-dead masks and two successive retaps

**Written chronological restrictions.** In the width-twenty real
order-fourteen mask with twelve dead rows, \(m\) is the number
of numerical dead labels, and \(e\) counts those shared with
live labels other than the literal terminal's unit clock.
The pooled restriction below applies at \(e=m\). The retap
and tail obstruction apply at \(e=m=5\) with a dead literal
origin. This pinned mask is impossible (§§15.34–35):
the first live row would have to be seven, and neither
possible early repeat can occur there. When the five
reflected cubic pools are nonzero, the chronology proof
uses at least five dead rows after the second live, so
\(i_b\le9\). Other twelve-dead masks and the unrestricted
stage-count interval are not settled by this exclusion.

### 15.1. The actual pooled matrix

If all dead labels are shared, the scalar terminal parameter
is pinned: literal \(c_1=0\) would be an unshared dead label
if \(\sigma=56b_{20}\ne1\), since \(G_\sigma(1)=\sigma-1\)
in [the live terminal family](DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md).
Thus the eight distinct live inventory is the Lobatto set
\(\mathcal X=\{0,1\}\cup\{D=0\}\), with \(L=P_7(2x-1)\)
and \(D=L'/56\). No dead stage has clock one. Forward
\(F_6^+\) is dead already for words: its eight paid scalar
powers separate the eight distinct live sites. The
reflected \(F_7^-\) localizes to the dead labels: if
\(m\le6\), apply the hull detector of §13 at grade \(7+m\)
to the \(7-m\) unshared nonunit live sites. If \(m=7\)
there are no such sites. Its literal reflected origin
read is zero. Its seven unweighted scalar moments
therefore kill every clock pool.

For each live \(\lambda\), write \(i(\lambda)\) for its
unique live row, \(\beta_\lambda=b_{i(\lambda)}\), and
\(M_{\lambda\mu}=\sum_{c_j=\mu}a_{i(\lambda),j}\).
Let \(Jp(x)=\int_0^x p\), \(Kp(x)=\int_x^1p\), and
\(M^\star=W^{-1}M^TW\), \(W=\operatorname{diag}(\beta)\).
The true scalar primitive conditions give \(Mp=Jp\)
through degree five on the live rows. Pooling the actual
reflected primitive defects gives \(M^\star p=Kp\)
through degree six. In the latter equation the donor
live rows for label \(\mu\) can only be at or after its
first physical occurrence \(j(\mu)\). If at most five
nonterminal live clocks were in that suffix, the reflected
hull of those clocks including the literal reflected
origin would kill all marked input. Its integral to
\(1-\mu\) is nonzero by the pinned ordered tuple check
(§13, and [length five here](DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md));
the singleton integral is \(- (1-\mu)^3/6\).
Thus every nonterminal label first occurs no later than
the second nonterminal live row.

Put \(P(x)=xD(x)/429=\prod_{\mu\in\mathcal X\setminus\{1\}}(x-\mu)\).
The actual terminal column is zero. Let \(M_0\) integrate
the degree-six interpolant on the seven nonterminal nodes.
Then \(M_0^\star p=Kp\) through degree six, by
\((p,M_0q)_W=\int pJq=\int(Kp)q\) for \(\deg p,\deg q\le6\):
the error is orthogonal to degrees through six and has
zero terminal read, so the possible \(L\)-component
vanishes. The difference \(M-M_0\) ignores the terminal
input and kills polynomials through degree five, so is
a column times the leading-coefficient functional on
that interpolant. Exactness of its adjoint through
degree six puts that column on the \(L\)-line. Hence
\[
       M_{\lambda\mu}=
       \frac{\displaystyle J\!\left(\frac{P(x)}{x-\mu}\right)(\lambda)
                       +\eta L(\lambda)}{P'(\mu)}
       \quad(\mu\ne1),\qquad M_{\lambda,1}=0.                 \tag{20}
\]
All divisions by \(x-\mu\) are exact polynomials. When
literal row one is live, its zero row forces \(\eta=0\).
Equation (20) never identifies an individual repeated-clock
coefficient with its pooled entry.

### 15.2. The first live pair must retap through a dead row

Now take \(m=e=5\) and a dead literal origin. The pinned
tuple test under \(F_7^-\) localization forces the first
five reflected nonunit live clocks shared. Thus the
first two forward live clocks \(a,b\) are the only
unshared nonterminal ones, both proper interior nodes.
Their physical rows \(i_a<i_b\) satisfy \(M_{ab}=0\),
so (20) fixes
\(\eta=-J(P/(x-b))(a)/L(a)\ne0\) by the pinned
length-five integral; \(L\) is nonzero at every Lobatto
node. Hence the forward seventh pure
live image is exactly the \(L\)-line. The first live
row \(a\) sees all five shared labels earlier as dead
stages: if a proper shared label were absent, the
degree-five hull of the other possible inputs (including
zero and \(a\), but not the unavailable \(b,1\)) would
contradict the exact primitive by the pinned length-four
test. Omitting a zero pooled proper-shared tap gives
the same contradiction.

Set \(Q=P/((x-a)(x-b))\) and \(v=AQ(c)-JQ(c)\in F_6^+\).
On dead rows before \(i_a\), \(v_j=-JQ(c_j)\); on
\(i_a<j<i_b\), add \(a_{j i_a}Q(a)\). There is no
shared live input before either receiver, and \(v\)
vanishes at all live rows. Let \(T\) interpolate \(JQ\)
on the five shared nodes and zero at \(a,b\), of degree
at most six. Comparing the reads of \(Av\) on the
\(L\)-line at \(a,b\), the \(\eta\) in (20) cancels:
\[
       Q(a)\sum_{i_a<j<i_b} a_{i_b j}a_{j i_a}
              =(JT)(b)-L(b)(JT)(a)/L(a).                     \tag{21}
\]
Only the constant-on-clock part uses pools. The exact
nonvanishing certificate below forces a genuine dead
retap in the open interval between the receivers.

### 15.3. The reverse five-label split

Write \(N=A^T\) in reverse, \(Y=I-C\), \(g=b\), and
\(d^-=N Y^2g-Y^3g/3\). The actual reflected **word**
\(F_7^-\) has zero read at \(i_b\) by localization; this
does not assume anything from the cubic verifier.
Its scalar primitives prescribe \(a_{j i_b}b_j/b_{i_b}\)
as the unique degree-six quadrature on the seven suffix
live nodes, including the actual current node \(i_b\)
with its diagonal. At each shared live donor \(j\)
this weight is nonzero: its cardinal numerator is the
hull of the other six donor nodes, with reflected zero
and five nonzero labels including \(1-b\), so use the
pinned length-five check. Stage 19 has \(d^-_{19}\ne0\)
by its actual first nonzero reflected read and the exact
second primitive.

For \(0\le j\le3\), \(NY^j d^-\in F_7^-\), so at
\(i_b\) the five-label vector
\[
          R_\mu=\sum_{s>i_b,\ c_s=\mu}a_{s i_b}d^-_s
\]
has four zero scalar moments. Do not drop dead \(s\):
their \(d^-_s\) may be nonzero. Thus \(R\) is zero
or every coordinate is nonzero. Call a shared clock
active if \(AQ(c)\ne0\) at a dead row there. Activity
can only occur after \(i_a\). At any inactive proper
label the shared live cubic is zero: the five paid
pairings of \(v\) with \(d^-\) and clock powers through
four separate the dead blocks, and \(d^-\) has zero
total clock pool. Since \(v=-JQ(\mu)\) in that block
and \(JQ(\mu)\ne0\) by the pinned length-four test,
the live cubic is forced zero.

If no dead stage follows \(i_b\), the row-19 product
makes \(R\ne0\) and all four proper shared clocks
need active dead rows between \(i_a,i_b\). In general
\(R\ne0\) requires an after-\(i_a\) dead representative
at each proper shared clock: either it is active or,
if not, some later \(s>i_b\) gives \(a_{s i_b}d^-_s\ne0\)
at that same clock. At the latter site the actual
taps from \(i_a,i_b\) are both nonzero and satisfy
\(a_{s i_a}Q(a)+a_{s i_b}Q(b)=0\). Thus \(R\ne0\)
implies \(i_a\le9\). If \(R=0\), the nonzero
row-19 product must be cancelled by a later dead row
at its clock. The first retap (21) and this later
contribution are separate requirements.

### 15.4. The zero moment vector needs two later dead rows

Suppose \(R=0\) with exactly one later dead row \(s\).
Then \(i_b=13\), \(14\le s\le17\), and the cropped
reflected word cubic has precisely the two nonzero
entries at physical \(19,s\), the same clock. These
entries have cancelling output products at \(i_b\);
all other shared live reads are zero by the nonzero
quadrature taps. Crop the eight actual reflected rows
\(20,19,\ldots,13\) as local slots \(0,1,\ldots,7\).
If \(\ell\) denotes the slot of \(s\), shear by
\(S=I-(d^-_\ell/d^-_1)e_\ell e_1^T\), with the
operators and seed transformed simultaneously.
The shear is causal, commutes with the clock, and
moves the dead seed to a nonzero one at \(\ell\).
With \(G=\operatorname{diag}(Sg)\), take
\(\widetilde A=G^{-1}SNS^{-1}G\), lower triangular
with seed \(\mathbf1\),
the same clocks, and cubic a nonzero multiple of
\(e_1\). The last output row \(\omega^T\) has
\(\omega_1=0\), with its former coefficient moved
to \(\ell\) at the same clock. The physical slot
order is unchanged. This output integrates all
word inputs through grade six from \(0\) to \(r=1-b\)
by the exact actual reflected row at \(i_b\); no
ordinary adjoint order is assumed.

Let \(\mathcal S\) be the five shared reflected
labels, \(H=\prod_{\xi\in\{0,r\}\cup\mathcal S}(x-\xi)\),
and \(U_\xi=J(H/(x-\xi))(r)\). On the seven distinct
output slots \(\omega_\xi=U_\xi/H'(\xi)\). For
\(m=0,1\), take \(K_m(x)=\int_x^r t^m\,dt\) and
\(w_m=\omega^TC^m\widetilde A-(\omega\odot K_m(c))^T\).
The word conditions kill the physical slot-1 read
and give orthogonality to degrees \(5-m\) on the
other slots, by exact \(\int x^m Jp=\int K_m p\).
The cardinal coefficient at degree six and the
actual last column then give, at those slots,
\[
       w_0(\xi)=\kappa/H'(\xi),\qquad
       (w_1-rw_0)(\xi)=\tau(\xi-r)/H'(\xi),\qquad
       \kappa=\omega_r^2 H'(r).
\]
At the actual penultimate slot 6 (physical row 14,
including if it was the sheared dead row), its clock
\(q\) is shared; only slots 6,7 can read its column.
Their entries give
\[
                \tau=\kappa+U_q((r-q)/2-\omega_r).
\]
Let \(Z=\widetilde A e_1\). The grade-four pure
proportional to \(Z\) yields \(\omega^TC^j Z=0\)
for \(j=0,1,2\) and \(w_m Z=0\) for \(m=0,1\);
the latter uses the actual output tests of
\(C^m\widetilde A Z\), grades five and six.
Triangularity gives \(Z_0=0\) and the last row
gives \(Z_7=\omega_1=0\). If \(\kappa,\tau\)
and the determinant with five shared rows
\([1,\xi,U_\xi,\xi U_\xi,\xi^2U_\xi]\) are nonzero,
these five probes force \(Z=0\) at all shared
output slots (divide those values by \(H'(\xi)\)).
But at local slot 2 (physical row 18) the
degree-two primitive is exact, its cubic read
being zero. For its clock \(v\) and slot 1's
distinct nonzero clock \(u\), apply it to
\(x(x-v)\): only slot 1 can supply a nonzero
input, and
\(\widetilde a_{2,1}u(u-v)=-v^3/6\ne0\).
This is the contradiction.

The [combined split replay](dirk14-twelve-dead-five-label-retaps-replay.py)
checks all guards in (21) and §15.4 at the split
prime \(1237\). For (21), use
\(T=JQ-(JQ)(a)P/(P'(a)(x-a))-(JQ)(b)P/(P'(b)(x-b))\)
and clear \(P'(a)P'(b)\) in the cross-read.
For §15.4, check \(U_r\), the five-node determinant,
and
\[
 H'(r)\tau=U_r^2+U_q\bigl(H'(r)(r-q)/2-U_r\bigr)
\]
at every ordered proper pair \(1-a,r\) and all
five shared choices of \(q\). The replay checks
the 30 ordered pairs and 150 penultimate choices,
with products \(40,329\) for the first cross-read
and its cleared version and \(545,509,517,592\) for
the tail factors and normalized combined test.
The full ordered-root algebra of \(D/429\) over
\(\mathbb Z_{(1237)}\) is finite free by successive
monic divisions; its reduction splits on all
distinct interior-root tuples. Derivatives in the
cardinal divisions are units at these residues.
The cleared elements are polynomials in the roots
with antiderivative denominators at most seven,
and their multiplication determinants are nonzero
on the split reduction. Thus each cleared element
is a unit after scalar extension to \(\mathbb Q\)
and cannot vanish at any ordered real tuple.
The remaining unmarked interior roots only permute
the determinant rows and the five \(q\) choices.

If \(R=0\), two later dead rows and the intervening
retap use at least three of the twelve dead rows
after \(i_a\). Thus \(i_a\le10\), since \(R\ne0\)
already gives \(i_a\le9\). At equality \(i_a=10\),
necessarily \(i_b=12\), there is one intervening
dead row and precisely two later dead rows, at
least one at clock \(c_{19}\). Section 15.5 excludes
this equality residual; the other five-label cases remain open.

### 15.5. The zero five-label vector needs at least three later dead rows

Suppose the pinned five-shared dead-origin mask has \(R=0\)
and exactly two later dead rows. Six later live rows give
\(i_b=12\), without any assumption on the numerical index
of the first live row. Crop the actual reverse word system to
original rows \(20,\ldots,12\), numbered \(0,\ldots,8\).
Its last read exactly integrates word inputs of grade at most
six from 0 to \(r=1-b\), by the word \(F_7^-\) vanishing at the
unshared row \(i_b\). Let \(h=1-a\). The zero five-label vector
\(R\) cancels the cubic products separately at each clock.
The [leading-seed rank argument](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#1-a-general-leading-two-seed-clock-lemma)
makes physical rows 20, 19 and 18 live with distinct clocks.
One late dead cubically nonzero slot pairs with row 19
(local slot 1) at reflected clock \(u\); local slot 2
has reflected clock \(v\). Call the second late clock
\(\mu\), which may equal \(u\).

For **different** late clocks, whenever a clock has two
nonzero cubic reads, subtract from the **later reflected**
coordinate the earlier times their
cubic-read ratio. The same-clock shear \(S\) is causal;
replace \(N,g\) by \(SNS^{-1},Sg\). The earlier coordinate
then carries the cubic and has zero output coefficient by
the cancelled product; its physical slot is unchanged. If
the earlier member is dead it stays seed-zero, but the
later live member keeps its seed. If the other late cubic
is nonzero and its live counterpart's read is zero, its own
output coefficient is already zero and no second shear is
needed there. For **equal** late clocks, shear both later
cubic reads using row 19. Its raw output becomes zero,
and the two later raw coefficients \(L_s,L_t\) and seeds
\(g'_s,g'_t\) satisfy \(L_sg'_s+L_tg'_t=n_{8,1}g_1\ne0\).
For \(s<t\) in reverse and \(L_t\ne0\), replace slot
\(t\) by \(t+(L_s/L_t)s\) with the corresponding
similarity. This moves the output to \(t\), with nonzero
seed there. If \(L_t=0\), retain \(s\) as active. The
spare has zero raw output but may have a nonzero seed.
Scale the seven geometric output-slot seeds and
nonzero cubic-axis seeds to one by diagonal similarity;
leave a spare seed arbitrary. Write
\(A_*,C,g_*\) for the resulting word system and \(\beta^T\)
for its actual last row. There are seven seeded geometric
quadrature slots with distinct labels, at \(\mathcal X=\{0,r\}\cup\mathcal S\) where
\(\mathcal S\) consists of the five shared reflected labels.
On those slots
\[
 H(X)=\prod_{\xi\in\mathcal X}(X-\xi),\qquad
 U_\xi=\int_0^r H(x)/(x-\xi)\,dx,\qquad
 \beta_\xi=U_\xi/H'(\xi).
\]
Cubic axes have zero raw output. A spare, when present,
is at local slot \(t\) with clock \(\mu\), seed \(\gamma\),
and raw output coefficient
\(\theta\); it has either \(\gamma=0\) (distinct clocks with
a zero late cubic) or \(\theta=0\) (equal-clock consolidation).

Use \(\mathfrak w=\beta^TA_*-(\beta\odot(r-c))^T\).
It vanishes on the cubic axes by the exact word tests on
\(A_*d,A_*Cd\) (the two axes, if present, have distinct
clocks). Testing \(p(C)g_*\), \(\deg p\le5\), shows that
on geometric slots \(\mathfrak w_\xi=\kappa/H'(\xi)-
\gamma\mathfrak w_t\,\mathbf1_{\xi=\mu}\) with
\(\kappa=\beta_r^2 H'(r)\) by the actual last column.
When there is no spare the extra term is absent.
For every local \(F_4\) word pure \(f\), the five paid
probes are \(\beta^TC^j f=0\) for \(j=0,1,2\) and
\(\mathfrak w f=\mathfrak w C f=0\). The latter uses
the grade-six input \(A_*C f\), with no penultimate
assumption. The origin and last pure reads vanish.
On the five shared slots the coefficient matrix on
\(f_\xi/H'(\xi)\) has rows
\[
                  M_\xi=[1,\xi,U_\xi,\xi U_\xi,\xi^2U_\xi].
\]
Both \(\kappa\) and \(\det M\) are nonzero by the
preceding 30-pair guard. If there is a spare, its two
actual terms in the five equations are proportional
to \(\theta f_t\) and
\(\mathfrak w_t(f_t-\gamma f_{\mu,\mathrm{active}})/\kappa\).
These account for the raw output and the seed separately.

**For distinct clocks with nonzero second late cubic**,
there is no
spare, so all word \(F_4\) pures vanish at shared output
slots. If physical row 18 is not a cubic axis, its exact
degree-two primitive on \(X(X-v)\), \(v=c_2\) in the
crop, gives \(a_{2,1}u(u-v)=-v^3/6\ne0\).
The other axis is later, so this contradicts \(A_*d=0\)
there. Otherwise both axes are at original 19 and 18,
before their late copies in reverse, and all transformed
seeds are one. With their clocks \(u,v\), the first
shared output clock \(w\) must be different from both:
the now exact degree-three primitive of
\(X(X-u)(X-v)\) would otherwise have zero input and
nonzero pinned length-two integral. At \(w\) the
degree-three cardinal weights on \(0,u,v,w\) and
\(A_*d=0\) fix \(d_2=-a_{w,1}d_1/a_{w,2}\).
Here \(d_1=u^3/6\), and the denominator is a nonzero
pinned two-label cardinal tap. At the next shared
row \(x\) its four scalar primitive equations and
\(A_*d=0\) fix the row on five physical inputs.
The true grade-five pures \(A_*Cd,D_5\) satisfy the
three paid probes \(\beta^T,\beta^TC,\mathfrak w\);
their reads at \(w,x\) determine their other three
shared reads. At the third shared row \(y\), the four
scalar primitives, the \(A_*d\) read, and these two
grade-five reads give seven equations on six actual
inputs. The augmented determinant never vanishes
in the exact check below. This excludes the two
nonzero late cubic reads regardless of pair ordering.

**For a distinct-clock zero-cubic spare**, its live counterpart also
has zero cubic by \(R=0\). With the single primary
shear put \(Z=A_*e_1\), where \(e_1\) is the local
slot-1 axis, and \(E=D_4\). The only spare term in
the five probe equations is a scalar multiple of its
physical read. Consequently two \(F_4\) pures with
the same spare read have the same shared reads.
Since \(Z_v=-v^3/(6u(u-v))\ne0\), necessarily \(Z_t\ne0\).
Set \(\alpha=E_v/Z_v=u(u-v)(2u-v)/2\ne0\), from the
degree-three hull on the first three nodes. Then
\(E-\alpha Z\) is supported only on axis 1.
At the spare, the marked moments of degrees zero
through two vanish, but the cubic marked moment is
\(\alpha Z_t\ne0\). At least four predecessor clock
pools are therefore needed. If the only predecessors
are \(0,u,v,w\) with no earlier copy of \(u\), compare
the cubic moment with \(X(X-v)(X-w)\). It forces
\(\alpha=u(u-v)(u-w)\), or \(w=v/2\), impossible by
the pinned length-two test. Hence \(t\) is local
slot 5, 6 or 7, and the first two shared output
slots are \(v,w\) at actual slots 2 and 3 (the case
\(w=u\) is allowed).

Put \(F=\mathfrak w_t/\kappa\); let \(G_\mu=M^{-T}(0,0,1,\mu,\mu^2)^T\). Explicitly
keeping the two spare contributions gives
\[
      Z_\xi/H'(\xi)
          =-Z_t\big[F\,\mathbf1_{\xi=\mu}
                        +(\theta-FU_\mu)G_\mu(\xi)\big].
\]
The typed primitive at the first four physical slots
gives also \(Z_w=w^3(2v-w)/(12u(u-v)(v/2-w))\), from
\(X(X-v)(X-w)\), including \(w=u\). The exact split
check with these two reads excludes \(\mu\notin\{v,w\}\).
For either remaining label it determines both
\(\theta Z_t\ne0\) and \(\mathfrak w_t Z_t\) and
every shared \(Z\)-read: if \(\nu\) is the other of
\(v,w\), solve
\[
 Z_\xi/H'(\xi)=L_0G_\mu(\xi)+K_0\mathbf1_{\xi=\mu}
\]
at \(\nu,\mu\). The required \(G_\mu(\nu)\ne0\)
and \(-L_0-U_\mu K_0\ne0\) are in the same check.

Diagonally rescale the spare to \(Z_t=1\) (it stays
seed-zero). Then
\(\beta_t=-L_0-U_\mu K_0,\ \mathfrak w_t=-\kappa K_0\)
and all shared \(Z\)-reads are known.

**For equal clocks**, the spare shares \(u\), with
seed \(\gamma\) and zero output. Put
\(\delta f=f_t-\gamma f_{u,\mathrm{active}}\) and
\(G_u=M^{-T}(1,u,0,0,0)^T\). The five probes now give
\[
       f_\xi/H'(\xi)=-(\mathfrak w_t/\kappa)\delta f\,G_u(\xi).
\]
Again \(Z_v\ne0\) forces nonzero typed read \(\delta Z\)
and \(E-\alpha Z\) is supported on axis 1, with the
same \(\alpha=E_v/Z_v\). If physical slot 3 were an
active slot at \(w\) (including the later copy of \(u\)),
the same typed primitive through the first four
seeded inputs gives
\(Z_w=w^3(2v-w)/(12u(u-v)(v/2-w))\).
The resulting \(G_u\)-ratio at \(v,w\) is excluded
by the 2400 split checks below. Thus the spare is
actual slot 3.

Normalize \(\delta Z=1\) by a diagonal similarity at
that slot, keeping its seed arbitrary. All shared
\(Z_\xi/H'(\xi)\) are fixed as \(L_0G_u(\xi)\) with
\(L_0=(Z_v/H'(v))/G_u(v)\), and
\(\mathfrak w_t=-\kappa L_0\). The input
\(X(X-u)(X-v)\) has zero marked read through slot 3,
of clock \(u\). Thus
\[
        Z_t=\gamma Z_\star,\qquad
        Z_\star=-J(X(X-u)(X-v))(u)/\alpha,\qquad
        \gamma=(Z_\star-Z_{u,\mathrm{active}})^{-1}.
\]
The seed is genuinely nonzero; the replay checks
the denominator. Slot 4 cannot have clock \(u\):
the same hull would give \(Z_{u,\mathrm{active}}=Z_\star\),
contradicting the typed difference. Thus in this
case \(\beta_t=0\) and the fixed active probe is
\(\mathfrak w_\xi=\kappa/H'(\xi)-
\gamma\mathfrak w_t\,\mathbf1_{\xi=u}\).

**Common physical affine test for both spares.**
In either reconstruction, \(Z=A_*e_1\), the actual
last row \(\beta^T\), and the actual functional
\(B=\beta^TA_*=\mathfrak w+\beta^T(rI-C)\) are fixed.
At every row other
than axis 1 the scalar marked primitives through degree
three have their exact model plus the already known
\(\alpha Z\) correction at degree three.
Rows 0–3 are fixed by their scalar primitives and
column one (including division by the known nonzero
seed at an equal-clock spare in slot 3). On rows 4–7
use the four distinct seeded anchor columns \(0,2,3,4\)
to meet those four marked moments after the column-one
input and columns five and later are specified. Row 8
equals \(\beta^T\). In the
remaining lower triangular six entries the actual
\(B_j\) tests for columns \(j=5,6,7\) solve row seven
by
\[
 a_{7j}=(B_j-\beta_8\beta_j-\beta_5a_{5j}-\beta_6a_{6j})/\beta_7 .
\]
Thus exactly three coordinates suffice for this affine
superset of possible rows: \(a_{55},a_{65},a_{66}\).
Neither \(\beta_7\) nor the spare's raw output is
silently replaced by a seeded moment weight.

For \(D_5=A_* C^4 g_*-C^5g_*/5\) the four paid
word tests
\[
             \beta^T C A_*Z,\quad B A_*Z,\quad
             \beta^T C D_5,\quad B D_5
\]
are affine in these three coordinates, since both
\(Z\) and \(B\) are fixed. Their augmented determinant
is nonzero for every remaining staged assignment by
the exact split certificate. This contradicts the
actual word output in each case. Thus \(R=0\)
requires at least three later dead rows: zero or one
were excluded in §15.3–4. Its mandatory intermediate
then forces \(i_a\le9\); when \(R\ne0\) this bound
already holds by §15.3. No other five-label mask or
unpinned case is excluded.

**Exact guards.** The [combined replay](dirk14-twelve-dead-two-late-replay.py)
uses the split prime 1237 for the two nonzero cubic
axes and the spare clock/tap restriction. The former
checks 1800 first taps, 7200 second-row and probe
determinants, and 21600 augmented row determinants,
with products \(120,177,1128,967\) (combined \(1227\)).
The distinct-clock spare checks 5400 excluded labels
and 4200 surviving labels, products \(852,306\).
For equal clocks, the first active-slot restriction
checks 2400 marked choices, product \(201\).
The affine tests use the split prime 100279, roots
\(26138,39768,49844,50436,60512,74142\), checking
all required denominators. For distinct clocks there
are \(75600\) augmented determinants, product \(94795\).
Their count is
\(30\cdot20(1+3\cdot2)\cdot 3!\cdot3\): the ordered
proper \((h,r)\), the ordered distinct \(u,v\),
the case \(w=u\) (one allowed \(\mu\)) or three
other \(w\) (two allowed \(\mu\)), the remaining
shared-output order, and the spare slot 5,6,7.
Each of the last three slots contributes 25,200.
For equal clocks \(30\cdot20=600\) choices determine
\(\gamma\), product \(22950\). The first post-spare
active clock is one of three labels different from
\(u,v\); the last three can occur in \(3!\) orders.
Thus there are 10,800 exact augmented determinants,
product \(50140\). Over each split prime the full ordered-root
algebra
of \(D/429\) is finite free and splits on all
distinct interior-root tuples. Each fixed marked
role assignment is covered; every cardinal and
solving denominator used at that prime is a unit
on its residue components. The checked determinant
products therefore lift by the same multiplication
norm argument as in §15.4; results at the two primes
concern their separate exact guards and are not
identifying root labels across primes.

### 15.6. The leading reflected triple and one physical copy

In the pinned five-shared dead-origin mask, at least one dead
row must follow \(i_b\). More generally, row 17 cannot be live
with no suffix dead copy at any of the clocks of rows 19, 18,
17. At equality \(i_a=9\) with \(R\ne0\), the sole dead row
after \(i_b\) cannot be physical row 16. The latter conclusion
uses one additional actual word row, not a new weight bound.

Keep the actual reflected \(N,Y,g\) from §15.3, and write
\(Jp(x)=\int_0^x p(t)\,dt\). The seven live suffix nodes are
\(\{0,r\}\cup\mathcal S\), where \(r=1-b\), the current node,
and \(\mathcal S\) consists of the five shared reflected
clocks. The scalar weights \(\omega_\xi\) are the cardinal
integrals over \(0\) to \(r\); they are nonzero on
\(\mathcal S\). For a reflected pure \(f\) of word grade \(3\le k\le5\),
let \(T_f(\xi)=\sum_{s>i_b,\ 1-c_s=\xi}a_{s i_b}f_s/b_{i_b}\),
including dead sources. Its origin and current reads vanish.
Since \(NY^j f\in F_7^-\) for \(0\le j\le6-k\), its
read at \(i_b\) is zero and \(T_f\) annihilates those powers. Put
\(P(X)=\prod_{\xi\in\mathcal S}(X-\xi)\).
Cardinal interpolation gives the annihilator on five
distinct nodes as \(p(\xi)/P'(\xi)\) with \(\deg p\le k-3\).
In particular the cubic \(d^-\) has one cofactor,
and the grade-four \(e^-=N(Y^3g)-Y^4g/4\) and \(Nd^-\)
have affine pooled ratios to it when the cofactor is nonzero.

**Clean triple.** Let \(u,v,w\) be the shared clocks at
physical rows 19, 18, 17, with no later dead copy at these
clocks. These are the first three nonzero live rows in
reverse order, with no intervening physical stage.
Diagonally normalize the actual prefix by its nonzero seeds,
and write \(d,e,z\) for its normalized \(d^-,e^-,Nd^-\).
In this prefix \(C(2)\) gives \(d_u=u^3/6\), and hence
\[
 d_\xi^0=\frac{\omega_uP'(u)\,u^3/6}{\omega_\xi P'(\xi)}
 \quad(\xi\in\mathcal S).
\]
The clean rows have \(d_\xi=d_\xi^0\) and the two affine
ratios \(e_\xi/d_\xi,z_\xi/d_\xi\).
At \(u\), \(e_u=u^4/4,\ z_u=u d_u/2\). At \(v\) its
scalar powers \(0,1,2\), with discrepancy \(d_v\) in
the last, determine its actual three taps. Thus the
two ratios are fixed at \(u,v\) and determine \(e_w,z_w\).
The four actual inputs \(0,u,v,w\) to \(w\) must give
the four scalar primitives through degree three with
discrepancies \(d_w,e_w\) and the \(Ad\) read \(z_w\) for the normalized prefix.
The corresponding five-by-five augmented determinant
is nonzero by the split check below. This also proves
the no-later-dead case, where the clean triple is automatic.

**Fourth-grade paired block.** At \(i_a=9,\ R\ne0\),
the four dead rows after \(i_a\) represent exactly the
four proper shared labels, once each, by §15.3.
For \(f\in F_4^-\), pair \(V=\Delta(Q)\in F_6^+\)
against \(C^jf\), \(0\le j\le3\), of total grade at
most 13. The dead zero-clock block of \(V\) is zero
because it precedes \(i_a\). Separating the four proper
blocks and using the zero total reflected pure pool gives
\[
 (AQ(c))_s f_s+JQ(\lambda) f_{i(\lambda)}=0
\]
at the unique after-\(i_a\) dead row \(s\) at the proper
forward clock \(\lambda\) and its live row \(i(\lambda)\).
Here \(JQ(\lambda)\ne0\) by the pinned length-four test.
If row 17 is dead, this identity shows it cannot share
the clock of either row 19 or row 18. Indeed in the
reflected order its only earlier clocks are \(0,u,v\)
and its own seed vanishes. Exact \(C(2)\) and
\(Y^3=(u+v)Y^2-uvY\) on the earlier inputs make its
\(f=e^--(u+v)d^-\) read zero. At the two possible
live matches this \(f\), normalized by the live seed,
reads \(u^3(u-2v)/12\) and \(v^3(v-2u)/12\), respectively,
both nonzero by the pinned length-two test. This
conditional placement constraint does not use activity.

**Sole later dead row 16.** Keep \(i_a=9\) and \(R\ne0\). Now \(i_b=13\), and rows 19,18,17
are live. The dead reflected clock \(\mu\) must be
one of \(u,v,w\), since otherwise the triple is clean.
If \((AQ(c))_{16}\ne0\), the block identity identifies
the entire \(F_4^-\) read at row 16 with a nonzero
multiple \(k\) of the earlier live read at \(\mu\).
Conjugate \(N\) by the causal equal-clock shear
\(S=I-k e_{16}e_\ell^T\), with \(\ell\) that earlier
site, and transform \(g\) by \(S\) as well.
The eight physical rows \(20,\ldots,13\) now all
have nonzero seeds. Diagonally normalize them to
one; call the resulting primitive \(A_*\) and its reflected
clock matrix \(Y_*\). Clock and word reads are preserved, the copy has
zero \(F_4\) read, and the output at \(r\) is unchanged
apart from the input transformation and normalization.
The two actual \(\mu\) coefficients sum to the
geometric \(\omega_\mu\); write their split as
\(q\omega_\mu,(1-q)\omega_\mu\), earlier first.
Since the copy's cubic vanishes but \(R_\mu\ne0\),
\(q\ne0\). The clean cofactor formula now gives
\(d_\mu=d_\mu^0,\ d_\xi=q d_\xi^0\) for \(\xi\ne\mu\)
if \(\mu=u\), or \(d_\mu=d_\mu^0/q,\ d_\xi=d_\xi^0\)
otherwise. The grade-four \(e/d,z/d\) ratios at the
earlier copies are still affine; the copy reads zero.

Form the row at \(w\) from its four scalar primitives
and define \(F_*(q)=(A_*d)_w-z_w\).
The next actual row, physical 16, has exact scalar
primitives through degree three, so its pools on
\(0,u,v,w\) are cardinal weights integrated to \(\mu\).
Its two individual \(\mu\) taps are determined by
\((A_*d)_{16}=0\) since the earlier \(d_\mu\ne0\) and the
copy cubic is zero. This fixes the actual rows through 16.
For the grade-five profiles \(D_5=A_*Y_*^4\mathbf1-Y_*^5\mathbf1/5\)
and \(A_*Y_*d\), their two paid probes at \(r\) (one or
two letters, in grade six or seven) make their pooled
ratios to the cubic cofactor quadratic. At \(u,v,w\)
their actual ratios are \(f_\xi/d_\xi\), except that at
\(\mu\) the numerator is \(f_\mu+(q^{-1}-1)f_{16}\).
Thus the copy's possible grade-five read is retained.
Interpolate to obtain both reads at the next live row
15, at clock \(x\). On its six actual inputs
\(0,u,v,w,\mu_{\rm copy},x\), five scalar primitives
through degree four and the two \(A_*d,A_*Y_*d\) reads
must hold. Let \(G_*(q)\) be their augmented determinant.
An actual row requires \(F_*=G_*=0\).

Here are the degree guards for the split calculation:
\[
 \begin{array}{c|cccc}
 \mu&F&\deg F\le&G&\deg G\le\\ \hline
 u&F_*&2&G_*&4\\
 v&qF_*&2&q^2G_*&4\\
 w&q^2F_*&2&q^2G_*&4 .
 \end{array}
\]
For \(\mu=u\) the \(v,w,16\) rows and quartic targets
are affine in \(q\), and the advanced cubic targets
have degree at most two. The copy's \(q^{-1}\) in each
grade-five ratio is paid by the factor \(d_x\propto q\);
the \(D_5,A_*Y_*d\) targets have degrees at most two and
three, respectively. Only the two cubic-input matrix
rows have variable coefficients, of degree at most
one. Taking at most one augmented entry gives degree
four. For \(\mu=v,w\) only \(d_\mu\) scales as \(q^{-1}\).
At \(v\) when \(\mu=v\), the quartic has powers \([-1,0]\)
and \(z_v\) powers \([-2,0]\); interpolation gives
\(e_w,z_w\) powers \([0,1],[-1,1]\). When \(\mu=w\)
the \(v\)-data are fixed and \(e_w,z_w\) scale as \(q^{-1}\).
Thus \(F_*\) has ranges \([-1,1]\) and \([-2,0]\)
respectively. The copy row is affine in \(q\) in both
cases and the row-\(x\) \(D_5,A_*Y_*d\) targets have
powers \([0,2],[-1,2]\). The only negative coefficient
entries of the two cubic-input rows lie in the same
physical column, so with the augmented entry at most
two factors \(q^{-1}\) enter a determinant term.
This gives \(G_*\) powers \([-2,2]\).

If instead \((AQ(c))_{16}=0\), the live \(\mu\)-row
has zero \(F_4^-\) read. It cannot be \(u\) (nonzero
cubic) or \(v\) (the preceding \(e^--(u+v)d^-\)
test). At \(w\) it must read \(d_w=e_w=z_w=0\).
The unpaired \(u,v\) data are the same as in the
active case with \(\mu=w\). In that case these three
\(w\)-targets scale as \(t=1/q\), so the inactive
\(Ad\) residual is \(F_*(1/t)|_{t=0}=[q^2]F\).
The same leading-coefficient check therefore excludes
this inactive case as well.

**Exact checks.** The [replay](dirk14-twelve-dead-leading-triple-replay.py)
uses split prime 100279 with the six roots in §15.5.
The clean determinant is counted once for each of
\(30\cdot60=1800\) choices of ordered \(1-a,r\) and
ordered \(u,v,w\); its product is 60978.
It equals \(-\det(V_3)F_*(1)\), where \(V_3\) is
the four-node scalar Vandermonde, so both tests share
the same prefix reconstruction. For the copy there
are three matched roles and two choices for the
next shared clock \(x\), or 3600 per role.
All divisions (including cardinal, cofactor, cubic,
and interpolation factors) and every \(F\)
leading coefficient are units on the split
ordered-root components. The exact degree bounds
let the six distinct nonzero \(q\)-samples recover
the displayed polynomial reductions.
Normalize \(F=q^2+f_1q+f_0\) to monic in the finite
free ordered-root algebra over \(\mathbb Z_{(100279)}\)
and reduce \(G\) in its rank-two quotient to
\(g_0+g_1q\). The multiplication determinant
\(g_0^2-g_0g_1f_1+g_1^2f_0\) is nonzero on every
split component (each role product 95111; combined
25407). The quotient is monic and finite free, so
this conclusion does not require preservation of the
leading degree of \(G\). The determinant is a unit
over \(\mathbb Q\), and no real copy can give a common
root. The test harmlessly includes reflected 1 as the
copy clock although actual after-\(i_a\) dead clocks
in this equality branch are proper. No other position
of the sole late stage, or unpinned mask, is excluded
by the row-16 argument.

### 15.7. No sole late dead stage at the stage-nine equality

Keep \(i_a=9,\ R\ne0\) in the same pinned mask, and suppose
there is just one dead row \(s\) after \(i_b\).
Then \(i_b=13\), and \(s\) is physical 14, 15, 16 or 17
because 18–20 are live. Section 15.6 handles 16.

For \(s=17\), let \(\mu\) be its reflected clock.
The fourth-grade block argument in §15.6 gives
\(\mu\notin\{u,v\}\) and zero reads of
\(f=e^--(u+v)d^-\) at both the dead and live \(\mu\)-sites.
Thus \(u,v\) are unpaired. Their normalized cubics are the
clean \(d_u^0,d_v^0\), and their quartics \(e_u,e_v\) are
fixed by their actual first two nonzero rows. Since
\(T_d(\mu)\ne0\), the affine ratio \(T_f/T_d\) must vanish
at \(\mu\). Its value there is
\[
 \frac{(v-\mu)e_u/d_u^0+(\mu-u)e_v/d_v^0}{v-u}-(u+v),
\]
nonzero by the split check below. No activity assumption is used.

For \(s=14,15\), the first four nonzero live reflected rows
are physical \(19,18,17,16\), at \(u,v,w,x\).
The copy clock \(\mu\) is in \(u,v,w\) by the clean triple.
The inactive-copy argument using \([q^2]F\) applies to this
same first triple without change. In the active case the
same causal shear and normalization give \(F(q)=0\) and the
same cubic cofactor and affine quartic and \(A_*d\) ratios,
including the targets \(e_x,z_x\) at the unpaired row \(x\).
Let \(p_i\) be the cardinal polynomials on \(0,u,v,w\).
Put
\[
 B_i=Jp_i(x)+[X^2]p_i\,d_x+[X^3]p_i\,e_x,\qquad
 H_x=d_x-\sum_i p_i(x)d_i.
\]
Here and below \(i\) in a cardinal sum denotes its clock.
Row \(x\) has exactly five inputs. Its four scalar primitives
give earlier taps \(B_i-a_{xx}p_i(x)\), and the \(A_*d\)
equation fixes \(a_{xx}=(z_x-\sum_i B_i d_i)/H_x\).
The split check makes \(H_x\) a unit in the quadratic
quotient, so the actual row is determined.

For \(f=D_5,A_*Y_*d\), reconstruct the three ratios
\(f_\xi/d_\xi\) at the unpaired labels among \(u,v,w,x\).
Their interpolant \(P_f\) is the quadratic **pooled**
ratio on all five shared clocks by the two paid grade-five
probes of §15.6. Put \(y\) for the remaining shared clock.
The next physical row 15 is of one of two types:
- For \(s=15\), it is the copy, at \(\zeta=\mu\). It has
  \(d_\zeta=e_\zeta=z_\zeta=0\) and the actual grade-five
  target \(f_\zeta=q(d_\mu P_f(\mu)-f_\mu)/(1-q)\)
  from its two output terms.
- For \(s=14\), it is the unpaired live stage at
  \(\zeta=y\), with the cofactor and affine targets and
  \(f_\zeta=d_y P_f(y)\). The dead row 14 is not an input.

In either case the earlier inputs are \(\mathcal B=(0,u,v,w,x)\)
and there is one current diagonal \(a_{\rm curr}\).
For the degree-four cardinal basis \(\ell_i\) on \(\mathcal B\)
put
\[
 \begin{split}
 B_i&=J\ell_i(\zeta)+[X^2]\ell_i\,d_\zeta+
        [X^3]\ell_i\,e_\zeta+[X^4]\ell_i\,(D_5)_\zeta,\\
 H_0&=d_\zeta-\sum_i\ell_i(\zeta)d_i,\qquad
 H_1=\zeta d_\zeta-\sum_i\ell_i(\zeta)i d_i,\\
 Z_0&=\sum_i B_i d_i,\qquad Z_1=\sum_i B_i i d_i .
 \end{split}
\]
The five true scalar primitives force earlier coefficients
\(B_i-a_{\rm curr}\ell_i(\zeta)\), even for the repeated
clock. The two cubic-input conditions now require
\[
       H_0\big((A_*Y_*d)_\zeta-Z_1\big)-H_1(z_\zeta-Z_0)=0.
\]
This is one test on the actual row, without dividing by
a row-15 pivot. Both versions of the residual are excluded.

In the shared [replay](dirk14-twelve-dead-leading-triple-replay.py),
the physical17 affine residual is checked in 1440 roles
(\(30\cdot48\), \(\mu\) proper), product \(11669\).
For the other two, reuse the same quadratic \(F\) and
ordered-root algebra of §15.6. The norms of \(q,1-q\)
in its monic quotient have products \(41223,34020\) in
5400 roles each. With two choices for \(x\), the norms of
\(H_x\) and the two row-15 residuals have products
\(65448,6038,84513\) in 10,800 roles each. All these
norms and the scalar divisions are units on the split
components at 100279. The computations are in the
finite free quotient; no auxiliary leading coefficient
need survive reduction. Thus at \(i_a=9,\ R\ne0\) at
least two late dead stages are necessary. This does
not exclude an earlier \(i_a\).

### 15.8. Fifth-grade cyclicity and early dead rows

Keep the pinned mask with \(i_a=9,\ R\ne0\).
There are at most three late dead stages: the four post-\(i_a\)
proper dead labels are distinct and the first retap needs an
intermediate row. In fact \(F_5^-=\operatorname{span}\{d,Yd,Y^2d\}\),
where \(d=d^-\). This gives at most one late dead stage before the
fourth nonzero live reflected row, and none in the two-late case.
The [prior grade-two and grade-three replay](https://github.com/dzhang314/RKResearch/blob/5c5938d46343c5eec74f8f13bc3ee7509597bf50/ai-generated/research/dirk14-twelve-dead-leading-triple-replay.py) remains pinned; the current replay retains the grade-four check.

**Cyclicity.** Put \(K_j=\operatorname{span}\{Y^\ell d:0\le\ell\le j-3\}\).
The actual pooled \(T_d\) is nonzero at all five shared labels
by \(R\ne0\), including any dead terms, so \(K_6\subset F_6^-\)
has dimension four and injective restriction to the physical
reverse crop through \(i_b\). For \(f\in F_5^-\), the ratio \(T_f/T_d\)
is quadratic by the two word probes of §15.6. For a vector in
\(K_6\) that ratio is its cubic-model polynomial evaluated at
the five distinct labels. Hence \(F_5^-\cap K_6=K_5\).

If \(f_5^-=3\) this proves the claim. Otherwise \(f_6^-=5\)
by the tight even word theorem, and the only possible extra
case is \(f_5^-=4\) with \(F_6^-=K_6+\mathbb Rw\), \(w\in F_5^-\).
Write \(Yw=\tau w+P_3(Y)d\) in that space. At each clock except
\(\tau\) the full physical \(w\)-block is proportional to \(d\).
For a proper forward label write
\[
 B_f(\lambda)=(AQ(c))_{s_\lambda} f_{s_\lambda}
                     +JQ(\lambda) f_{i(\lambda)}.
\]
The grade-four proper block identity gives \(B_d=0\).
Thus \(B_w\) can be nonzero at only one proper label.
But \(\sum_\lambda B_w(\lambda)=V^T w=0\) by the paid
\(6+5\) grades and the same clock-pool calculation.
Consequently \(B_w=0\) at all proper labels.

On the crop, a paired \(w\)-block now lies on the same
physical line as \(d\), since \(JQ(\lambda)\ne0\); an
unpaired block is a single live read. The functional
\(T_d\ne0\) on each line makes the output pool injective
there. Therefore the quadratic ratio \(T_w/T_d\) represents
the entire crop read by a vector of \(K_5\). Subtract it
so the extra \(w\) vanishes on the crop. The restriction
kernel on \(F_6^-\) is then exactly \(\mathbb Rw\).
Both \(Yw,Nw\) remain in \(F_6^-\) and vanish on the crop
because it is an actual causal initial segment in reverse
and the clock is diagonal. Thus \(w^{\mathsf T}\) in forward
coordinates is a simultaneous left eigenvector of \(A,C\)
with zero sum. It annihilates every forward word on
\(\mathbf1\), contradicting the full \(E_{11}^+\) in
[the tight even word theorem](DIRK-EVEN-TIGHT-BORDERS.md#the-opposite-high-grade-spans-are-full-even-for-words),
applicable at real width \(20=8+7+5\) and order fourteen.
This proves \(F_5^-=K_5\), and \(F_4^-=K_4\) follows by
the affine ratio probe inside \(K_5\).

**Early clocks.** Let \(U=\{u,v,w\}\) be the first three
nonzero live reflected clocks and \(P(X)=X\prod_{t\in U}(X-t)\).
The word pure \(\Delta^-(P)=NP(Y)g-(JP)(Y)g=L(Y)d\) has
\(\deg L\le2\). Its normalized live read at \(t\in U\) is
\(-JP(t)\ne0\) by the pinned length-three tuple guard,
so all three live cubics are nonzero. At any later proper
dead copy the cubic is nonzero as well: otherwise
\(B_d=0\) would make the live mate zero and contradict its
nonzero \(T_d\). In particular a late match in \(U\) is active.
At a dead row before the fourth live, all its earlier
seed clocks are in \(\{0\}\cup U\), and its own seed is zero.
Thus \(L\) vanishes at its clock, which cannot belong to
\(U\). There is nevertheless a suffix copy at some \(U\)
clock, hence after the fourth live. For row 17 live this
uses the clean triple. For row 17 dead it uses the
§15.7 affine obstruction whenever \(u,v\) are unpaired;
copies at other clocks do not change those two anchors
or the zero block at the dead row's clock.

If at least two dead rows precede the fourth live, there
are exactly two since one match in \(U\) occurs later.
Their two proper labels \(\eta,\theta\) are outside \(U\),
so the reflected unit belongs to \(U\). The unit and
one proper label in \(U\) are unpaired. Since
\(L(t)\) is proportional to \((t-\eta)(t-\theta)\),
at each of those unpaired labels compare
\(-JP(t)=L(t)\Gamma/(\omega_tP_{\mathcal S}'(t))\).
Canceling \(t-\eta,t-\theta\) makes
\(\omega_tP_U'(t)JP(t)\), \(P_U=\prod_{u\in U}(X-u)\),
equal on the two labels. The exact check excludes this.

If there is one early dead stage at proper \(\eta\notin U\)
and only one initial matched label \(\mu\), put
\(\lambda_t=\omega_tP_{\mathcal S}'(t)\). The quadratic
\(G=\Gamma L\) is fixed by \(G(\eta)=0\) and
\(G(t)=-JP(t)\lambda_t\) on \(U\setminus\{\mu\}\).
Thus the three normalized cubics divided by \(\Gamma\)
are \(1/\lambda_t\) at the two unpaired labels and
\(-JP(\mu)/G(\mu)\) at \(\mu\). The \(u^3/6\)
anchor fixes \(\Gamma\). The check below makes \(G(\mu)\)
a unit; no division is made by a potentially inactive
live cubic at \(\eta\). The actual \(u,v\) rows now fix both
affine ratios \(e/d,z/d\). If the early stage is 17
(before the third live), its zero seed on earlier clocks
\(0,u,v\) forces \(e/d=u+v\) there, against the predicted
value at \(\eta\). If it is 16 (after the third live),
row \(w\) has exactly the four actual inputs \(0,u,v,w\),
and the scalar primitive reconstruction disagrees with
the predicted \(Ad\) read. These exhaust one early stage
since rows 19,18 are live. Thus in the two-late case both
dead stages follow the fourth live. With three late,
an early stage is unique and forces both other dead
stages to match proper labels in \(U\).

The common [replay](dirk14-twelve-dead-leading-triple-replay.py)
checks the two-early comparison in \(30\binom42\cdot2=360\)
roles, product \(11196\). For the one-early test there
are 30 ordered proper \(1-a,1-b\), and 36 ordered \(u,v,w\)
with unit (two choices each for proper \(\mu,\eta\))
or 24 without (three choices for \(\mu\) and one for
\(\eta\)). Each of the 6480-role products for \(G(\mu)\)
and the before-/after-third residuals is nonzero:
\(46017,35705,47277\) at 100279. The scalar/cardinal
denominators and these factors are units on the split
ordered-root components as before.

**Fourth-live boundary.** Grade six
still has an extra direction. For the first four nonzero
live clocks \(U_4\), take the grade-six word pure
\(\Delta^-(X\prod_{t\in U_4}(X-t))\). The proper block
errors have the two paid moments \(V^TC^jf=0\),
\(j=0,1\), so \(W' B_f\), where \(W=Q/X\), fits degree
one on the four proper labels. Any proper label in \(U_4\)
whose dead copy precedes the fifth live has zero dead
read and the exact live read \(-JP_4(t)b_{i(1-t)}\).
Three such copies violate the degree-one fit by the
same \(k=4\) exact guard: 240 roles, product \(84377\).
Here the true eight live weights are scalar cardinal
integrals on the Lobatto set. Therefore if the third
late dead preceded the live reflected unit, that unit
would be the fifth live: at least four nonzero live
rows are already seen by the early-dead bound, and
the reflected zero is not counted. The four seen
labels would all be proper, and all three pairs
would violate the fourth-live fit. Thus the third
late dead follows the live unit strictly. No
grade-six paired-block vanishing is assumed.

### 15.9. The two-late equality is impossible

Assume \(i_a=9,\ R\ne0\) in the same pinned mask with exactly
two late dead stages. By §15.8 both follow the first four
nonzero live reflected rows in reverse. Thus \(u,v,w,x\)
are at physical \(19,18,17,16\), all before either dead
copy. At least one of \(u,v,w\) is matched by the clean
triple condition. The three cases below exhaust the two
distinct proper dead labels. All prefix calculations refer
to these actual live rows, diagonally normalized by their
nonzero seeds; no ordinary rooted order is assumed for
the normalized reflected crop.

**Only one of the first four labels is matched.**
Let \(\mu\in\{u,v,w\}\) be that label, and use normalized
live cubic reads in \(q=T_d(\mu)/(\omega_\mu d_\mu)\).
This is the split variable of §15.6 directly from the
cubic cofactor; no shear of the other late copy is needed.
With \(x\) unpaired, the four cubic reads have the same
\(q\)-dependence as the previous prefix. Thus row \(w\)
gives the same \(F(q)=0\), and the unit \(H_x\) in §15.7
fixes the five actual taps of row \(x\).

By \(F_5^-=K_5\), for each \(f=D_5,A_*Y_*d\) the
individual live \(f/d\) is quadratic, including the active
matched label \(\mu\). Interpolate it from the actual
\(u,v,w\) reads and compare the predicted \(f_x\)
with the reconstructed row \(x\). Both differences are
units in the monic \(F\)-quotient. This excludes a late
copy at the fifth live label when there are just two.

**The fourth label and one of the first three are matched.**
Again the first triple is governed by the same monic
quadratic. Allow \(D=d_x\) to be arbitrary, even zero.
Write \(E(\xi),Z(\xi)\) for the affine \(e/d,Ad/d\)
ratios, and \(K(\xi)\) for the quadratic \(A_*Y_*d/d\)
ratio, read at the initial anchors. On the distinct
earlier nodes \(0,u,v,w\), write \(p_i\) for the cardinal
basis, with \(i\) the input clock. Put
\(P(X)=X(X-u)(X-v)(X-w)\). The quadratic
\(L=(\Delta^-P)/d\) is determined from the true
\(-JP(i)/d_i\) reads at \(u,v,w\).
At \(x\) the only nonzero scalar marked input from \(P\)
is its current diagonal. Therefore that diagonal and the
four earlier taps are
\[
 \begin{split}
 a(D)&=\frac{JP(x)+D L(x)}{P(x)},\\
 \alpha_i(D)&=Jp_i(x)+D\big([X^2]p_i+[X^3]p_i\,E(x)\big)
                                      -p_i(x)a(D).
 \end{split}
\]
They are affine in \(D\). The actual \(Ad,A_*Y_*d\)
conditions require
\[
 \begin{split}
 R_0(D)&=\sum_i\alpha_i(D)d_i+a(D)D-Z(x)D=0,\\
 R_1(D)&=\sum_i(i-x)\alpha_i(D)d_i-(K(x)-xZ(x))D=0.
 \end{split}
\]
The second has no diagonal contribution. Its affine slope
is a checked unit in the same quadratic quotient, fixing
\(D\), and the resulting \(R_0(D)\) is a unit. No division
by \(D\) or by an inactive live read was made.

For each of these two cases the shared replay checks
\(30\cdot60\cdot3\cdot2=10800\) roles in the same
100279 split quotient. The two quadratic-fit residual
products in the first case are \(41841,53176\), and
the affine-pivot and remaining residual products in the
second case are \(29337,62216\). The formal roles even
allow a reflected unit match; the actual dead matches
are proper.

**Both matches are among the first three.**
Let \(\rho\) be the unpaired initial label and
\(\lambda_\xi=\omega_\xi P_{\mathcal S}'(\xi)\). Then
\(D=d_x=(\lambda_\rho/\lambda_x)d_\rho\), since \(x\)
is also unpaired. Set \(t=d_v,\ z=d_w\); both are
nonzero by the pinned hull and cyclicity in §15.8, and
\(d_u=u^3/6\). Construct the actual candidate row \(w\)
from its four scalar primitives as above and let \(S_w\)
be its \(Ad\) residual. Construct row \(x\) by the same
\(a(D),\alpha_i(D)\) model and keep its two residuals
\(R_0,R_1\). These are now three equations in \(t,z\).

The common Laurent support after dividing the residuals
by the respective nonzero cubic \(z,D,D\) is contained in
\[
               \operatorname{span}\{1,t,z,t^{-1},z^{-1},t/z,z/t\}.
\]
To see this without inferring degrees from reduction,
the \(v\)-row taps are affine in \(t\), so \(e_v\) is affine
and \((Ad)_v\) is at most quadratic. Thus \(E\) has just
the terms \(1,t^{-1}\), and \(Z\) has \(1,t,t^{-1}\).
The scalar \(w\)-row taps are in the span of \(1,z,z/t\).
Multiplying them by the cubic inputs and dividing by \(z\)
puts both \(S_w/z\) and the \(w\)-ratio for \(A_*Y_*d\)
in the displayed support. Its \(u,v\) ratios and hence
\(K(x)\) are in that support too. The \(L(x)\) terms
are \(1,t^{-1},z^{-1}\); therefore each row-\(x\) tap is
a constant plus \(D\) times a combination of those terms.
Here \(D\) is a nonzero constant times one of \(1,t,z\).
The earlier input ratios \(d_i/D\) and the normalized
terms in \(R_0/D,R_1/D\) therefore stay in the same
support, including the diagonal in \(R_0/D\).

Multiply each by \(tz\) and homogenize to degree three
in \(T,Z,W\), with \(t=T/W,\ z=Z/W\).
The seven possible terms are
\[
       TZ W,\quad T^2Z,\quad TZ^2,\quad ZW^2,\quad
                    TW^2,\quad T^2W,\quad Z^2W .
\]
They are all mixed: none is a pure power of one
variable. Multiplication of each cubic by the six
degree-two monomials gives 18 columns in the degree-five
space spanned by the 18 mixed monomials
(\(\binom72-3=18\)); a mixed monomial cannot become
pure on multiplication. The shared replay checks that
this square map is invertible in every split component.
Hence its image over the characteristic-zero ordered-root
algebra contains \(T^4W\). At an actual solution all
columns vanish at \((t,z,1)\), while \(T^4W=t^4\ne0\).
This contradicts the actual rows without any division by
an auxiliary leading coefficient.

For each position of \(\rho\) there are
\(30\cdot(4\cdot3)\cdot3\cdot2=2160\) roles: the ordered
proper matched labels, then the unpaired \(\rho,x\)
from the remaining shared labels. The mixed-quintic
determinant products are \(56738,56738,95074\) at
100279. All only-scalar denominator guards are
cardinal, cofactor or nonzero clock factors; the split
unit lift is the same as above. The replay uses exact
modular arithmetic for the square maps.

This excludes the exact two-late \(R\ne0\) equality,
not a smaller \(i_a\). Combining §§15.5–8 and the
intermediate retap, any remaining \(i_a=9\) tableau
in the pinned five-shared mask has exactly three late
dead stages and \(i_b=11\). No unrestricted order-fourteen
stage bound changes.

### 15.10. The remaining nonzero-cubic tail has three active copies

Assume the same \(i_a=9,\ R\ne0\). By §§15.8–9 there are
three late dead stages, and at most one precedes the fourth
nonzero live reflected row. We show none precedes it and
the three corresponding proper labels are active. This
does not exclude the resulting three-late chart or cover
the \(R=0\) branch.

**Typed preimage at a prospective early dead row.**
Its proper clock \(\eta\) is outside \(U=\{u,v,w\}\),
by §15.8. It is either physical 17 before the third live
or physical 16 after it. Normalize the actual live seeds
to one and its actual nonzero cubic to one, by a diagonal
similarity; its seed remains zero. Use \(E,Z,K\) for the
affine \(e/d,A_*d/d\) ratios and quadratic \(A_*Y_*d/d\)
ratio given by cyclicity. They denote polynomials, not
divisions at sites with zero cubic. Put
\(P(X)=X(X-u)(X-v)(X-w)\) and \(L=(\Delta^-P)/d\).
Then \(L(\eta)=0\), \(L(i)=-JP(i)/d_i\) for \(i\in U\).

The earlier seeded nodes are \(0,u,v\) or \(0,u,v,w\),
respectively. Their actual taps \(\alpha_i\) are fixed
by scalar moments \(0,0,1\) or \(0,0,1,E(\eta)\):
with the corresponding cardinal basis \(p_i\), they are
\([X^2]p_i\) or \([X^2]p_i+E(\eta)[X^3]p_i\).
No other dead input is earlier in this row. Cancel its
current diagonal by the same two typed inputs as in §15.9:
\[
                K(\eta)-\eta Z(\eta)
                      = \sum_i \alpha_i(i-\eta)d_i .
\]

If the dead row is 17, the earlier clocks \(0,u,v\)
give \(E(\eta)=u+v\). The actual two anchors have
\(E(u)-(u+v)=(u-2v)/2\) and
\(E(v)-(u+v)=v^3(v-2u)/(12d_v)\), so this fixes \(d_v\).
The ratios defining \(L\) at \(u,v,\eta\) now fix
\(d_w=-JP(w)/L(w)\); the checked divisor is nonzero.
At the actual \(w\)-row, its four seeded taps are fixed by
scalar powers through three. The extra early dead tap
is minus the \(Ad\) residual of these four taps, since
the early stage's cubic is one. Its contribution to
\(A_*Y_*d\) is thus \(-\eta\) times that residual.
This computes \(K(w)\) with its actual fifth input.
The checked typed identity at the early dead row fails.

If the dead row is 16, \(w\) has its four live inputs.
Write \(t=d_v,\ z=d_w\). The anchored \(L\) gives
\(L(w)=A+B/t\), hence \(z=Ct/(At+B)\) with \(C=-JP(w)\).
Here \(t,At+B\) are nonzero at any actual solution.
The \(w\) normalized \(Ad\) residual and the typed
dead-row residual both lie in the Laurent span of
§15.9: the true \(w\)-row and \(K\) have the same
shape, and these seed-zero taps are in the span of
\(1,t^{-1}\). Substitute for \(z\) and multiply by
\(t(At+B)\); a monomial \(t^i z^j\) becomes
\(C^jt^{1+i+j}(At+B)^{1-j}\), so both polynomial
degrees are at most three. Their padded six-by-six
Sylvester determinant is nonzero in every split
component. An actual finite common root would kill
all six shifted rows by evaluation, impossible without
any auxiliary leading-coefficient assumption.

The shared replay checks 2880 roles for each factor:
30 ordered proper \(1-a,1-b\) and \(u,v,w\) ordered
with two possible proper \(\eta\notin U\) if \(U\)
contains the unit (36 triples) or one if not (24).
Products are \(81979,77485,71832\) for the before-third
\(L(w)\) divisor, before-third typed residual, and
after-third determinant. All use the same split prime,
scalar denominator and finite-free lift as above.

**All copies are active.** With all four initial nonzero
live rows contiguous in reverse, the first-four tests in
§15.9 depend only on their matching within the crop, not
on whether the fifth label has another copy. Exactly one
or two matched initial labels are impossible, so all three
late dead copies match labels among those four and the
fifth live is unpaired. The first three live cubics are
nonzero by §15.8. If the fourth live cubic were zero,
\(F_5^-=K_5\) makes all its pure reads through grade five
zero. On its five actual distinct inputs \(0,u,v,w,x\),
the scalar taps are then the degree-four cardinal
integrals to \(x\). The two equations \(A_*d=A_*Y_*d=0\)
determine \(d_v,d_w\) from \(d_u=u^3/6\): their
coefficient pivot is the product of the \(v,w\) taps
and \(w-v\), nonzero by the pinned length-three
integrals. Reconstruct \(w\) from its four scalar
primitives and compare its \(Ad\) read. The residual
is nonzero in all \(7\cdot6\cdot5\cdot4=840\) ordered
Lobatto roles (product \(90187\) at 100279).
Thus the fourth live cubic is nonzero as well.
At each of the three copied labels the proper block
identity with nonzero \(JQ(\lambda)\) now forces
\((AQ(c))_{s_\lambda}\ne0\).

### 15.11. No active copy precedes the fifth nonzero live row

Keep the remaining \(i_a=9,\ R\ne0\) case of §15.10,
with three active proper copies after the fourth nonzero
live reflected row. Suppose the first copy precedes the
fifth nonzero live. Its clock \(\mu\) is among \(u,v,w,x\).

Every copy is later in reverse than its live mate and the
proper labels are distinct. At each pair the actual \(F_5\)
reads are proportional with the cubic ratio by cyclicity
and the proper block identity. Subtract the earlier live
coordinate times this ratio from the copy, conjugate the
primitive by the same causal equal-clock shear, and
transform the seed with it. The three shears commute,
preserve lower triangularity and the clock, and make all
copy seeds nonzero. After diagonal normalization they
make all copy \(F_5\) reads zero. These identities remain
true at the first copy in the actual transformed
chronology, without a model for the reflected tableau.

The first copy's earlier physical inputs are exactly the
five distinct seeded clocks \(0,u,v,w,x\), and its own
diagonal repeats \(\mu\). The exact scalar primitives
through degree four fix the pools on these five labels as
\(b_i^\mu=Jp_i(\mu)\), using their degree-four cardinal
polynomials \(p_i\). Its reads of \(A_*d,A_*Y_*d\) both
vanish, and their typed difference at \(\mu\) removes both
same-clock coefficients. Hence the true row requires
\[
                    \sum_i (i-\mu)b_i^\mu d_i=0.          \tag{22}
\]
All other prefix equations remain those of §15.9.
In particular \(d_u=u^3/6\), \(t=d_v,z=d_w\) are nonzero,
and let \(D=d_x\). Write \(S_w,R_0(D),R_1(D)\) for the
three residuals in that section. Before any relation on
\(D\), \(R_0\) is quadratic and \(R_1\) affine in \(D\).

**First copy at \(x\).** Equation (22) fixes \(z=A+Bt\);
the pivot is \((w-x)b_w^x\ne0\) by the pinned length-three
integral. Write the three polynomials in the new variable
\(t\) as \(F=tS_w\),
\[
          tz\,R_1(D)=q_0-q_1D,\qquad
          tz\,R_0(D)=p_0+p_1D+p_2D^2 .
\]
Here \(F,q_j,p_j\) have degree at most three: the
same Laurent coefficient support as in §15.9 clears by
\(tz\), then the substitution \(z=A+Bt\) preserves total
degree. The exact checks show \(F,q_1\) cannot share a
finite root, hence \(D=q_0/q_1\) at an actual \(t\).
A second check excludes a common root of \(F\) and
\(p_0q_1^2+p_1q_0q_1+p_2q_0^2\). The two padded Sylvester
matrices have sizes six and twelve; a finite common root
would kill every shifted row regardless of leading-degree
drops. Their products over 720 roles are \(15876,17132\).

**First copy at \(u,v\), or \(w\).** Now (22) determines
\(D\) as an affine form in \(t,z\), using the nonzero
\((x-\mu)b_x^\mu\) pivot. Its homogenization \(\overline D\)
omits \(W,T,Z\) respectively, because the corresponding
term at clock \(\mu\) is absent. Retain the mixed cubic
\(tS_w\) and homogenize \(tzR_0(D),tzR_1(D)\) to
quartics. Each quartic has the form
\[
 WTZ\,C_1 +\overline D\,M_3+\overline D^2 M_2,
\]
where \(C_1\) is linear, \(M_3\) a mixed cubic, \(M_2\) a
mixed quadratic (absent for \(R_1\)). Indeed the
\(D\)-independent row-tap terms are affine in \(1,t,z\)
before multiplying by \(tz\). The terms linear in \(D\)
have the Laurent support of §15.9, and its quadratic
coefficient in \(R_0\) comes only from the diagonal
slope in the span of \(1,t^{-1},z^{-1}\).
Thus both quartics are mixed and have zero first
derivatives at the vertex whose coordinate is omitted
by \(\overline D\): the \(WTZ\) term has order at least
two there, and a mixed cubic vanishes there as well.

Multiply the cubic by all 15 degree-four monomials
and the two quartics by all ten degree-three monomials
each. In the 33-dimensional mixed degree-seven space
(\(\binom92-3=33\)), their first derivatives in the
two tangent coordinates at that vertex lie on the
cubic's derivative line. Its first coordinate is a
checked unit. Thus the target is the exact
32-dimensional hyperplane specifying this derivative
relation: dropping the *other* tangent monomial is an
isomorphism, since its coefficient is fixed by the
retained coordinate. This does not lose the monomial
\(T^3Z^2W^2\), whose first derivatives there are zero.

The resulting 32-by-35 projected map has full row
rank on every split component. This gives actual
surjectivity onto the hyperplane over the localized
ordered-root algebra: its cokernel after the projection
is finite over \(\mathbb Z_{(100279)}\) and zero modulo
100279, so is zero. The hyperplane therefore contains
the exhibited monomial in the image of the original
products. An actual solution would make it vanish
at \((t,z,1)\), impossible because \(t,z\ne0\).

The shared replay uses only the four distinct prefix
clocks from the seven nonzero pinned labels. For each
of the four prospective first-copy roles there are
\(6\cdot6\cdot5\cdot4=720\) ordered choices, since the
copy clock is proper. The three projected minor
products are \(33042,30452,34650\) at 100279, and
the scalar/cardinal and tangent-pivot divisions are
checked in the same split algebra. No numerical
ordering of the clocks is used.

Thus every remaining \(R\ne0,\ i_a=9\) tableau has the
three active copies **after** the fifth nonzero live in
reverse: physical rows \(12,13,14\) are the copies
and \(15,\ldots,20\) are live. This is a localization
of the outstanding three-late chart, not its exclusion.
The \(R=0\) branch remains separate.

### 15.12. The nonzero-pool stage-nine equality is impossible

In the pinned \(i_a=9,\ R\ne0\) case of §15.11, all
five nonzero live reflected rows \(u,v,w,x,y\) precede
the three dead copies. Only one of \(u,v,w,x\), say
\(\rho\), is unpaired, as is \(y\). Normalize the actual
six live prefix seeds (including zero) and put
\(t=d_v,\ z=d_w,\ D=d_x\); the first live row gives
\(d_u=u^3/6\). These cubics are nonzero, and with
\(\lambda_\xi=\omega_\xi P_{\mathcal S}'(\xi)\) the
unpaired cofactor gives \(d_y=(\lambda_\rho/\lambda_y)d_\rho\).
We use the actual six-input row \(y\), not a new word grade.

Keep \(S_w=(A_*d)_w-Z(w)z\) and the row \(x\) model of
§15.9, with \(E,Z,K\) its affine, affine and quadratic
ratios. Write \(R_0(D)=g_0+g_1D+g_2D^2\),
\(R_1(D)=q_0-q_1D\). Also write \(J_5=D_5/d\) for the
quadratic anchored at \(u,v,w\). Let \(\ell_i\) be the
degree-four cardinal basis on the five earlier seeded
clocks \(i\in\{0,u,v,w,x\}\). At the actual row \(y\) the
earlier taps are \(B_i-a_{yy}\ell_i(y)\), where
\[
 B_i=J\ell_i(y)+d_y\big([X^2]\ell_i+[X^3]\ell_i E(y)
                                      +[X^4]\ell_i J_5(y)\big).
\]
For \(m_i=(1,i)^T\) the two cubic-input equations say
\[
 a_{yy}\Big(d_y m_y-\sum_i\ell_i(y)d_i m_i\Big)
       =d_y(Z(y),K(y))^T-\sum_i B_i d_i m_i .
\]
Let \(S_y(D)=\sum_j s_jD^j\) be the determinant of these
two columns. For \(\rho\ne x\) both terms linear in \(D\)
are parallel to \(m_x\), so \(n=\deg_D S_y\le1\);
for \(\rho=x\) the bound is three. Pad to those fixed
bounds. The actual prefix must satisfy the polynomial
conditions
\[
 F=tS_w=0,\qquad
 G=t^2z^2(g_0q_1^2+g_1q_0q_1+g_2q_0^2)=0,\qquad
 H=t^iz^j\sum_{\ell=0}^n s_\ell q_0^\ell q_1^{n-\ell}=0 .
\]
The clears \((i,j)\) for \(\rho=u,v,w,x\) are respectively
\((2,2),(1,2),(2,1),(3,3)\). These equations do not
divide by \(q_1\): \(q_0=q_1D\) also implies them when
both vanish.

**Support.** Put \(\mathcal A=\langle1,t,z\rangle\),
\(\mathcal B=\langle1,t^{-1},z^{-1}\rangle\), and
\(\mathcal L=\mathcal A\mathcal B\), as in §15.9.
In particular \(E,J_5,L\in\mathcal B\): the scalar row
\(v\) is affine in \(t\), and the \(w\)-row taps have
terms \(1,z,z/t\). Also \(Z,K\in\mathcal L\).
Then \(g_0,q_0\in\mathcal A\), \(g_1,q_1\in\mathcal L\),
and \(g_2\in\mathcal B\).
Thus \(\deg_z G\le5,\ \deg G\le7\), and \(F=F_0+F_1z+F_2z^2\)
with \(F_0=a t+b t^2,\ F_1=c+d t+e t^2,\ F_2=f+g t\).
Here \(a,b,c,e,f,g\) are checked units.
For \(\rho\ne x\), put \(M=d_y\in\mathcal A\), a single
monomial times a scalar. The two y columns give
\(s_0\in\mathcal A(\mathcal A+M\mathcal L)\) and
\(s_1\in\mathcal A+M\mathcal L\).
Thus the uncleared \(H\) lies in
\(\mathcal A^2\mathcal L+M\mathcal A\mathcal L^2\),
giving the tabulated clears and \(z\)-degree at most five.
For \(\rho=x\) the four \(s_\ell\) lie in
\(\mathcal A^2,\mathcal A\mathcal L,\mathcal L,\mathcal B\);
the uncleared \(H\) lies in
\(\mathcal A^2\mathcal L^3+\mathcal A^3\mathcal B\),
giving \(z\)-degree at most eight. The checked reductions
preserve the stated top \(z\)-degrees.

**Exact boundary factors.** Put \(U=\operatorname{Res}_z(F,G)\)
and \(V=\operatorname{Res}_z(F,H)\) in this paragraph.
We need \(t^3F_2\mid U\) and \(\deg U\le16\).
The common cancellation follows by subtracting the
actual row-x models:
\[
 R_1-(m-x)R_0
 =\sum_i(i-m)\alpha_i(D)d_i-(m-x)a(D)D
                            -(K(x)-mZ(x))D.
\]
When the cubic at \(m\) dominates, its contribution
cancels, bounding \(g_0q_1+g_1q_0\). The uncleared
\(G\) is \(q_1(g_0q_1+g_1q_0)+g_2q_0^2\).

At \(t=0\), the \(F\)-roots have a simple branch
\(z\sim-at/c\), and one tending to \(-c/f\ne0\).
On the small branch the \(v,w\) taps are bounded.
The actual evaluations of \(A_*Y_*d-uA_*d\),
divided by the cubics at \(u,v,w\), are bounded
(the \(w\) read uses \(S_w=0\)); hence \(K(x)-uZ(x)\)
is bounded. The x-tap constants are bounded and
their \(D\)-slopes are \(O(1/t)\). The displayed
difference gives \(q_0-(u-x)g_0=O(t)\) and
\(-q_1-(u-x)g_1=O(1)\). As \(g_0,q_0=O(1)\) and
\(g_1,q_1,g_2=O(1/t)\), the uncleared \(G\) is
\(O(1/t)\). Its \(t^2z^2\) factor makes it
\(O(t^3)\). The other branch and \(F_2^5\) have no
pole at zero, proving \(t^3\mid U\).

At \(t=\infty\), one simple \(F\)-branch has
\(z\to-b/e\ne0\), with other root \(O(t)\).
On the finite branch the \(w\) taps are bounded,
and the \(v\) taps grow at most linearly in \(t\).
The corresponding typed \(A_*Y_*d-vA_*d\) reads
divided by the cubics are bounded, hence so is
\(K(x)-vZ(x)\). The x-tap constants and slopes
are bounded. Now \(q_0-(v-x)g_0\) and
\(-q_1-(v-x)g_1\) are \(O(1)\), with
\(g_0,g_1,q_0,q_1=O(t)\), \(g_2=O(1)\).
The uncleared \(G\) is \(O(t^2)\). After clearing,
the finite branch has degree bound four; the other
has bound seven by total degree. Including \(F_2^5\)
gives the resultant degree bound \(5+4+7=16\).

At \(\tau=-f/g\ne0\), the coefficient \(F_2(t)/t\)
is precisely the slope of the \(w\)-diagonal in
\(z\), the only \(z^2\) term of \(S_w\).
Thus at \(t=\tau\) that diagonal stays bounded
as \(z\to\infty\). Other \(w\) taps are affine in
\(z\), with fixed earlier cubics, so \(K(w)\) is
bounded and \(K(x)-wZ(x)\) is bounded. The x-tap
constants and slopes are bounded too. The same
dominant-term cancellation gives uncleared \(G=O(z^2)\)
and hence \(G=O(z^4)\). Both nominal top \(z\)
degrees drop at \(\tau\), so the padded Sylvester
determinant vanishes there. This proves \(F_2\mid U\).

These are characteristic-zero calculations on every
ordered-root component (the simple \(F\)-roots at
zero and infinity give the indicated formal expansions).
The localized finite free algebra injects into its
characteristic-zero scalar extension; the exact
vanishing coefficients and the divisibility by
\(t^3\) and the linear \(F_2\) therefore hold in it.
Here \(F_2(0)\) and its leading coefficient are
units, so the exact division commutes with reduction.

#### Padded one-ghost quotient

For two binary forms with fixed positive pads \(m,n\), the padded Sylvester matrix evaluates degree-\((m+n-1)\) forms in its rows. Any common projective point in a specialization gives an evaluation null, including at infinity. Two distinct common projective points give independent nulls: take the \((m+n-1)\)-st powers of linear forms vanishing at one point but not the other. Hence the resultant has order at least two at a parameter with both points, by rank defect two modulo the local uniformizer. This needs neither primitive specialization nor a nonzero leading coefficient. If a squarefree parameter factor represents one such ghost on each of its roots, dividing by that factor retains every distinct common point on the same fibres. Other removed factors must be units on those fibres.

**Exact lift.** At \(F_2=0\), the common point at infinity and any actual finite \(z\) are distinct, so the lemma retains that parameter in \(N=U/(t^3F_2)\); \(t\) is nonzero there. Thus \(\operatorname{Res}_z(F,H)\) must vanish at a root of \(N\) even on the \(F_2=0\) fibre. The exact quotient norm excludes it without a separate finite pivot. In clients that already check \(F_2\) is a unit in the monic quotient, that unit alone also excludes a retained boundary root.

The replay checks degree 12 for \(N\) with unit leading coefficient and the norm of \(V\) in its monic quotient. It computes the fixed padded \(z\)-resultants by exact quadratic pseudo-reduction and the rank-two norm, removing the extra leading-coefficient powers as a polynomial identity before specialization. The norm does not require a surviving top degree of \(V\). All tests are at 100279 in the same split algebra. The 1440 roles per unpaired position \(\rho\) (30 ordered proper \(1-a,1-b\), three ordered proper matches, and two unpaired-clock orders) give the following products:
\[
\begin{array}{c|rr}
 \rho & \text{leading} & \text{quotient norm}\\
 u&32299&58818\\
 v&41731&94371\\
 w&78682&35692\\
 x&91677&9717
\end{array}
\]
The [original replay](https://github.com/dzhang314/RKResearch/blob/be754c74ef50803ffce70e65f8e7346b55ab56ed/ai-generated/research/dirk14-twelve-dead-leading-triple-replay.py) preserves the additional finite-pivot and residual receipts, in default and `--six-shared-cyclic` modes. The latter still checks its independent \(F_2\)-unit product 52935; neither mode now requires those extra finite probes.
Thus a pinned \(i_a=9\) tableau in the fully five-shared
dead-origin mask must have \(R=0\). Its exact three-late
case remains open here, as do earlier first live rows.

### 15.13. Three distinct cubic axes in the zero-pool equality

Assume the pinned \(i_a=9,\ R=0\) equality, now necessarily
with three later dead rows, \(i_b=11\), and unique intermediate
retap at row 10. Here require that the three later dead labels
are distinct and that each paired label has a nonzero reflected
cubic on at least one of its two suffix sites. This is a cubic
condition, not forward activity \((AQ(c))_s\ne0\).
The chart has no spare slot. Its third cubic axis can be
only physical 17 or 16, and only 17 in the rank-three
fourth-grade crop. Other \(R=0\) charts are not considered.

**Geometric probes.** In each pair keep the earlier nonzero
cubic at its physical site and clear the later one by the
causal equal-clock shear of §15.5, transforming seed and
primitive together. The retained cubic axis has zero
raw output by \(R=0\); if just one cubic was nonzero its
raw output was already zero. The other site is the geometric
slot, with nonzero seed from its nonzero scalar output pool.
Normalize the geometric seeds to one, allowing cube axes
with seed zero. There are seven geometric slots \(0,r,\mathcal S\)
and three distinct cubic axes. Use \(A_*,C,d,\beta\) and
\(\mathfrak w=\beta^T A_*-(\beta\odot(r-c))^T\)
as in §15.5. The three actual cubic words \(A_*C^jd\),
\(j=0,1,2\), are paid through grade six and show
\(\mathfrak w=0\) at the three axes. The scalar probes
then give the same geometric \(\mathfrak w_\xi=\kappa/H'(\xi)\).
The five geometric \(F_4\) probes of §15.5 make their reads
zero, using the same nonzero five-node matrix and \(\kappa\).
For \(F_5\) the three probes are \(\beta,\beta C,\mathfrak w\),
also unchanged.

The first axis is physical 19 by its first nonzero-stage
cubic. If 18 were geometric, its exact scalar degree-two
primitive on \(X(X-v)\) would force
\(a_{18,19}u(u-v)=-v^3/6\ne0\), at the distinct
reflected clocks \(u,v\). The only earlier nonzero
cubic is at 19, contradicting the clean \(A_*d\) read at 18.
So 18 is the second axis.

**Global rank on the actual geometry.** By tight even word
order \(f_6^-=5\), and strict growth gives \(f_5^-\le4\).
The three global pures \(d^-,Yd^-,Y^2d^-\) are independent
on the crop, with no geometric reads, since the cubic axes
have distinct clocks. Thus the geometric restriction of
the global \(F_5^-\) has rank at most one, not the dimension
two allowed by the three local probes alone.

If the first two nonzero geometric rows \(w,x\) preceded
axis three, the initial inputs at \(w\) would be exactly
\(0,u,v,w\). The pinned length-two hull forces \(w\ne u,v\).
Its exact degree-three cardinal row and zero \(A_*d\) give
\(d_v=-a_{w,u}d_u/a_{w,v}\), \(d_u=u^3/6\). At \(x\) use
the same basis \(p_i\) on \(0,u,v,w\), so the earlier taps
are \(Jp_i(x)-a_{xx}p_i(x)\). The zero cubic input read
fixes the diagonal from \(\sum_i p_i(x)d_i\ne0\).
The physical \(x\)-slot may repeat \(u\) or \(v\).
These two reconstructed rows have a nonzero determinant of
their \(A_*Cd,D_5\) reads. The shared replay checks its
pivots and the determinant for \(7\cdot6\cdot5\cdot6=1260\)
ordered \(u,v,w,x\) roles, product \(63891\) at 100279.
It allows \(x=u,v\) as actual repeated clock roles, with
the same split ordered-root lift. This contradicts the
global geometric rank bound. Axis three therefore precedes
the second geometric row, so it is physical 17 or 16.

If cropped \(F_4\) is the full three-axis space, each
axis column \(A_*e_j\) restricted to the geometry is
a genuine global \(F_5^-\) read: take its pure preimage
on the crop and use the actual causal advance. Thus the
three columns on geometry have rank at most one.
If the first geometric row preceded axis three, its nonzero
taps to the first two axes and zero tap to axis three
would force the entire third column zero on geometry.
One can delete that input in the first three geometric
rows and use the original seven-on-six two-axis preimage
contradiction of §15.5 (same scalar and grade-five probes).
Thus in rank three the third axis is physical 17.
Otherwise cropped \(F_4\) is the cyclic plane. If axis
three is physical 16, the first geometric row at 17 has
\((A_*Cd)_w=(u-v)a_{w,u}d_u\ne0\).
Together with the three independent pure cubic vectors
this gives cropped \(F_5\) rank four. The global bound
makes that restriction injective, so there is no hidden
\(F_4^-\) direction outside the crop and the global
\(F_4^-\) is cyclic as well.

**Crossing back to physical row 10.** In original unsheared
coordinates, pair \(V=\Delta^+(Q)\) with \(C^j f\),
\(f\in F_4^-\), \(0\le j\le3\), of total grade at most 13.
All five shared block errors
\[
   JQ(\lambda) f_{i(\lambda)}
       +\sum_{\substack{j>i_a,\ b_j=0\\c_j=\lambda}}
                           (AQ(c))_j f_j
\]
are on the cofactor line by the zero total pure pools.
This includes the clock-zero block. At least one shared
label has neither a late copy nor the intermediate
row 10; its live read is the unchanged one-site geometric
zero. Thus all five block errors vanish. If row 10
has an unpaired label, its live mate is also geometric
and the retap coefficient \((AQ(c))_{10}\ne0\) by (21).
Therefore its full actual reflected \(F_4^-\) read
vanishes. These are necessary conditions, not a
closure of the remaining no-spare chart.

### 15.14. A shared crossing excludes the no- and one-spare tails

Keep the pinned \(i_a=9,\ R=0\) equality with three late
dead stages and unique intermediate retap row 10. We exclude
both three and two distinct cubic-active shared labels,
respectively the no- and one-spare cases. A label is
cubic-active if some suffix cubic read in its block is
nonzero, not if its forward \(AQ(c)\) tap is active.
Section 15.15 treats the remaining one-active-label case with two spares.

**Causal normal form.** At each clock, keep the earliest
nonzero cubic coordinate as its axis and shear all later
cubic reads to zero at that clock. The axis output coefficient
is zero by the cancelled actual \(R=0\) pool. Now take the
last nonzero raw output coefficient at this clock and add
the earlier output-bearing coordinates to its row with their
output ratio. Under inverse transformation of the output
row this consolidates the whole geometric output there.
The shear is causal, does not use the cubic axis, and
transforms the seed as well. Its resulting geometric seed
is nonzero since the scalar pool is nonzero. Thus after
scaling the geometric seeds to one, the three extra
physical sites are the cubic axes and any spare, all of
zero raw output, with arbitrary spare seed \(\gamma\).
The axis and spare physical order is unchanged.
The definitions \(\beta,H,U_\xi,\mathfrak w,\kappa\) of
§§15.5 and 15.13 apply. The paid \(A_*C^j d\) probes
for \(j=0,\ldots,k-1\), \(k=2,3\) active axes, kill
\(\mathfrak w\) on all of them by Vandermonde.
For one spare at \(\tau\) the scalar probes give
\(\mathfrak w_\xi=\kappa/H'(\xi)
-\gamma\mathfrak w_s\mathbf1_{\xi=\tau}\)
on geometric slots, as before.

**Actual forward-reflected crossing.** For each pure
\(f\in F_4^-\) or \(F_5^-\), let \(f^\circ=f-P(Y)d^-\)
in *original physical coordinates*, where the clock
polynomial \(P\) has degree at most \(k-1\) and kills
the transformed cubic-axis reads. Thus \(f^\circ\)
is still paid at the same grade, and its transformed
geometric and spare reads are those of \(f\).
All forward pairings below are with the adjusted
actual column \(f^\circ\), not the unadjusted \(f\).
Write its transformed geometric read \(F_\xi\),
and, for one spare, \(\delta=F_s-\gamma F_\tau\).

At a forward shared clock \(\lambda\ne\lambda_*=c_{10}\)
the raw block of \(V^Tf^\circ\) is the covector
\(\ell_\lambda\) on the suffix sites with coefficients
\((AQ(c))_j\). This is because the total reflected
pure pool is zero and the earlier dead rows have
\(AQ(c)=0\); on the live row \(AQ(c)=JQ(\lambda)\)
since \(V\) is dead-supported. For \(d^-\) itself
the five block errors vanish by the five actual
pairings \(V^TC^j d^-\), \(0\le j\le4\), of grades
at most \(6+3+4=13\). Hence in the transformed
coordinates \(\ell_\lambda'\) has zero coefficient
on the cube axis. Its action on the transformed
seed is still \(JQ(\lambda)b_{i(\lambda)}\), since
the raw suffix seed was nonzero only at the live
site. Subtracting \(F_{1-\lambda}\) times that seed
therefore gives the block formula
\[
 \ell_\lambda(f^\circ)=JQ(\lambda)b_{i(\lambda)}F_{1-\lambda}
                    +\ell_s'\delta\,\mathbf1_{\lambda=1-\tau}.
\]
Omit the spare term in the no-spare case. This
covector calculation holds for both live/dead
orientations and does not identify any individual
dead tap with its pool. It includes clock zero.
The \(\lambda_*\) block can contain row 10 and is
removed by the paid tests
\(V^T(C-\lambda_*I)C^j f^\circ\), \(j=0,1\).

Write \(\xi=1-\lambda\) and
\(M_\xi=H'(\xi)b_{i(\lambda)}JQ(\lambda)(\lambda-\lambda_*)\).
The two new tests and the old \(\beta,\beta C,\mathfrak w\)
give the common five-by-five matrix, in the unknown
reads \(F_\xi/H'(\xi)\), with transposed rows
\[
                   [U_\xi,\ \xi U_\xi,\ 1,\ M_\xi,\ \lambda M_\xi].
\]
Its determinant is a unit. With one spare the right
side is the single \(\delta\) times the signed coefficient
vector with entries \(0,0,-\mathfrak w_s/\kappa,
-(\lambda_s-\lambda_*)\ell_s',
-\lambda_s(\lambda_s-\lambda_*)\ell_s'\), where
\(\lambda_s=1-\tau\). At \(\lambda_s=\lambda_*\), set
the masked spare contribution to zero; no unmasked
coefficient at that clock is needed. Thus with no spare all geometric
\(F_5\) reads are zero, and with one spare the geometric
and spare \(F_5\) reads together lie on one line.

**No spare.** The first two cubes are 19 and 18 as
in §15.13. If the first nonzero geometric \(w\)
precedes the third axis, \(Ad=AYd=0\) forces both
cube taps zero, and scalar powers one and two
would require both \(w/2,w/3\) for its diagonal.
If the third axis is earlier but seed-zero, the
only seeded clocks through \(w\) are \(0,u,v,w\);
the degree-four hull gives an exact primitive with
zero input and nonzero pinned integral. If \(w=u,v\)
use the degree-three hull instead. If the third
axis is seeded, a repeated \(w\) is similarly
impossible by the degree-four hull on zero and
the three axis clocks. Otherwise the first geometry
has five distinct seeded inputs. Cropped \(F_4\)
cannot fill the three axes: every axis column
would have zero geometric read from \(F_5\), giving
the same diagonal contradiction at \(w\). Thus it
is the cyclic plane. The true degree-four scalar
cardinal row at \(w\) and its zero \(Ad,AYd\) reads
fix the second/third cubics. Their actual third-axis
\(Ad\) check is exactly the fourth-live zero-cubic
test in §15.10 (840 roles, 90187), a contradiction.

**One spare.** For \(f\in F_4^-\), the five old
\(\mathfrak w,\mathfrak w C,\beta,\beta C,\beta C^2\)
probes make \(F_\xi/H'(\xi)\) proportional to the
single response \(G_\tau\) to the right side
\((1,\tau,0,0,0)\). The forward mark
\((C-\lambda_*I)(C-\lambda_s I)\) in the crossing
also removes the spare term. Its scalar value on
\(G_\tau\) is a checked unit; all geometric \(F_4\)
reads therefore vanish.

Call the spare measured if \(\mathfrak w_s\) or
\((\lambda_s-\lambda_*)\ell'_s\) is nonzero.
If unmeasured, the common five-by-five system
kills every geometric \(F_5\) read. At the first
geometric row, \(Ad=AYd=0\) kill the taps to any
earlier cube axes (there are at most two).
The only other seeded inputs are zero, a possible
spare clock, and the current clock. Their degree
at most three hull has nonzero pinned integral
to the current clock, contradicting exactness.
Thus the spare is measured. Since its geometric
\(F_4\) reads are zero, the common system then
forces its own \(F_4\) read to be zero as well.

Physical 19 is the first cube. If 18 were not
the other cube axis, it would be a clean geometric
or spare row with nonzero seed (there is no earlier
site at its distinct clock to alter its original
nonzero live seed). Its \(X(X-v)\) primitive and
zero \(Ad\) give the same contradiction as §15.13.
The spare must now precede the second nonzero
geometric row: otherwise the actual two-geometric
\(F_5\) determinant of §15.13 contradicts the
one-dimensional geometric restriction.
If the spare seed were zero, its exact scalar
moments through degree three would force all
prior taps to vanish: there are only zero, the
two seeded axes, and possibly the first
geometric clock, distinct by the length-two
hull test. With its own cubic and seed zero,
it would have zero \(D_5,A_*Cd\) reads. Then
their \(\delta=0\) would make their geometric
reads zero too. But the first geo's exact scalar
cardinal row (ignoring the seed-zero, cubic-zero
spare if present) and zero \(Ad\) give
\(A_*Cd=(u-v)a_{w,u}d_u\ne0\) there.
Thus the spare seed is nonzero; normalize it to one.

The first two nonaxis, nonzero-clock rows \(p,q\)
are now seeded and \(F_4\)-clean; the first is distinct
from \(u,v\) by the pinned length-two hull. Normalize the nonzero seeds of axes 19 and 18
to one before applying the pinned cardinal calculation. If their clocks
are distinct, the same two-geometric determinant
calculation of §15.13 applies to these actual
two rows, including the spare, contradicting
the one-dimensional read space from the common
system. If they have the same clock, one is the
spare and one its geometric mate. Their scalar
pools on \(0,u,v,p\) are identical, by the four
primitive equations, and their \(A_*Cd\) reads
are identical and nonzero (both current cubic
inputs are zero). This gives \(\delta(A_*Cd)=0\),
again contradicting its geometric nonzero read.

The shared replay checks the no-spare matrix in
150 roles, product 53679, and the extra Cartesian
mask on \(G_\tau\) in 750 roles, product 33248,
at 100279. In both checks all 30 ordered
\(1-a,1-b\) and five row-10 labels are covered;
the second also covers all five spare labels,
including clock zero in forward coordinates.
The usual split finite-free determinant use
applies. No prior no-spare placement restriction
or assumed ordinary adjoint order is needed.

### 15.15. The sole cubic axis excludes the two-spare tail

Keep the same pinned \(m=e=5\) dead-origin mask and
\(i_a=9,\ R=0\), so there are exactly three late dead
rows and just one intervening row, physical row 10.
There is always a cubic axis at physical 19. It
remains to treat exactly one active cubic label:
the causal normalization of §15.14 then leaves two
zero-output spares. We show that their apparent
two-dimensional freedom forces a locally incompatible
affine grade-five model.

**The two-spare crossing.** Use the geometric slots,
weights and actual covectors of §15.14, now with spare
labels \(\tau_1,\tau_2\), seeds \(\gamma_s\), and
\(\delta_s(f)=F_s-\gamma_s F_{\tau_s}\). The single paid \(A_*d\) test suffices to kill
\(\mathfrak w\) on the axis. The formulas of §15.14
then hold with the sum of the two spare terms; in
particular the same five-by-five \(F_5\) system determines
all off-axis reads from the two \(\delta_s\). As there,
each crossing is with the adjusted **actual**
\(f^\circ\) obtained by subtracting its axis multiple
of \(d^-\) before pairing. On the crop put
\(Z=A_*e_1\), \(E=D_4\), with \(e_1\) the sole axis,
normalized to seed one. Causality identifies \(Z\)
with the crop of the actual grade-four \(Nd^-/d_1\)
in the transformed coordinates. In the crop
\(D_{j+1}=A_* C^jg_*-C^{j+1}g_*/(j+1)\), with
\(D_1=D_2=0\). The geometric \(F_4\) read \(F_\xi/H'(\xi)\) is
\[
             -\sum_{s=1}^2
                    \frac{\mathfrak w_s}{\kappa}\delta_s(f)G_{\tau_s}(\xi).
\]
Here \(G_\tau\) is the old response to \((1,\tau,0,0,0)\).
Write \(\lambda_s=1-\tau_s\) and use the forward mark
\(\lambda_*=c_{10}\). For a clock polynomial \(P\)
annihilating both spare labels and the mark, the
crossing \(V^TP(C)f^\circ=0\) tests the geometric
read against the row with entries
\[
         H'(\xi)b_{i(\lambda)}JQ(\lambda)P(\lambda),
                    \qquad \lambda=1-\xi .
\]
Its word cost is \(6+4+\deg P\le13\).

If the two spare clocks agree, the old one-label
test of §15.14 on \(G_{\tau_1}\) kills the geometric
\(F_4\) read. If they differ and the mark equals one
of them in forward coordinates, use
\((C-\lambda_1 I)(C-\lambda_2 I)\) and its product
with \(C\); their two-by-two response is invertible.
Otherwise the degree-three mask with all three
factors has nonzero response on **each** \(G_{\tau_s}\).
In this last case the geometric \(F_4\) image is
contained in one line; if nonzero, its two coefficients
on the independent \(G_{\tau_s}\) are both nonzero.

**The zero geometric image is impossible.** At the
first nonorigin geometric row the zero \(Z\) read
kills the sole axis tap. The exact scalar primitives
through degree three there require at least two
different earlier seeded spare clocks, also different
from that row's clock: otherwise the hull on zero,
the current clock and at most one more clock has
degree at most three and nonzero pinned integral.
Thus both spares must be seeded at the actual reflected
slots 2 and 3 (physical 18 and 17), with distinct clocks.
Each has some nonzero \(F_4\) read. Indeed, if its
\(Z\) read is zero, the only other seeded input clocks
are zero, the current clock and at most the preceding
spare's clock; the same hull forces its \(E\) read
nonzero. The two equations \(\mathfrak w f=\mathfrak w C f=0\)
with zero geometric image isolate the distinct spare
clocks, so both \(\mathfrak w_s=0\). Similarly the two
marked crossings of §15.14 force both masked
\((\lambda_s-\lambda_*)\ell_s'=0\). Use \(Z\) or \(E\)
at the particular spare; the nonzero test need not
be the same pure at both. Now the common \(F_5\)
system gives zero geometric \(F_5\) image. The
first nonorigin geometry would integrate exactly
through degree four with only zero, the two spare
clocks and its current clock as marked inputs, since
its axis tap is zero. The pinned hull contradiction
also holds at this degree.

Hence the spare clocks are distinct and not the
mark. Both \(\mathfrak w_s\) are nonzero, since a
nonzero geometric \(F_4\) read has two nonzero
coefficients. The formula for \(G_{\tau_s}\) is now
injective on the pair \((\delta_1,\delta_2)\), with
image on the one line. Consequently the entire
off-axis \(F_4\) read has rank one. Physical 18,
of clock \(v\ne u\) where \(u\) is the axis clock,
has a nonzero seed: it is live and no earlier row
has that clock, so the same-clock similarities did
not change its seed before scaling. With seed one
there, the exact degree-two primitive of \(X(X-v)\)
gives \(Z_v=-v^3/(6u(u-v))\ne0\).
The actual cubic hull on \(0,u,v\) gives
\[
      E=\alpha Z\quad\hbox{off the axis},\qquad
                    \alpha=u(u-v)(2u-v)/2\ne0 .
\]
Now both \(\delta_s(Z)\ne0\). The typed spare pairs
of the two members \(Z,CZ\) of \(F_5^-\) are independent:
the latter multiplies each component by \(\tau_s\).
The common \(F_5\) system therefore makes every
off-axis \(F_5\) read an affine-in-clock multiple of
\(Z\). In particular this holds for both \(D_5\)
and \(A_*Z\). No assumed ordinary adjoint order
or grade-six model rank is used.

**The first three off-axis rows are actual seeded
inputs.** They are physical 18, 17 and 16, in that
reflected order. All three clocks are nonzero:
the unique reflected zero is physical 20, since
there is no dead original unit and all live clocks
are distinct. Normalize each nonzero seed to one.
Write their clocks \(v,w,x\). If the second row
has zero seed it is a spare; the scalar moments
through degree two then force its taps on the
three earlier seeded slots \(0,u,v\) to vanish.
This gives \(\delta_s(Z)=Z_s=0\), impossible.
If \(w=v\), the same three moments uniquely fix
the pools on \(0,u,v\), identically at both rows.
Their individual taps on axis \(u\) are equal
as \(u\ne v\); one row is the other one's spare.
Their \(Z\) reads are equal and again \(\delta_s(Z)=0\).
Thus \(w\ne v\), though \(w=u\) is allowed.

If the third row has zero seed, it is a spare with
\(Z_x=\delta_s(Z)\ne0\). Among the predecessor
slots \(0,u,v,w\), if there are at most three
distinct clocks the first three scalar equations
kill all pools and \(E_x=0\), contradicting
\(E_x=\alpha Z_x\). Otherwise their four marked
moments are \(0,0,0,\alpha Z_x\). For
\(P_4=X(X-u)(X-v)(X-w)\) the axis tap is
\(\alpha Z_x/P'_4(u)\) by interpolation of the
degree-three coefficient, while it is \(Z_x\)
by definition. This would give \(w=v/2\),
contrary to the pinned integral of \(X(X-v)(X-w)\)
at \(v\). Thus the third seed is also nonzero.

**Typed scalar solve and one actual fifth read.**
The row at \(v\) is the scalar degree-two cardinal
row on its three actual inputs \(0,u,v\). The row at
\(w\) is fixed by the degree-zero through degree-three
scalar equations on the four physical inputs \(0,u,v,w\),
subtracting \(\alpha\) in the axis column of the cubic
equation to enforce \(E_w=\alpha Z_w\). The four-by-four
matrix is a checked unit also for \(w=u\), when the
axis and the equal-clock nonaxis column must remain
separate. If \(x=v\) or \(w\), pool its current column
with its earlier **nonaxis** mate. Its first four
scalar equations give the same typed row as that mate
on these four types (pad the row at \(v\) by zero).
The axis tap is equal, including when a nonaxis mate has
axis clock \(u\); one member of the pair is a spare and
the other geometry. This contradicts \(\delta_s(Z)\ne0\).

Otherwise interpolate affine functions \(L,T\) from the
actual \(D_5/Z\) and \(A_*Z/Z\) at \(v,w\); both denominators
are nonzero. At \(x\) use the five scalar equations on
the actual five physical inputs \(0,u,v,w,x\), subtracting
\(\alpha\) and \(L(x)\) in the axis column of degrees
three and four, respectively. This system has a unique
solution \(\rho\) by the split check, including if \(x=u\).
The remaining paid equation is
\[
               \rho\cdot(0,u/2,Z_v,Z_w,Z_x)-T(x)Z_x=0,
                                      \qquad Z_x=\rho_1 .
\]
The \(Z_x\) in the final component multiplies the
**current diagonal** \(\rho_4\) (index inputs from zero).
The replay checks the actual residual after solving the
five scalar equations; it is not a linear augmentation
with the current read omitted. This residual is a unit
for all 1260 roles, a contradiction.

The [shared replay](dirk14-twelve-dead-leading-triple-replay.py)
uses 100279. The mask tests have \(30\binom52\cdot2=600\)
coincident-mark roles (determinant product 63322) and
\(30\binom52\cdot3=900\) outside-mark roles (separate
response products 62512 and 45562). The three-row residual covers
\(7\cdot6\cdot6\cdot5=1260\) ordered assignments in the
seven nonzero pinned labels (reflected unit included);
210 each have \(w=u\) or \(x=u\), the other 840 have
four distinct labels. It tests every solving denominator;
the degree-four scalar determinant and final residual
products are 53973 and 27711. Over the localized integers the
monic full ordered-root algebra of \(D/429\) is finite
free; at this prime its reduction splits on all ordered
proper-root tuples. Endpoints and intended equalities
are fixed in each choice of roles, not roots identified
by reduction. Every denominator and residual here
is thus a unit, by its multiplication determinant on
the corresponding algebra, and survives specialization
at any ordered real tuple.

Together §§15.12, 15.14 and this two-spare proof
exclude every \(i_a=9\) equality in the pinned
\(m=e=5\) dead-origin mask: \(R\ne0\) was already
excluded, and for \(R=0\) §15.5 and the mandatory
retap force three late rows, with one, two or three
distinct cubic axes. Thus the first live row
is by stage eight in this mask. This does not
exclude any other number of shared labels or
strengthen the unrestricted stage-count interval.

### 15.16. Two distinct active intermediate marks are necessary in a zero-pool three-late tail

Keep the real width-twenty order-fourteen, twelve-dead,
pinned \(m=e=5\) mask with dead literal origin. If \(R=0\)
and exactly three dead rows follow \(i_b\), then the open
interval \(i_a<j<i_b\) contains at least two distinct
numerical clocks of **active** rows, meaning \((AQ(c))_j\ne0\).
In particular at \(i_a=8\), the three-late option requires
\(c_9\ne c_{10}\) and both \(a_{9,8},a_{10,8}\ne0\).

To see this, the six live rows after \(i_b\) and the three
late dead rows give \(i_b=11\). In the intermediate interval
the actual input is \((AQ(c))_j=a_{j i_a}Q(a)\): all dead
clocks are roots of \(Q\), and \(i_a\) is the sole preceding
live site. The retap (21) ensures at least one active
intermediate; it tests a sum of actual two-tap products.
Suppose all active intermediates share the same forward
clock \(\lambda_*\) (possibly zero).
As in §§15.1–2 all earlier dead sites have \(AQ(c)=0\),
since \(Q\) vanishes on every shared label and no live
input has yet occurred. The reflected pure pools on the
five shared labels are zero. The raw shared block paired
against \(V=\Delta^+(Q)\) is therefore
\[
 JQ(\lambda) f_{i(\lambda)}
  +\sum_{\substack{j>i_a,\ b_j=0\\c_j=\lambda}}
       (AQ(c))_j f_j ,
\]
with the adjusted actual column when the cubic axes are
removed. The subtraction of the scalar primitive used
the zero complete clock pool; the only intermediate
coefficient left is its actual \((AQ(c))_j\). Thus an
inactive intermediate contributes zero regardless of its
reflected reads, with no seed or crop-slot assumption.
For \(\lambda\ne\lambda_*\), every nonzero dead summand
lies in the suffix after \(i_b\); for \(\lambda=\lambda_*\),
the mark kills the entire block, including any suffix
copy. No individual tap is replaced by a pool. The five
pairings on \(C^jd^-\) still isolate the
cubic block errors before this masking. Thus the raw
suffix covectors, their causal shears, the \(\beta,\mathfrak w\)
probes, the marked \(F_4^-\) probes, and the common five-by-five
\(F_5^-\) system of §§15.14–15.15 are unchanged. Their word
costs and their exact replay refer to \(\lambda_*\) only
as one of five numerical labels, not as a physical stage.

The actual crop is still \(20,\ldots,11\), with the same
seven geometric slots and three other physical slots.
The first two nonzero-clock reflected seed rows are still
19 and 18 by the [general leading seed-clock lemma](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#1-a-general-leading-two-seed-clock-lemma). The
no-, one-, and two-spare contradictions depend only on
this crop and the quoted crossings. In particular the
fourth-zero-cubic receipt used in the no-spare proof is
the local five-input scalar/\(A_*d,A_*Cd\) calculation;
that use does not import §15.10's \(R\ne0\) chronology.
Nothing requires that the single active numerical mark
come from just one physical row. This is the contradiction.

For \(R=0,\ i_a=8\), precisely five dead stages remain
after the first live row. The retap and §15.5 give only
two possible splits: \((i_b,\text{later dead})=(10,4)\)
with one intermediate, or \((11,3)\) with intermediates
9 and 10. The latter requires two distinct active marks.
This step alone does not exclude that two-mark split
or the four-late split. The previously paid \(F_5^-\)
crossing with two mark factors has only one moment at
total grade thirteen; multiplying by another clock power
would cost grade fourteen.

### 15.17. A different pure separates two-mark early blocks

Keep the pinned \(m=e=5\) twelve-dead mask with a dead
literal origin. Suppose \(R=0\), exactly three dead rows
follow \(i_b\), and the intervening rows use exactly two
distinct numerical marks \(M\) (at \(i_a=8\) these are
the clocks of rows 9 and 10). Write \(P_S(X)=\prod_{\lambda\in
S}(X-\lambda)\) for any set of shared clocks. There are two
necessary conditions on the rows **strictly before**
\(i_a\):

* For each \(S\supset M\) of size three let \(E_S(p)\)
  list the actual early \((Ap(c))_j\) at clocks outside
  \(S\), for \(\deg p\le4\). A specified scalar functional
  \(L_S\) below belongs to the row span of \(E_S\).
  In particular every shared source label has nonzero
  pooled taps into at least two of the three unmarked
  early *output* labels.
* At every unmarked \(\lambda\), the restriction of the
  actual forward \(F_4^+\) to the early block at
  \(\lambda\) does not contain its constant vector
  \(\mathbf1\). In particular each unmarked early
  singleton has all fourth-grade word pures zero.

**The replacement fifth row.** The actual crop is still
\(20,\ldots,11\). Use the causal normalization and adjusted
actual pures of §15.14. Put
\[
 M_\xi^{(2)}=H'(\xi)b_{i(\lambda)}JQ(\lambda)P_M(\lambda),
 \qquad \lambda=1-\xi .
\]
With the old \(\beta,\beta C,\mathfrak w\) probes, the paid
\(V^TP_M(C)f^\circ\) gives four equations at \(F_5^-\).
The clock multiple of this crossing is still paid at
\(F_4^-\), but costs fourteen rather than thirteen at
\(F_5^-\).

Instead suppose \(p\) is in \(\ker E_S\), and use the
genuine fifth pure \(W=\Delta^+(p)\) with mask \(P_S\).
The scalar \(Jp\) drops out by the zero reflected pools;
every unmasked early raw \(Ap(c)\) term is zero by the
kernel condition. The two intervening labels are masked.
In each remaining block the conjugated actual suffix
covector is zero on its cubic axis, because the five
pairings of \(W\) with \(C^jd^-\), \(0\le j\le4\),
annihilate each complete raw cubic block. Its value on
the actual seed is \(b_{i(\lambda)}Jp(\lambda)\), since
\(W\) is dead-supported and the raw seed is on the unique
live site. Hence it yields the fifth geometric row with
entries \(H'(\xi)b_{i(\lambda)}Jp(\lambda)P_S(\lambda)\),
and one contribution linear in each typed spare
difference \(\delta_s\). Its grade is \(5+3+5=13\).
Define \(L_S(p)\) as the determinant with transposed
rows \([U_\xi,\xi U_\xi,1,M_\xi^{(2)},
H'(\xi)b_{i(\lambda)}Jp(\lambda)P_S(\lambda)]\).
It is linear in \(p\).

There is a second replacement. If an actual \(W\in F_4^+\)
reads a nonzero constant \(w\) throughout the early
unmarked block at \(\lambda\), use the four-factor mask
on all other shared labels. Subtract \(w\) times the
zero complete reflected pool at \(\lambda\). No early
term and no intermediate term remains; the actual
suffix covector now has coefficients \(W_j-w\), seed
value \(-w b_{i(\lambda)}\), and zero cubic-axis
coefficient by the same exact block pairing. This
fifth geometric row is a nonzero multiple of the
coordinate row at \(\xi=1-\lambda\). Its grade is
\(4+4+5=13\). In either replacement, its two moments
with an \(F_4^-\) pure (the mask and its clock multiple)
are paid through grade thirteen. This is the sole
property of the replacement needed below besides
invertibility of the five-row \(F_5^-\) system.

**Why an invertible replacement excludes all spare
counts.** If there are no spares, all geometric
\(F_5^-\) reads vanish and the same local no-spare
contradiction applies. With one spare, the two-mark
\(V\) mask multiplied by the spare-clock factor tests
the \(F_4^-\) response \(G_\tau\) by a checked nonzero
number, so its geometric \(F_4^-\) image is zero.
The \(F_5^-\) reads are determined by one typed spare
difference. The one-spare proof of §15.14 uses only
these facts and the spare being measured by at least
one coefficient of this system (otherwise all
geometric \(F_5^-\) reads vanish). It applies to either
replacement unchanged.

For two spares, the geometric \(F_4^-\) image cannot
be zero. Otherwise the first geometry with zero
\(Z=A_*e_1\) needs both distinct earlier seeded spare
clocks, as in §15.15; each spare has a nonzero \(Z\)
or \(E\) read. The two \(F_4^-\) moments for each of
\(\mathfrak w,V,W\) then isolate the two distinct
spare clocks and kill their coefficients separately.
This would give zero geometric \(F_5^-\) image and
the same hull contradiction at the first geometry.
If the spare clocks coincide, a single spare-clock
factor on \(V\) again kills their common \(G_\tau\)
response, impossible.

Now let their clocks be distinct. Suppose some
\(F_4^-\) pure has only one nonzero typed difference,
\(\delta_s\). Subtract \(\lambda_s\) times its
\(V\) mask equation from the next clock-moment equation;
this removes the raw spare contribution, whether or
not its label is marked. The geometric part is
\(-(\mathfrak w_s/\kappa)\delta_s\) times the same
checked nonzero single-spare response. Thus its
geometric read is zero. If the paired differences of
all \(F_4^-\) pures had rank two, use each single-spare
direction to force both geometric response coefficients
zero, a contradiction. The difference image is
therefore one line, with both components nonzero on a
nonzero vector, since a single-coordinate line would
also give zero geometry. The entire off-axis \(F_4^-\)
image is determined by these differences and has rank
one. Its generator \(Z\) has nonzero read at physical
18. The two differences of \(Z,CZ\) span the
pair space, so the invertible \(F_5^-\) system gives
exactly the affine model of §15.15. The actual first
three inputs and the typed scalar/AZ contradiction
there apply without change. In particular it was not
necessary to pay a \(V\) mask removing *both* spare
clocks and both marks at once.

**Exact certificates and consequences.** At 100279 the
two-mark \(V\) mask with one spare factor has 1500
nonzero \(G_\tau\) responses, product 27500
(\(30\binom52\cdot5\), allowing repeated mask factors).
The coordinate completions for an unmarked label
have 900 nonzero determinants, product 21986.
For \(L_S\), the 4500 roles
\(30\binom52\cdot3\cdot5\) check
\(L_S(Q/(X-\eta))\ne0\) for every shared \(\eta\),
including zero, product 59409. The usual finite-free
ordered-root lift applies. Thus a nonzero \(L_S(p)\)
on \(\ker E_S\) or a nonzero constant early fourth
read buys an invertible replacement and is impossible.

For the first condition set \(p=Q/(X-\eta)\), so on the
early input labels \(p\) is nonzero only at \(\eta\).
For every pair of unmarked labels, at least one
actual early row in that pair must have a nonzero
pooled tap from \(\eta\); otherwise \(p\in\ker E_S\).
This is a statement about the sum of same-clock
input coefficients at a row, not about any
individual repeated-clock coefficient. At \(i_a=8\)
it implies that both marked labels first occur by
physical row 5, and every shared label by row 6.
If the last first occurrence is at row 6, rows 6 and
7 must be distinct unmarked labels, and the source
at row 6 is then unique in that prefix, forcing
both \(a_{66}\) and \(a_{76}\) nonzero.

For the second condition, separation of \(\mathbf1\)
from the pure restriction gives a linear functional
on the early same-clock block annihilating the
restriction and reading the seed nonzero. Normalize
its last nonzero coefficient to one and use it as
a causal equal-clock row shear, transforming seed
and operator together. Thus each unmarked proper
label has an actual sheared fourth-grade clean seeded
row. Its prefix through its diagonal must already have
at least four distinct numerical clocks: the shorter marked hull
would have a nonzero pinned integral. No two-mark
chart is declared closed without these additional
replacements.

### 15.18. With both unmarked proper repeats, the forward cubic pools are zero

Keep \(R=0,\ i_a=8,\ i_b=11\) in the pinned five-shared
mask. Assume both intermediate marks are proper, that
the origin and the two marks each occur once strictly
before \(i_a\), and that each of the other two proper
shared labels occurs twice there. No ordering of the
four proper shared labels, their repeats, or the two
marks is assumed. Define the **forward**, actual
first-live cubic pools by
\[
 R_a^+(\lambda)=
   \sum_{\substack{j<i_a\\c_j=\lambda}} a_{i_a j}d_j^+,
       \qquad d^+=AC^2\mathbf1-C^3\mathbf1/3 .
\]
Then \(R_a^+=0\). This is distinct from the already
assumed reflected \(R=0\) at the second receiver.

**Actual axes and the cropped flags.** The constant
test of §15.17 also applies at a marked target if
\(W\in F_4^+\) is constant throughout its dead block
strictly before \(i_b\), including the intermediate
site. Subtracting that constant times the complete
reflected pool eliminates every pre-suffix term.
The extra 600 marked coordinate completions are units
(product 41044); no different probe or word cost is
needed.

Suppose \(R_a^+\ne0\). The origin is an early singleton
with zero cubic. The three zero moments \(A C^jd^+\)
at \(a\), \(0\le j\le2\), make all four proper pools
nonzero: a vector of at most three distinct supported
labels would be killed by their Vandermonde matrix.
In particular each proper label has an actual early
cubic. Its block has two dead sites before \(i_b\)
(two early copies at an unmarked label, the early and
intermediate sites at a mark). The constant test makes
the fourth-pure restriction to this pair a line, not
the constant line. Keep the earliest nonzero cubic
and clear the later fourth reads by a causal same-clock
shear. If the earlier cubic is zero, that row is
already fourth-clean by the rank-one condition.
Transform the primitive and seed simultaneously.
All clean sites are seeded: a newly cleaned one has
seed one minus the fourth-read ratio, nonzero since
the line is not constant. Scale these seeds to one.
The active axes keep their seeds. Use the actual
conjugated operators throughout the local calculation.

In the actual forward crop through \(i_b\), the
four powers \(d,Cd,C^2d,C^3d\) occupy precisely the
four active axes in \(F_6^+\). Hence the passive
restriction has dimension at most one. It contains
the restriction of \(V=\Delta^+(Q)\), with nonzero
reads at the two distinct **early passive** repeated
proper labels: before \(a\) the input \(Q\) vanishes
and these transformed reads are \(-JQ\) times the
nonzero seeds. The pinned length-four integrals are
nonzero. If an \(F_5^+\) pure had a nonzero passive
read, its clock advance would have to lie on this
same line, impossible for a line with both clocks.
So \(F_5^+\) has zero passive read. Its crop cannot
fill all four axes: causality and \(A F_5^+(a)=0\)
would kill their individual taps at \(a\), including
the nonzero singleton mark taps. Those are the
actual cardinal taps of the first live row, since
all available six labels are distinct after pooling
and its scalar primitives are exact through degree
five. Thus the fifth crop is exactly
\(\operatorname{span}(d,Cd,C^2d)\); similarly the fourth
crop is \(\operatorname{span}(d,Cd)\), since any third
axis direction in the fourth crop would force
\(C^3d\) into the fifth crop by clock advance.

**Chronology up to the first repeat.** A passive
early row is now scalar-exact through degree four.
It cannot precede introduction of all five shared
labels: the hull on its available clocks would
have degree at most four, zero marked input, and
nonzero pinned integral. Thus slots 1 through 5
have distinct clocks, and the two repeats are
physical rows 6 and 7. If the first occurrence of
a repeated label is passive, it must be physical
5. Call it \(v\), and denote the other repeated
label by \(u\) and the two marks by \(m,n\).
At \(a\), the actual moments on \(C^j d\) give
\[
 d_n=-\frac{\beta_m d_m(m-u)(m-v)}
                 {\beta_n(n-u)(n-v)},                         \tag{23}
\]
where \(\beta\) is its scalar degree-five cardinal
row on \(0,m,n,u,v,a\). Only the singleton \(m,n\)
coefficients survive \(A(C-uI)(C-vI)d=0\), so
this does not replace any repeated-clock tap by
a pool. At the putative passive \(v\) there are
no prior copies, and \(A(C-uI)d=0\) gives
\[
              \gamma_m^v(m-u)d_m+\gamma_n^v(n-u)d_n=0,
\]
where \(\gamma^v\) is the degree-four cardinal row
on \(0,m,n,u,v\) to \(v\). This residual is homogeneous
in the nonzero \(d_m\), so the 720-role check uses
the nonzero test value \(m^3/6\) (product 89642),
regardless of when \(m\) occurs. Thus all four
proper first occurrences, in physical order
\(x_1,x_2,x_3,x_4\), are active.

**One scalar in every active order.** Let \(s\) be
the first repeated label and \(t\) the other repeated
label. The first repeat is passive, with actual
pooled row \(\gamma^s\) of degree four on the five
shared labels. Its \(A(C-sI)d=0\) read cancels both
\(s\) columns; the other labels still have just one
physical input each. From this and (23),
\[
 d_n=k d_m,\qquad
 d_t=\ell d_m,\qquad
 \ell=-\frac{\gamma_m^s(m-s)+k\gamma_n^s(n-s)}
                   {\gamma_t^s(t-s)} .
\]
The fixed \(k,\ell\) and solving denominators are
nonzero. With \(d_{x_1}=x_1^3/6\), choose an actual
nonzero scalar \(q\): if \(s=x_1\), use \(q=d_m\);
otherwise \(d_m\) is fixed and use \(q=d_s\).
Consequently every axis cubic is a nonzero constant
or a fixed nonzero multiple of \(q\).

At \(x_1\) the actual scalar degree-one row on
\(0,x_1\) fixes its ratios \(E/d=(3/2)x_1\),
\(Ad/d=x_1/2\), \(D_5/d=(9/5)x_1^2\), with
\(E=D_4\). At \(x_2\) the scalar moments through
degree two with correction \(d_{x_2}\) fix the
actual row. The fourth flag makes \(E/d,Ad/d\)
affine in clock on the axes; interpolate the
two affine functions \(L_E,L_A\) from \(x_1,x_2\).
At \(x_3\) the scalar moments through degree three
on its actual four physical inputs fix the row,
using corrections \(d_{x_3},L_E(x_3)d_{x_3}\)
in degrees two and three. Let \(F(q)\) be its
actual \(Ad-L_A(x_3)d_{x_3}\) residual.

The fifth flag makes \(D_5/d\) quadratic in clock
on the axes. Interpolate that value \(P(x_4)\)
from the first three actual rows. At \(x_4\) the
scalar moments through degree four on its actual
five inputs fix the row, using corrections
\(d_{x_4},L_E(x_4)d_{x_4},P(x_4)d_{x_4}\)
in degrees two, three and four. Let \(G(q)\) be
its actual \(Ad-L_A(x_4)d_{x_4}\) residual.
In both residuals the current input is the actual
current cubic, multiplied by the actual diagonal;
neither current input is held at zero.

For clarity the exact Laurent degree bounds are
as follows. In the second column, 1 means constant
in \(q\), not cubic value one.

| \(s\) | \((d_{x_2},d_{x_3},d_{x_4})\) types | ranges for \(F,G\) | multipliers |
|---|---|---|---|
| \(x_1\) | \(q,q,q\) | \([0,2],[0,2]\) | \(1,1\) |
| \(x_2\) | \(q,1,1\) | \([-1,1],[-1,1]\) | \(q,q\) |
| \(x_3\) | \(1,q,1\) | \([0,2],[-1,1]\) | \(1,q\) |
| \(x_4\) | \(1,1,q\) | \(F\) constant | \(1\) |

Indeed rows are affine in the prescribed scalar
moment corrections by cardinal inversion.
\(L_E\) and \(P\) involve only exponents \(0,-1\):
at the third row, its next scalar defect divided
by its cubic is a constant over that cubic plus
a constant and a multiple of \(L_E\). The affine
\(L_A\) involves exponents \(-1,0,1\) if
\(d_{x_2}\) varies (its second diagonal multiplies
its actual current cubic), and is constant otherwise.
Multiplying the row coefficients by the cubic
monomials gives exactly the bounds in the table.
Both residuals must vanish. In the first three
cases clear only the displayed nonzero \(q\)
factors and use the padded four-by-four Sylvester
determinant of the resulting quadratics. An actual
finite common root kills every shifted row even
if one leading coefficient drops. The last case
uses the constant third-row residual alone.

The shared replay checks \(\gamma_t^s(t-s)\),
\(\beta_n(n-u)(n-v)\), and all cardinal and
normalization divisions, and checks \(k,\ell\ne0\).
For the chronological \(6!\) assignments
\(x_1,x_2,x_3,x_4,a,b\), there are \(\binom42\)
choices of the ordered-in-chronology mark pair and
two choices of first repeat. The four Laurent cases
have 2160 roles each, with products
\(78185,77520,54052,22153\) at 100279.
The usual ordered-root finite-free lift applies.
Thus nonzero \(R_a^+\) is impossible for this
inventory. In particular when the two marks are
the first two proper rows, \(R_a^+\) cannot be zero
because the first proper cubic and its singleton
tap at \(a\) are both nonzero. That earlier layout
is subsumed. The \(R_a^+=0\) inventory, other
repeat inventories, and the four-late case are not
excluded here.

### 15.19. At least two early cubic labels in the remaining paired inventory

Keep the same paired early inventory and two proper
intermediate marks as §15.18. We exclude a single early
cubic-active label when \(R_a^+=0\). As expected from
the first proper row, there is always at least one.
This leaves two early cubic-active unmarked labels,
not a closure of that case.

Use the actual pre-\(i_b\) constant-block normalization
of §15.18. The two marks have zero early cubic,
since each is an early singleton with nonzero pooled
tap at \(a\). Let \(u=c_2\) be the sole early cubic
label and \(v\) the other repeated proper unmarked
label. The cubic axis is physical row 2. Since its
actual forward cubic pool is zero, its individual
transformed tap from row \(a\) is zero (the other
same-clock site is fourth-clean). On each of the
four proper shared blocks there is at most one
nonzero fourth-pure coordinate before \(i_b\).

For an actual fourth pure \(f\), the three remaining
early pools of \(A f\) at \(a\), at \(m,n,v\),
have the first two zero moments \(A f=A C f=0\)
there. The fourth pool at \(u\) is zero, and the
origin is clean. Hence these three pools are zero
or lie on the one-dimensional cofactor line with
all three coordinates nonzero. In this sentence
the two equations are at \(a\), not vector identities.

**Zero fourth pool image.** If every such pool is
zero, the two early marks are fourth-clean, because
each is a singleton before \(a\) with nonzero
pooled tap. Put \(Z=A_*e_1\) with \(e_1\) the
cubic axis in the transformed crop. At the first
mark the zero \(Z\) read kills the axis tap. Unless
a passive \(u\)-copy already precedes it, the only
other seeded input clocks are zero, possibly \(v\),
and the current mark. A hull of degree at most
three would have zero input and nonzero pinned
integral, contradicting fourth cleanness. Thus
the passive \(u\)-copy must precede the first mark.
But that copy is fourth-clean and all clocks
through it are among \(0,u,v\), giving the same
hull contradiction.

**Nonzero fourth pool image.** Both early marks
are now fourth-active, and each intermediate
copy is fourth-clean by the constant-block
normalization. The \(v\) block has a fourth-active
site with a nonzero tap from \(a\). Thus \(d\) is
still on the sole \(u\) axis throughout the crop
through \(i_b\). Off this axis the fourth reads
are supported on three sites, the early \(m,n\)
and the \(v\) event. Each raw coefficient from
\(a\) at these sites is nonzero: for \(m,n\) it
is their singleton cardinal tap, and for \(v\)
it follows from the nonzero pool. Consequently
the cofactor line for these weighted reads gives
one line for the entire off-axis fourth read.
It is generated by \(Z\). If \(c_3=u\), row 3 would be
the fourth-clean copy with seed labels only \(0,u\)
through its diagonal, contrary to the pinned hull test.
At physical row 3 the exact degree-two primitive of \(X(X-c_3)\) gives
\(Z_3=-c_3^3/(6u(u-c_3))\ne0\). In particular
\(Z\) is nonzero at each of the three fourth
events.

The four vectors \(d,Z,CZ,C^2Z\) in \(F_6^+\)
are independent (the latter three off the cubic
axis are on three distinct clocks). The other
sites have passive sixth restriction of dimension
at most one, and \(V\) has a nonzero read there at
each of the two distinct early passive \(u,v\)
clocks, as in §15.18. The same clock-advance
argument forces all fifth reads on these
passive sites (and all other nondistinguished
sites in the crop) to be zero. If the cropped
fifth space filled all four distinguished slots,
\(A F_5^+(a)=0\) would kill every individual
active tap, including the nonzero \(m\) tap.
Thus \(F_5^+\) on the crop is exactly
\(\operatorname{span}(d,Z,CZ)\). This gives
\(E=\alpha Z\) off the cubic axis, with
\(\alpha=u(u-c_3)(2u-c_3)/2\ne0\) from physical
row 3 as in §15.15, and both \(D_5,A_*Z\) are
affine-in-clock multiples of \(Z\) there.

Now use the actual first three off-axis rows,
physical 3, 4 and 5, all seeded. The physical
3 clock is distinct from \(u\). If the next
row repeats that clock, the three exact scalar
moments give the same individual axis tap, which
is impossible since only one off-axis site per
clock has nonzero \(Z\). Otherwise the typed
four-input solve of §15.15 gives its nonzero
\(Z\) read, including if it repeats the *axis*
clock. If physical 5 repeats an earlier off-axis
clock, pool only those two nonaxis columns in
the four scalar equations; its axis tap equals
its earlier nonzero mate's by the same typed
solve, again impossible. In the remaining
distinct-off-axis case the exact 1260-role
three-row calculation of §15.15 applies
directly. It includes the actual diagonal
times the current \(Z\) read and allows an
off-axis clock to equal the axis clock.
No new replay or ordinary adjoint order
hypothesis is required.

### 15.20. The two-cubic remainder in the paired early inventory is impossible

Keep the inventory of §15.18 and \(R_a^+=0\). By
§15.19 it remains to treat two early cubic labels.
They are the two unmarked proper labels, already
denoted \(u,v\), since each mark is an early
singleton with nonzero output tap and zero cubic
pool. We use only word conditions in the following
actual forward crop.

Normalize the four proper blocks before \(i_b\)
by the same causal constant-block test. The
first-live taps on both unmarked cubic axes are
zero, by the respective actual cubic pools.
Consequently the two moments \(A f,A C f\) at \(a\)
for any \(f\in F_4^+\) isolate the two early marked
fourth reads and make both zero. The first two
proper rows, physical 2 and 3, cannot be fourth-clean
(the shorter scalar hull at the current proper
clock has nonzero pinned integral). Thus they are
the two cubic axes, which orders \(u,v\). Physical
row 4 cannot be an unmarked repeat: its fourth-clean
row would see only the three distinct clocks \(0,u,v\).
Both marks must first appear by row 5 by the
source-support result of §15.17. Hence row 4 is
the early mark \(m\), row 5 the other early mark
\(n\), and rows 6 and 7 are passive repeats at \(s,t\),
where \(\{s,t\}=\{u,v\}\). Each of these facts is
about physical chronology, not numerical order.

**The two intermediate fourth reads are zero.**
On the actual crop, the fourth space has sites
only on the two early axes and any fourth-active
intermediates. Advancing by the clock through
degree six fills all of those axes: the fourth
crop starts with rank at least two, has support
on at most four distinct clocks, and its
successive clock spans must grow until the full
clock hull is reached. If a span stopped before
then, invariance under the diagonal clock would
already separate every supported clock.

At the early passive marks \(m,n\), let \(K=A_*Cd\)
and \(D_5=A_*C^4\mathbf1-C^5\mathbf1/5\), both
actual fifth pures in the normalized crop. The
row at \(m\) is the degree-three scalar cardinal
row on \(0,u,v,m\); its zero \(Ad\) fixes
\(d_v=-a_{m,u}d_u/a_{m,v}\) with \(d_u=u^3/6\).
Thus \(K_m\ne0\). If the two reads of \(K,D_5\)
at \(m,n\) were dependent, the row at \(n\) on
its five physical inputs \(0,u,v,m,n\) would
satisfy four scalar equations through degree
three, the zero \(Ad\) equation, and the scalar
degree-four equation with defect
\(D_{5,n}=K_nD_{5,m}/K_m\). Their six-by-six
augmented determinant is a unit in all 360
ordered \(u,v,m,n\) roles, product 67300.
So the two early marked reads of \(K,D_5\) are
independent.

If both intermediates were fourth-active, the
four distinguished axes in \(F_6^+\) would leave
at most one passive dimension, already contradicted
by these two fifth reads. If exactly one
intermediate were fourth-active, the passive
sixth dimension would be at most two. The two
independent passive fifth reads would fill it,
making it clock-invariant. But it contains
\(V=\Delta^+(Q)\) with nonzero reads at the four
distinct early passive clocks \(m,n,u,v\):
before \(a\) they are \(-JQ\) after seed
normalization. A two-dimensional invariant
space of a diagonal clock cannot see four
distinct labels. Thus both intermediate rows
are fourth-clean. This does not assert that
their actual retap coefficients are zero.

**A three-dimensional sixth space and an exact
two-minor test.** Now the only distinguished
axes in the crop are the early \(u,v\), both
already in \(F_4^+\); the passive sixth read has
dimension at most three. Let \(W\) be the passive
span of \(K,D_5\), of dimension two. It cannot
be clock-invariant. In addition to the
independent reads at \(m,n\), the first repeat
\(s\) has a nonzero read of \(K\) or \(D_5\).
Otherwise its scalar degree-four row would
have the nonzero cardinal tap from \(t\) (the
other axis clock, not yet repeated), while its
zero \(Ad\) and \(A Cd\) would kill the individual
taps to both axes, a contradiction. Thus \(W\)
sees at least three distinct labels. Consequently
\(W+CW\) has dimension three, is the entire
passive sixth space, and contains \(V\).
In particular, on the four early passive sites
in order \(m,n,s,t\), the five columns
\[
                  [\,K,\ D_5,\ CK,\ CD_5,\ V\,]
\]
have rank at most three.

The actual row at \(n\) is fixed from its scalar
moments through degree three and the zero \(Ad\)
read. The row at \(s\) is affine in \(q=D_{5,s}\):
on the six physical inputs \(0,u,v,m,n,s\)
use the five scalar equations through degree
four, with \(q\) as the degree-four correction,
and one zero \(Ad\) equation to split the
same-clock inputs. Both scalar systems have
checked nonzero solving determinants. Thus
\(K_s,D_{5,s}\) are affine in \(q\). At \(a\),
both active cubic taps are zero, so
\(AK=AD_5=0\) use only the actual pooled
cardinal weights \(\beta\) on the four clean
early slots (the origin and the current live
read contribute zero). Since \(\beta_t\ne0\),
these determine \(K_t,D_{5,t}\) affinely in
\(q\).

Each four-by-four minor of the five-column
matrix is therefore of degree at most two,
because only rows \(s,t\) depend on \(q\).
The minors dropping \(K\) and dropping \(D_5\)
must share the actual finite \(q\). Their padded
quadratic Sylvester determinant is nonzero
in all 1440 roles: the 720 ordered proper
\(u,v,m,n,a,b\), and either repeat order.
The scalar-pivot products (first at \(n\) in 720
roles, then at \(s\) and \(\beta_t\) in 1440 roles)
are \(4954,14058,18521\);
the final determinant product is 28368 at
100279. The quadratic coefficients are recovered
exactly from \(q=0,1,-1\), justified by the
structural degree bound. A leading-degree
drop cannot hide an actual finite common root,
and the same split finite-free lift applies.

This exhausts the stated paired initial inventory
by §§15.18–15.20. Other early repeats, a marked
origin, and the four-late case remain open.

### 15.21. In the two-mark three-late split the early origin must repeat

Keep the pinned \(m=e=5\) mask with dead literal origin
and \(R=0,\ i_a=8,\ i_b=11\). There are seven rows before
the first live row, and all five shared numerical labels
occur there. The two intervening marks are distinct and
active by §15.16. We show that numerical zero occurs
at least twice before \(i_a\). This is a statement about
original physical rows with clock zero, not about
nonunit weights or zero diagonals.

We use the actual fourth restriction test of §§15.17–18:
for an unmarked label it is on the early block, and for
a marked label one includes the intermediate site. In
either case a nonzero constant across the tested block
is impossible. At a singleton this gives complete
fourth cleanness. The source-support gate from §15.17
requires every shared source to tap at least two distinct
unmarked early output labels. In particular the latest
first occurrence of any shared label is by row 6,
and the first occurrences of both marks are by row 5.

**No triple.** There are exactly two excess early
occurrences beyond the five distinct labels. If both
are at a marked label, all unmarked labels are singletons,
contradicting the source-support test at the latest
first occurrence. If the triple is at unmarked zero,
the two proper unmarked singletons are fourth-clean.
The forward cubic pools then have at most three
supported labels (zero and the marks) and their three
moments at \(a\) make all zero. But the first proper
row is a marked singleton with nonzero cubic and
nonzero cardinal tap. This contradiction allows
arbitrary raw cubic reads on the other zero copies.

For a proper unmarked triple \(u\), every other
unmarked label is a singleton, so again at most
three forward cubic pools are supported and
\(R_a^+=0\). The proper marks have no early cubic,
leaving the sole cubic at \(u=c_2\). Physical 3
is fourth-active at a distinct proper clock:
zero \(d_3,Ad_3\) would kill the tap to physical 2
and contradict the degree-two primitive of
\(X(X-c_3)\). If one mark is zero, the only
possible early fourth pools are at \(u\) and the
proper mark. The two moments \(A f,A C f\) at \(a\)
separate them, making the proper mark fourth-clean.
This leaves no active clock at physical 3.

If both marks are proper, physical 3 must be
one of them. The three forward fourth pools at
the marks and \(u\) lie on a nonzero cofactor
line (the same two zero moments). Both early
marks are fourth-active, so their intermediate
copies are fourth-clean after the same-clock
shears. At the triple \(u\), keep the cubic
axis at physical 2 and clear the other two
cubic reads causally. The block has fourth
rank exactly two: a third direction violates
constant exclusion, and rank one with the
cube tap zero at \(a\) cannot give the nonzero
fourth pool. Keep the first remaining fourth
head and clear the other row. That clean row
has nonzero seed: otherwise the transformed
seed lies in the two active coordinate
directions, hence in the block fourth space.
The fourth head's seed itself may be zero.

The off-axis fourth image is now one line
on the two early marks and the fourth head:
their raw taps from \(a\) are nonzero and
the weighted fourth reads lie on the cofactor
line. As in §15.19 its generator is \(Z=A_*e_1\).
The four independent \(d,Z,CZ,C^2Z\) in
\(F_6^+\) leave at most one passive direction;
\(V\) sees the clean early \(u\) and the proper
unmarked singleton at distinct clocks. Thus
fifth passives are zero. A full four-axis
fifth restriction would kill the singleton
marked tap at \(a\); hence the fifth crop is
\(\operatorname{span}(d,Z,CZ)\), giving the
same affine typed model as §15.19.

Only the \(u\) fourth head can have zero seed.
It cannot be physical 3, which has a different
clock. If it is physical 4 or 5, its first
three marked moments have zero right side.
With at most three distinct seeded predecessors,
their pools all vanish, contradicting
\(E=\alpha Z\ne0\) at the head. Otherwise
the four predecessors are \(0,u,c_3,c_4\);
the unique axis tap is
\(\alpha Z/[X(X-u)(X-c_3)(X-c_4)]'(u)\)
from the cubic marked moment. Equality to its
actual \(Z\) forces \(c_4=c_3/2\), since
\(\alpha=u(u-c_3)(2u-c_3)/2\). This contradicts
the pinned length-two integral. The current
zero seed, not a zero current tap, was used.
Now the seeded first-three-off-axis check of
§15.19 applies: repeated nonaxis columns give
equal nonzero axis taps against a single
fourth-active site per clock, and the distinct
case is the same 1260-role actual diagonal
residual. No triple survives.

**If zero is a singleton, only two proper doubles
remain to consider.** Two marked doubles are
impossible by the same latest-first source test.
Two unmarked proper doubles with both marks
proper were excluded in §§15.18–20. Otherwise
there are two possibilities: the origin is a
mark and both doubles are proper unmarked, or
one double is a proper mark and the other
proper unmarked. There are at most three
possible early cubic labels, since every
proper unmarked singleton is fourth-clean.
Thus \(R_a^+=0\), and all early marked
singletons have zero cubic. The early cubes
are among the two repeated proper clocks.

**One early cube.** Consider the actual fourth
pools at \(a\). Apart from the two repeated proper
labels, only a singleton proper mark could contribute
(the origin and the unmarked singletons are clean).
If the pools vanish, each repeated early pair has
fourth rank at most one and is not constant: its
two raw reads are annihilated by the first-live
tap row on that pair, whose sum is the nonzero
cardinal tap. Normalize both pairs to one head
and one clean seeded site by causal shears. The
fourth image before \(a\) has just the cubic
head and at most one other fourth head. Physical
3 is fourth-active, so it is the other head.
The first fourth-clean proper row cannot
integrate degree three. Its zero \(A_*d\) read
kills the sole cube tap, and the only other
seeded clocks then are zero, the other head's
clock and its current clock. Their short
pinned hull yields the contradiction.

If a fourth pool is nonzero, there must be
three possible proper support labels, so
both marks are proper, one repeated, say \(m\),
and the other a singleton \(n\). The other
repeat, \(u\), is unmarked. The cubic cannot
be at \(u\): its pair has fourth rank one
and its cube tap from \(a\) vanishes, forcing
its fourth pool zero, while the two moments
require all three pools nonzero. Thus \(m\)
contains the cube. After clearing the early
cubic on its second site, this early fourth
head has nonzero seed: its actual first-live
tap times its seed is the nonzero pooled
cardinal coefficient of \(m\), since the
cube tap is zero. The two independent early
fourth reads on the \(m\) block allow its
intermediate copy to be made clean, and
the fourth-active \(n\) singleton similarly
cleans its intermediate. On the crop the
off-axis fourth image is the line of \(Z\)
on the heads at \(m,u,n\), from the nonzero
three-pool cofactor. The clean early \(u\)
and the proper unmarked singleton detect
two different passive \(V\) clocks. Exactly
as in §15.19 the fourth/fifth rank argument
gives the one-axis affine typed model and
the first three off-axis rows have nonzero
seeds. The same existing 1260 check excludes
this branch.

**Two early cubes.** The two repeats each have a
cube axis, with actual tap zero from \(a\).
A doubled unmarked block has no other active
fourth coordinate, by its rank-one constant
test. If one double is marked, its only
possible extra early fourth head and the other
proper mark are the only remaining fourth pools.
The two moments kill these pools. The early
copy at the repeated mark is then fourth-clean:
the cube tap is zero and the scalar pooled
cardinal tap is nonzero, so the other physical
coordinate has nonzero seed and tap. Thus all
early proper rows except the two axes are
fourth-clean, whether the repeats are both
unmarked or one is marked.

Consequently the two axes are physical 2,3 at
proper \(u,v\). Physical 4 cannot be a clean
repeat with only \(0,u,v\) available, so it is
a proper singleton \(m\) (here \(m\) denotes
a clock by chronology, not necessarily a mark).
The other singleton \(n\) is physical 5 or 6.
The possible passive orders are therefore
\((m,n,s,t)\) or \((m,s,n,t)\), with \(s,t\)
the two repeats. The first possibility is
exactly the early row calculation of §15.20.
For the interleaved second possibility,
physical \(m,s\) have the same four scalar
labels \(0,u,v,m\); their exact degree-three
pooled taps fix \(D_5\). At \(m\) the zero
\(Ad\) fixes \(d_v\) as before. At the repeat
\(s\), \(K=A_*Cd\) is the unrepeated
axis tap times \((t-s)d_t\), by cancellation
of both \(s\) columns in \(A(C-sI)d\).
The two reads of \(K,D_5\) at \(m,s\) are
independent in 240 roles, product 87991.

In either chronology both intermediates
must be fourth-clean by the passive rank
argument of §15.20. For clarity, an active
intermediate at a cube clock can share
that clock's eigenspace: the projection
of the fourth space onto the old cube
and its new fourth head then has rank
two (the latter cubic was cleared).
Thus its clock hull still fills all
distinguished coordinates in two clock
advances, including this two-dimensional
same-clock projection. A four-axis hull
leaves at most one passive sixth direction,
and a three-axis hull leaves two which
would then be clock-invariant and could
not contain \(V\) on four early passive
clocks. Both contradict the two independent
passive fifth reads.

In the interleaved case the two fifth
columns must see at least three clocks:
if both remaining passive reads were
zero, \(AK=AD_5=0\) at \(a\) would give
a nontrivial zero combination of the
independent reads at \(m,s\), whose
cardinal weights are nonzero. Thus
\(W+CW\), \(W=\operatorname{span}(K,D_5)\)
on passive sites, again has rank three
and contains \(V\). At the actual row \(n\)
(physical 6) the five scalar moments,
with \(q=D_{5,n}\), plus \(Ad=0\) fix an
affine row on its six actual inputs,
including the earlier \(s\) copy. The
first-live zero \(AK,AD_5\) equations
give the last passive \(K_t,D_{5,t}\)
affinely in \(q\), as in §15.20: the
raw cube taps are zero, so the four
remaining proper coefficients are the
actual passive pooled cardinal weights.
The same two minors of
\([K,D_5,CK,CD_5,V]\) must share \(q\).
The interleaved 1440-role determinant
product is 28368, with the two solving
pivot products 14058 and 18521. Its
degree-two coefficient recovery and
padded Sylvester check are identical
to §15.20. This excludes both orders.

The census exhausts early triples and all
double-repeat inventories with a singleton
origin. It does not exclude an early
numerical origin repeat, a four-late
tail, or a different reflected pool
case, and gives no unrestricted
stage-count increase.

### 15.22. The zero-pool stage-eight case needs four later dead rows

In the same real width-twenty order-fourteen, twelve-dead
pinned \(m=e=5\) mask, no \(i_a=8,\ R=0\) tableau has
exactly three dead rows after \(i_b\). We complete the
inventory using the necessary origin repeat from §15.21.
The retap and preceding counts already force \(i_b=11\)
and two distinct active intermediate marks in this case.

There are seven early rows and all five shared labels
occur. As triples are excluded, zero is doubled and
exactly one proper label \(u\) is doubled; the other
three proper labels are singletons. They are the only
possibilities used below.

**Zero cannot be a mark.** If zero is marked, the
proper double \(u\) must be unmarked; otherwise every
unmarked label would be an early singleton, contrary
to the source-support test at the latest first label.
The sole proper mark \(m\) is a singleton and the two
other proper singleton labels are fourth-clean.
The early cubic pools have support only at \(0,u,m\),
so \(R_a^+=0\). This makes the proper mark's cubic
zero; the first proper cubic is at \(u=c_2\).
At the unmarked \(u\) pair the fourth restriction is
a line containing the nonzero cubic restriction, so
its fourth pool at \(a\) is zero for every pure.
Only the zero label and \(m\) could then contribute
to the early fourth pools. Their two zero moments
separate them, making \(m\) fourth-clean. This
leaves no possible fourth-active clock at physical
3, distinct from zero and \(u\). Indeed zero
\(d_3,Ad_3\) would kill its tap to physical 2 and
contradict the degree-two scalar primitive.

Thus both marks \(m,n\) are proper and zero is
unmarked. The double \(u\) may be marked or unmarked.

**The zero forward cubic pool cannot occur.**
Suppose \(R_a^+=0\). Every proper singleton's
cubic is zero: it is fourth-clean if unmarked,
and otherwise its unique cardinal tap at \(a\)
is nonzero. Thus \(c_2=u\) is the sole possible
proper early cubic label. Physical 3 has a
distinct proper clock and must be a singleton
mark with nonzero fourth read (its cubic is zero).

If the early zero copy has nonzero cubic, its
individual tap from \(a\) is zero, since the
literal origin has zero cubic. Its fourth pool
is then zero too, as the literal origin has
zero fourth reads. With \(u\) unmarked, its
one-dimensional fourth block has zero pool
because its cubic pool is zero. With \(u\)
marked, there are still at most two remaining
proper fourth-pool labels (the two marks).
The two zero moments then force the physical
3 singleton mark fourth-clean, impossible.
Hence the zero copy has zero cubic; the sole
early cubic is at \(u\).

Now the fourth pools at \(a\) are supported
on \(0,m,n\) (if \(u\) is unmarked its fourth
pool is zero as above). The physical 3 marked
read makes this pool image nonzero, hence the
cofactor line on all three clocks. The zero
copy and the two early marked blocks are
fourth-active. If a mark is doubled, keep the
cube first and the independent fourth head
at its other early site; that head has
nonzero seed since the cube tap is zero and
the pooled cardinal tap is nonzero. Its
intermediate third site can be made clean by
the pre-\(i_b\) constant exclusion. Singleton
marked heads have clean intermediate copies
by the same rank-one argument. If \(u\) is
unmarked, its passive copy is clean and
seeded. All these shears are actual causal
equal-clock similarities.

Thus through \(i_b\) the cubic has only
the \(u\) axis and the off-axis fourth
image is a line generated by \(Z=A_*e_1\)
on the zero copy and the two proper marked
heads. Indeed all three of their raw taps
from \(a\) are nonzero and the weighted
reads lie on the cofactor line. The four
directions \(d,Z,CZ,C^2Z\) leave at most
one passive sixth dimension. \(V\) has
nonzero passive reads at two distinct
proper early clocks: if \(u\) is unmarked,
the clean \(u\) copy and the proper unmarked
singleton; otherwise the two proper
unmarked singletons. As in §15.19, the
fifth passive image is zero, and rank
four on the distinguished sites would
kill the singleton proper marked tap
at \(a\). Thus the affine fifth model of
§15.19 holds on this actual forward crop.

The first three off-axis sites are seeded.
Physical 3 is a proper singleton mark,
of clock \(w\ne u\). If physical 4 is
the zero copy, pool its column with the
literal zero: the first three scalar
equations have zero right side on the
three types \(0,u,w\), forcing the
individual cube tap zero. If physical
5 is the zero copy, first exclude a repeat of the
physical-3 off-axis clock at physical 4 by the
equal-tap argument of §15.19. Then pool the zero copy
with literal zero on the four typed columns. The first
four scalar equations again have zero
right side, with the same cubic correction
only in the axis column. The four-input
pivot of §15.15 is nonzero even if the
previous off-axis clock equaled \(u\);
it again forces \(Z=0\) at the zero
copy. Both contradict its nonzero fourth
pool. If neither row is the zero copy,
the repeat argument and 1260 exact
three-row residuals of §15.19 apply
without change. This excludes \(R_a^+=0\).

**A nonzero forward cubic pool is also impossible.**
If \(u\) is marked, only \(0,m,n\) can carry
early cubic pools, already forcing \(R_a^+=0\).
So \(u\) is unmarked and the other unmarked
proper label \(v\) is a fourth-clean singleton.
Nonzero \(R_a^+\) forces all four pools
\(0,u,m,n\) nonzero, by their three moments.
The zero copy is the zero-clock cube axis;
the other three axes are the proper ones
\(u,m,n\). Both marked intermediate copies
are fourth-clean after their causal shears.
After cleaning the \(u\) pair, the two clean
proper sites at \(u,v\) both detect \(V\).
The same four-axis sixth cap and two-clock
passive argument as in §15.18 forces the
fifth crop to be \(\operatorname{span}(d,Cd,C^2d)\)
and the fourth to be \(\operatorname{span}(d,Cd)\).
In particular the passive sites are all
fifth-clean. Each such proper site needs
all five shared clocks available; a shorter
hull would have nonzero pinned integral.
Consequently \(u\) first occurs actively
(otherwise its first passive and the
singleton \(v\) would each have to follow
the other's first occurrence), \(v\) is
the latest first proper label, and the
passive \(u\) repeat follows \(v\).

Let \(x_1,x_2,x_3\) be the proper axes in
their physical order, a permutation of
\(u,m,n\). Denote the first live pooled
cardinal weights on \(0,u,m,n,v,a\) by
\(\beta\), and the scalar degree-four
weights on \(0,u,m,n,v\) to \(v\) by
\(\gamma\). The actual degree-six read
\(A C(C-uI)d=0\) at \(a\) fixes
\[
             k=d_n/d_m
               =-\frac{\beta_m m(m-u)}{\beta_n n(n-u)} .
\]
Here the zero and \(u\) contributions
cancel without using their individual
taps. If the zero copy follows \(v\),
there are five actual inputs at \(v\)
on the five distinct clocks. Its zero
\(A(C-uI)d\) read would force
\[
             (m-u)\gamma_m+(n-u)\gamma_n k=0 ,
\]
the first excluded scalar residual.

If the zero copy precedes \(v\), its
own tap need not be known. The zero
\(A C d\) read at \(v\) still gives
\[
            d_u/d_m=-(m\gamma_m+n\gamma_n k)/(u\gamma_u),
\]
since both origin inputs are killed
by the clock. Thus all three proper
cubics are fixed by \(d_{x_1}=x_1^3/6\).
The first two proper rows are physical
2,3, by the leading distinct-clock
condition. The remaining zero copy
must be physical 4 or 5 (before \(v\),
which precedes the passive \(u\)
repeat). At \(x_2\) use its three
actual scalar moments with the fixed
cubic correction. These two proper
rows fix the actual affine \(E/d\)
and \(Ad/d\) ratios. If the zero
copy is physical 4, the zero-input
polynomial \(X(X-x_1)(X-x_2)\)
requires \(E_0/d_0=x_1+x_2\), excluded
by the second residual. This uses
the actual nonzero \(d_0\). If it
is physical 5, the preceding
proper axis \(x_3\) has the four
distinct actual inputs \(0,x_1,x_2,x_3\).
Its scalar moments through degree
three determine the row from the
known \(d_{x_3}\) and affine \(E\)
target. Its actual \(Ad\) read
(including the current diagonal
times \(d_{x_3}\)) disagrees with
the affine \(Ad\) target by the
third residual.

The three residuals and all their
solving denominators are checked
in the shared replay, for the
720 ordered proper \(x_1,x_2,x_3,v,a,b\)
and three choices of \(u\) among
the first three. At 100279 the
2160-role products are
\(46147,53018,57470\), in the
order above. The same split
finite-free lift applies.

This exhausts early triples and
singleton origins by §15.21, and
then both remaining double-repeat
inventories and both signs of the
forward-pool alternative (zero or
nonzero) above. Hence if a pinned
\(i_a=8,\ R=0\) tableau exists,
it has exactly four later dead
rows, \(i_b=10\), with a single
intermediate retap. Sections 15.23–25
exclude this four-late chart. The
\(R\ne0\) and earlier first-live cases
remain separate. The unrestricted
stage-count interval is unchanged.

### 15.23. Four distinct cubic axes are impossible in the four-late tail

Keep the pinned five-shared twelve-dead mask with dead
literal origin and \(R=0\). Consider exactly four later
dead rows, so \(i_b=10\). We exclude four distinct
cubic-active shared labels in this tail; in particular
any surviving stage-eight four-late branch has at most
three. This is separate from the three-late exclusion.

**Four axes force a cyclic fifth crop.** Each active
label needs a later dead representative to cancel its
nonzero cubic output. With four active labels and four
later dead rows, every active block is a pair and
there is no spare. Apply the causal same-clock
normalization of §15.14. There are seven geometric
slots with nonzero seed and nonzero scalar output
weight, and four distinct cubic axes of zero raw
output. Some axis seeds could initially be zero.
The scalar output integrates actual word inputs
through grade six at \(i_b\) by \(F_7^-\) localization;
we do not use a fourth \(\mathfrak w\)-axis test.

The independent \(d,Cd,C^2d,C^3d\) occupy all
four axes in \(F_6^-\), leaving at most one
geometric direction. If an \(F_5^-\) read on
geometry is nonzero, its clock advance is
in that same one-dimensional sixth image.
The read must therefore be supported on one
geometric clock. But the exact output kills
every fifth pure, the axes have zero raw
output, and the scalar weight at that
geometry is nonzero. Thus every geometry
is fifth-clean.

If the cropped fifth space fills the four axes,
each individual axis column of \(A_*\), read
on geometry, comes from a genuine sixth
pure (use a crop preimage and causality).
The matrix of the axis taps on geometry
would have rank at most one. Its first
nonorigin row \(w\) has a nonzero axis tap,
else its short scalar hull contradicts
cleanliness. At the next geometry \(x\ne w\),
the two axis rows are proportional.
Degree-four scalar exactness would make
\(J(\cdot)(x)-tJ(\cdot)(w)\), for this
proportionality \(t\), supported on the
evaluations at \(0,w,x\): subtract the
actual scalar rows, with axis seeds carried
on both. This does not identify an axis
coefficient with a same-clock diagonal.
For \(p=X(X-w)(X-x)\), testing \(p,Xp\)
requires a zero determinant, whereas
\[
 Jp(w)J(Xp)(x)-Jp(x)J(Xp)(w)
                  =-w^3x^3(x-w)^3/120\ne0 .
\]
Hence the fifth crop is exactly
\(\operatorname{span}(d,Cd,C^2d)\), and the
fourth is \(\operatorname{span}(d,Cd)\)
by one clock advance. In particular
\(E=D_4\) and \(Ad\) have affine ratios to \(d\)
on axes, while \(D_5\) and \(A Cd\) have
quadratic ratios.

**The first four nonorigin physical slots are axes.**
The first nonorigin geometry must have at least
three distinct earlier seeded axes: with fewer,
the scalar-input hull through its own clock
has degree at most four and a nonzero pinned
integral. If exactly three physical axes preceded
it, they would all be seeded and its own clock
would differ from them, by the same hull test.
Then the local 840-role check of §15.10 applies:
the first geometry is fifth-clean, its actual
five-input cardinal row has \(Ad=A Cd=0\),
and those equations reconstruct the cubics for
the third axis's actual scalar/\(Ad\) test.
This use requires only the cyclic ratios and
the local rows, not the original nonzero-\(R\)
chronology. Therefore the axes are physical
19,18,17,16, of clocks \(u,v,w,x\) in that
order. At most one seed vanishes, and it
can only be at \(w\) or \(x\) by the leading
seed-clock lemma. Denote the first nonorigin
geometry clock by \(y\).

**The two possible zero seeds.** Write \(L_E,L_A\)
for the actual affine ratios of \(E,Ad\) and \(P_5\)
for the quadratic ratio of \(D_5\), with input
row preimages from scalar moments as in §15.9.
All nonzero seeds are normalized to one.
If one axis has seed zero, \(y\) is distinct
from the three seeded axis clocks (else the
fifth-clean scalar hull would be too short).
The five seeded inputs of its actual row fix
the scalar degree-four cardinal weights.
The zero-seed input is still a separate raw
column. In \(A(C-\xi I)d=0\) at \(y\), for
the zero-seed clock \(\xi\), its actual
coefficient cancels (also when \(y=\xi\)).

If \(w\) has seed zero, the scalar moments
at \(w\) on \(0,u,v\) give
\(L_E(w)=u+v\), \(P_5(w)=u^2+uv+v^2\).
Together with the actual first two axis
rows this fixes \(d_v\) uniquely: the second
row gives \(E_v-(u+v)d_v=v^3(v-2u)/12\).
At the seeded row \(x\) the scalar degree-zero
through degree-three equations on \(0,u,v,x\)
have an affine solution \(B+d_xH\), using the
degree-two and degree-three corrections
\(d_x,L_E(x)d_x\). The degree-four scalar
residual gives a linear equation in \(d_x\)
by \(D_5(x)=P_5(x)d_x\). Combine it with the
linear \(A(C-w I)d=0\) equation at \(y\).
Their cross residual is nonzero in every
split role. No division by an unknown
degree-four correction is needed.

If \(x\) has seed zero, its actual scalar input
hull on \(0,u,v,w\) gives
\[
 P_5(x)-(u+v+w)L_E(x)+(uv+uw+vw)=0 .
\]
The \(A(C-xI)d=0\) equation at \(y\) fixes
\(t=d_w\) affine in \(s=d_v\), by the
nonzero cardinal coefficient on \(w\)
and \(w-x\ne0\). The hull equation after
clearing the nonzero \(st\) has degree
at most two in \(s\): the ratios
\(L_E,P_5\) involve only \(1,s^{-1},t^{-1}\),
by the actual seeded \(v,w\) preimages
through degree three. The actual seeded
\(w\)-row \(Ad\) residual, after clearing
\(s\), has degree at most three: its
scalar row has terms in \(1,t,t/s\),
and the affine \(Ad/d\) model has powers
\(-1,0,1\) in \(s\). Its current diagonal
still multiplies \(t\). The padded
five-by-five Sylvester determinant
excludes a common finite root; no assumed
top-degree preservation at a real
specialization is needed.

Both zero-seed checks have 3360 roles
(\(7\cdot6\cdot5\cdot4\) ordered axes,
and four \(y\) choices outside the three
seeded axes). Products at 100279 are
81352 and 58609. The cubic bound above
justifies exact coefficient recovery
from four distinct nonzero \(s\) choices
also avoiding \(t=0\), and all divisions
are checked. Thus all four axes are seeded.

**The all-seeded first geometry.** A zero-seed
physical dead site retained as the earliest
cubic in a two-site block would stay
zero-seeded under this normalization:
only its mate can be sheared using it,
and there is one geometric slot. Therefore
the four seeded axes are original live
rows. The first geometry \(y\) is either
a later copy at one of their clocks or
the unpaired fifth nonzero live.

At a copy of clock \(\mu\) the actual
scalar input consists of the five earlier
distinct clocks \(0,u,v,w,x\) and its
current same-clock column. The fifth-clean
condition fixes the degree-four scalar
pools. Its \(A(C-\mu I)d=0\) removes the
same-clock taps, giving exactly (22).
With the actual cyclic ratios proved
above, the four local prefix/copy
checks of §15.11 apply when \(\mu\) is
proper. The same checks for \(\mu=1\)
now cover 120 roles for each copy pivot
or residual, products
\(3542,11270,29558,8907,95968\).
Only the earlier proper-copy scope
had excluded that unit role.

For unpaired \(y\), its actual fifth
cleanliness gives \(d_y=D_{5,y}=0\)
and the two zero cubic-input reads.
Use the same local \(F=tS_w,G\)
from the four preceding seeded axes
as in §15.12 (\(s,t\) here are written
\(t,z\) there), with \(D=d_x\).
At the actual six-input row \(y\),
the earlier taps are \(J\ell_i(y)-
a_{yy}\ell_i(y)\) for the degree-four
cardinals on \(0,u,v,w,x\).
Eliminating this actual diagonal
from its \(Ad=A Cd=0\) equations
gives \(S_y(D)=s_0+s_1D=0\).
The terms quadratic in \(D\) cancel
because both columns' \(D\)-parts
are on the typed vector \((1,x)^T\).
The same cancellation for the
\(w\)-coordinate bounds the degree
in the third cubic \(z\) of \(s_0\)
by one; also \(s_1\) is linear in
the earlier cubics. Since the
fourth row gives \(q_0=q_1D\),
an actual solution must satisfy
\[
                  H=tz(s_0q_1+s_1q_0)=0.
\]
The uncleared \(q_1\) has exponents
at least \(-1\) individually and
total degree at most one, with
\(q_0\) linear in the earlier cubics;
thus \(H\) is a polynomial of
\(z\)-degree at most three. We
divide by neither \(q_1\) nor a
possible vanishing geometric diagonal.

The exact \(t^3F_2\) boundary factor
of \(\operatorname{Res}_z(F,G)\)
and degree-12 quotient \(N\) are
the ones in §15.12, depending only
on the four-axis prefix. The
[padded quotient](#padded-one-ghost-quotient)
retains any finite actual profile even at \(F_2=0\).
It must kill \(N\) and \(\operatorname{Res}_z(F,H)\).
The shared replay checks the
resultant norm in the monic
\(N\)-quotient on the 1800 distinct
ordered shared five-tuples
(which always contain the numerical
unit), product 44698 at 100279.
This is the same exact quadratic
pseudo-reduction and finite-free
lift; no nonzero cubic cofactor is
assumed at the clean \(y\).

All \(k=4\) possibilities are thus
excluded. Four-late tails with
\(k\le3\) and other masks are
not addressed by this argument.

### 15.24. A passive last-column identity excludes three axes

**Claim.** In the real width-twenty ordinary order-fourteen, twelve-dead mask
with \(m=e=5\) and dead literal origin, suppose \(R=0\), \(i_a=8\), \(i_b=10\)
(and hence four later dead stages). There cannot be exactly three distinct
reflected cubic-active labels. Together with §15.23, this leaves at most two
active labels in this chart. Earlier first-live rows, \(R\ne0\), and other
masks are not addressed.

Use the word crop \(20,\ldots,10\), and the causal normalization of
§15.14. Its operator is \(A_*\), reflected clock \(Y\), seed \(g\),
actual last row \(\beta^T\) at \(r=1-b\), and actual cubic pure \(d\).
Write \(\mathcal S\) for the five distinct shared reflected labels,
\(T_0=\{0\}\cup\mathcal S\), and \(H(X)=\prod_{\xi\in T_0\cup\{r\}}(X-\xi)\).
Throughout \(Jp(x)=\int_0^x p(t)\,dt\). There are seven geometric
coordinates (seed one), with nonzero last-row weights at each shared label
and at \(r\); the three axes and spare have zero raw last-row weights.
Indeed every active label requires a dead site for the cancelled \(R=0\)
block, so the causal shears leave exactly three distinct axes and one
spare \(s\), sharing a geometric clock \(\tau\), with arbitrary seed
\(\gamma\). This includes a three-site block with an axis and both mates.
The only zero clock is the literal reflected origin. All order in the
proof is actual cropped reverse chronology. The forward mark is
\(\lambda_*=c_9\); write \(m_*=1-\lambda_*\).

**1. A nonzero fifth line and the last passive pair.**

Set \(\mathfrak w=\beta^T A_*-(\beta\odot(r-c))^T\), where \(c\) denotes
the reflected coordinates of \(Y\). The paid \(A_*Y^j d\) output tests,
\(0\le j\le2\), kill \(\mathfrak w\) on all three axes. The old five fourth
probes \(\mathfrak w,\mathfrak wY,\beta,\beta Y,\beta Y^2\) run on the actual
\(F_4^-\) pures; they give the one-spare response \(G_\tau\) of §15.14.
For the shifted-column crossing, subtract the unique polynomial of degree
at most two times \(d\) that kills the three axis reads. Do this in the
actual coordinates, using the inverse similarity for the forward pairing.
This adjusted fourth column may have grade five, not four. The mask
\((C-\lambda_* I)(C-(1-\tau)I)\) still costs only \(6+2+5=13\) with
\(V=AQ(c^+)-JQ(c^+)\) of §15.2 and forward clock \(C\). The old nonzero
\(G_\tau\) test (750 roles) therefore kills every geometric fourth read.
The same actual five-by-five crossing of §15.14 at grade five needs only
one numerical mark, not \(i_a=9\): its two shifted tests have grades
at most \(6+2+5\). All its hypotheses hold with row 9 as the sole possible
intermediate contribution. In particular on fifth pures, the geometric
and spare reads are determined by the single linear measurement
\(\delta(f)=f_s-\gamma f_\tau\). If both spare coefficients vanish, the
geometric fifth image is zero.

That geometric image is not zero. If it were zero but the spare
fifth read were nonzero, the fifth crop would fill the three axes
and spare, four directions in the grade-six geometric kernel. Thus
their actual tap columns on geometry have rank at most one by
\(\dim F_6^-=5\). At the first nonorigin geometry \(w\) the tap row is
nonzero, else the exact scalar primitive of \(X(X-w)\) has no input.
At the second distinct geometry \(x\) subtract proportional actual
tap rows, including their seeded scalar inputs. Degree-four exactness
then makes the difference of \(J(\cdot)(x)\) and a multiple of
\(J(\cdot)(w)\) supported on evaluations at \(0,w,x\). The determinant
on \(p=X(X-w)(X-x),Xp\) is \(-w^3x^3(x-w)^3/120\ne0\), as in §15.23.

If the spare fifth read also vanished, the first seeded nonorigin
nonaxis coordinate would need all three distinct seeded axes earlier,
and a clock different from theirs, by the nonzero pinned hull
integrals through degree four. If the fourth crop filled the three
axes, its advanced columns would kill all those axis taps at this
row, contrary to that hull. Otherwise the fourth crop is
\(\operatorname{span}(d,Yd)\), since this two-plane is independent
and the fourth crop is supported on the three axes. The old 840-role
first-clean check (90187, §15.10 and its reuse in §15.23) now applies:
its first three seeded axes have true scalar moments and the affine
\(A_*d/d\) model; the first clean row has its exact five-label
degree-four cardinal weights and zero \(A_*d,A_*Yd\) reads.
Any preceding zero-seed spare has zero \(d\) and contributes neither
marked scalar input nor cubic input to those equations. The check is
local and does not require the old nonzero-\(R\) order.

Let \(P\) denote the passive coordinates, the six geometric coordinates
at \(T_0\) and the spare (omit \(r\)). Choose a fifth pure \(W\) generating
the nonzero passive line, adjusted to have zero axis reads. Write
\(\delta=W_s-\gamma W_\tau\ne0\). The two paid moments
\(\beta^TW=\beta^TYW=0\) give at least three different nonzero geometric
support labels; all nonorigin geometry weights are nonzero, and the
origin and \(r\) pure reads are zero. Thus \(W,YW\) are independent and
fill the passive sixth image, of dimension at most two after the axes.
At the \(\tau\) pair all sixth reads therefore occupy the line of \(W\)
on that pair, but the seed is not on that line. An equal-clock causal
elimination obtains a sixth-clean seeded read by the later mate: use
the earlier mate if its \(W\)-read is already zero (its seed is then
nonzero), or subtract its pure ratio from the later one, transforming
the primitive and seed too. At the clean read \(A_*Y^j d=0,\ 0\le j\le2\)
kills the three individual axis taps by Vandermonde. Degree-five scalar
exactness then needs all four other shared geometric coordinates
earlier: otherwise the hull of zero, the current clock and the available
earlier seeded nonaxis clocks has degree at most five and nonzero
pinned integral. The later of the \(\tau\) mates is thus last in \(P\).
Return now to the normalization before this last temporary elimination.

**2. A common passive-column identity.**

Write \(B=A_*[P,P]\), \(G(p)=p(Y_P)g_P\). Let \(U\) be the polynomial
of degree at most five interpolating \(W\) at the geometric nodes \(T_0\),
so \(U(0)=0\); \(L_j\) denotes the cardinal polynomial at the node
\(j\in T_0\). For every \(\deg p\le5\),
\[
 B G(p)=G(Jp)+q_p(Y_P)W,\qquad BW=q_W(Y_P)W,                 \tag{A}
\]
with \(q_p,q_W\) affine. In fact each actual axis column is, on the
crop, a preimage \(P_2(Y)d\) of grade at most five. The full scalar word
\(p(Y)g\) therefore differs from its passive input by these axis inputs
and a future \(r\) coordinate. Restricting its grade-six primitive
discrepancy and subtracting the true advanced axis inputs gives the
first assertion; the second advances the adjusted pure \(W\) of grade
five. Both use the two-dimensional passive sixth image, not genuine
ordinary adjoint order.

**Later spare.** Here \(\delta e_s=W-G(U)\) and the raw last-column
\(\mathfrak w_s\) vanishes. Indeed every earlier geometric row is
causally zero in column \(s\), any later axis has zero \(\beta\)-weight,
and the final entry \((A_*)_{r,s}=\beta_s=0\). Scalar orthogonality
gives \(\mathfrak w_\xi=\kappa/H'(\xi)\) on geometry in this case,
\(\kappa=\beta_r^2H'(r)\ne0\), just as in §15.5. The paid test
\(\mathfrak w W=0\) yields \(\sum_{\xi\in T_0}W_\xi/H'(\xi)=0\).
The cardinal interpolation formula \(L_\xi(r)=-H'(r)/H'(\xi)\)
then gives \(U(r)=0\); exact scalar degree-five quadrature and
\(\beta W=0\) give \(JU(r)=0\). From (A) and causality of column \(s\),
\(JU=qU\) at all six nodes \(T_0\), for an affine \(q\). The polynomial
\(JU-qU\) has degree at most six and vanishes also at \(r\), so it is
identically zero. At each of \(0,r\), if \(U\) has multiplicity
\(n\ge1\), \(JU\) has multiplicity \(n+1\), since its value vanishes
there and its derivative is \(U\). Thus \(q\) vanishes at both distinct
points, an impossibility for \(JU=qU\) with \(U\ne0\).

**Later geometry \(t\), earlier spare of zero seed.** Now
\(G(L_\tau)=e_t\), \(W_s=\delta\ne0\). The earlier spare component in
(A) gives \(q_{L_\tau}(\tau)=0\), by causality, so the actual diagonal
at \(t\) equals \(JL_\tau(\tau)\). The direct weighted read is
\[
 \mathfrak w_t=\beta_\tau(JL_\tau(\tau)+\beta_r-r+\tau).
\]
There are no later geometries before \(r\), and axes and spare have zero
raw last-row weights. On the other hand the scalar orthogonality identity
of §15.14 gives \(\mathfrak w_t=\kappa/H'(\tau)\) because \(\gamma=0\).
Their difference is a unit in all 150 ordered \(h=1-a,r,\tau\) roles
(product 38403 at the shared prime).

**Later geometry \(t\), earlier seeded spare.** Now
\(p=\gamma U+\delta L_\tau\) satisfies
\(\delta e_t=G(p)-\gamma W\), with \(p(0)=0\).
For every earlier seeded representative (the spare at \(\tau\),
each other distinct geometry), \(p(\xi)=\gamma W_j/g_j\):
at \(s\), for example, \(p(\tau)=\gamma W_\tau+\delta=W_s\).
Thus (A) and the zero earlier entries of column \(t\) give
\[
   Jp(\xi)=q(\xi)p(\xi) \quad(\xi\in\mathcal S)
\]
for one affine \(q\). There is no division by any \(W\) read.
The vector \(p(\xi)\) is nonzero because
\(\sum_{\xi\in\mathcal S}\beta_\xi p(\xi)=\delta\beta_\tau\ne0\).
Two more homogeneous read equations have rows
\[
 \big[\beta_\xi(\xi-\tau)\big]_{\xi\in\mathcal S},\qquad
 \big[b_{i(1-\xi)} JQ(1-\xi)(\xi-m_*)(\xi-\tau)\big]_{\xi\in\mathcal S}.
\]
The first follows from the two \(\beta\) moments. The second is the
actual mark-and-spare masked \(V\) crossing at grade \(6+2+5=13\);
the additional \(L_\tau\) value contributes zero because the row
vanishes at \(\tau\). There is no claimed individual raw tap equality.

Put \(T=q(\tau)\), \(Z\) its slope. In the five unknowns \(p(\xi)\)
the five dynamic rows have entries
\(JL_\eta(\xi)-(T+(\xi-\tau)Z)\mathbf1_{\xi=\eta}\).
Append any three dynamic rows to the two fixed rows. The ten
determinants, homogenized with variable \(H_0\), are cubics
with no \(Z^3\) term: at \([T:Z:H_0]=[0:1:0]\) their
entire \(\tau\)-column is zero. The 9-by-10 coefficient
matrix on the other nine monomials has full row rank at every
100279 split role. The replay tests rank by evaluating at
\((T,Z)=(0,0),(1,0),(2,0),(3,0),(0,1),(0,2),(1,1),(1,2),(2,1)\).
Evaluation is invertible: write the dehomogenized polynomial as
\(a(T)+Z b(T)+Z^2 c(T)\) with degrees at most \(3,2,1\),
respectively, and solve on those three horizontal levels
(equivalently use the two \(Z\ne0\) values at each of \(T=0,1\)).
The exact rank receipts are 600 distinct-mark and 150 equal-mark
roles, pivot products 49155,54779. Over the localized integer
ordered-root algebra, the reduction of the coefficient map is
surjective on each field component, hence the map is surjective
by Nakayama over the localized integers (its cokernel is finite).
Thus its cubics span \(H_0^3\). An actual finite \(T,Z\) would
make every cubic vanish at \(H_0=1\), because the five-variable
system has the nonzero vector \(p(\xi)\), a contradiction.

**Replay guards.** Use the existing split prime 100279 and
finite-free monic ordered-root algebra of the six proper roots.
The two receiver roots are distinct and the five remaining shared
labels include the reflected unit. Reordering the unmarked proper
roots permutes rows/columns or changes determinant signs, but
preserves every rank and scalar nonvanishing, so the 30 ordered
receiver choices and five choices each of spare and mark cover all
components. All cardinal denominators are products of distinct
clock differences; integrals here use denominators at most seven.
The scalar residual in the zero-seed branch lifts by its
multiplication determinant; the seeded branch uses the rectangular
surjectivity above. This completes only the one-spare \(k=3\) case
under the stated chart guards.

### 15.25. Cyclic passive growth closes the two- and one-axis tails

Keep the exact chart of §15.24. With \(k=1\) or \(2\) cubic axes,
there are \(s=4-k\) spares. Write \(P\) for the six nonfinal geometric
coordinates at \(T_0\) and all spares, and \(W,V_6\) for the passive
images of \(F_5^-,F_6^-\). Their dimensions are at most \(s,s+1\):
all \(k\) axis coordinates have independent actual preimages in
\(\operatorname{span}(d,Yd)\) of grade at most four.
The single-mark system of §15.14, with one additive term per spare
as in §15.15, makes the vector of typed differences
\(\delta_j(f)=f_{s_j}-g_{s_j}f_{\tau_j}\) injective on \(W\).
Both shifted tests still cost at most \(6+2+5=13\) after adjustment
to zero on the axes. The raw \(\mathfrak w\) formula sums these same
typed spare contributions.

**Full fifth passive rank.** Suppose \(\dim W=s\). If fifth geometry
is zero, the axes and all spares give four fifth directions in
the grade-six geometric kernel. Their tap matrix there has rank
at most one, and the first two distinct geometric rows contradict
degree-four exactness by the determinant in §15.24.

If \(W\) has a clock eigenvector, the \(\beta\) moment kills its only
possible geometric read. It is supported on spares at one clock.
A causal same-clock shear clears its later nonzero reads,
transforming seed and primitive, without altering their zero raw
outputs. The adjusted actual fifth pure is now the coordinate \(e_j\).
Its raw \(\mathfrak w_j\) and masked \((\lambda_j-\lambda_*)\ell'_j\)
vanish by the grade-six advanced test and the grade-twelve
\(V^T(C-\lambda_* I)e_j\) test, respectively. Remove this coordinate
from the passive set, not from the tableau: compensate its seeded
input by its actual fifth preimage before advancing. Both dimensions
fall by one (the sixth is a cap), the remaining typed differences
are still injective, and the geometric image is unchanged.
Repeat until no clock eigenvector remains. The nonzero geometric
image ensures at least one remaining spare.

Let \(m\le3\) be the number remaining. The sixth cap is \(m+1\),
and \(Y\) is injective on pure passive reads (the origin read is zero).
Put \(K_j=\{w\in W:Y^iw\in W,\ 0\le i\le j\}\). The first step
has codimension at most one by \(\dim(W+YW)\le m+1\). For \(j\ge1\),
\(K_{j+1}\) is the kernel of \(K_j\stackrel{Y^j}{\longrightarrow}
W/K_1\). Thus some nonzero \(w\in K_{m-1}\) gives the cyclic basis
\(w,\ldots,Y^{m-1}w\); a first dependence would make a nonzero invariant
subspace for the diagonal clock and supply an eigenvector.
Likewise \(Y^mw\) adds the last sixth direction. The isomorphism onto
typed differences shows the remaining spare clocks are distinct
and \(\delta_j(w)\ne0\), since \(\delta_j(Y^i w)=\tau_j^i\delta_j(w)\).

With \(B=A_*[P,P]\) and \(G(p)=p(Y_P)g_P\) on the remaining
passive set, the compression (A) now has correction \(q(Y_P)w\),
\(\deg q\le m\), both for \(BG(p)-G(Jp)\), \(\deg p\le5\), and
for \(Bf,\ f\in W\). Each compensated axis and every such \(f\)
has a true grade-five crop preimage before advancing; expressing
\(f\) in the cyclic basis does not lower any word's grade.

Take the last passive physical coordinate \(l\).
If its clock \(\xi\) has no spare, \(G(L_\xi)=e_l\) for the degree-five
cardinal on \(T_0\). The zero typed difference of \(Be_l\) at any
earlier spare pair of clock \(\rho\) forces \(q(\rho)=0\); then at its
geometry \(JL_\xi(\rho)=0\), contrary to the pinned length-four hull.
Otherwise \(l\) is a mate at spare clock \(\tau\). Take
\(W_\tau=\prod_{\rho\ne\tau}(Y-\rho I)w\in W\).
Its only nonzero typed difference is \(\delta=\delta_\tau(W_\tau)\).
Its geometry is nonzero: otherwise \(w\)'s geometry is supported
on at most two clocks, where its two \(\beta,\beta Y\) moments
kill it, contrary to the cyclic span's nonzero geometric image.
Let \(U\) interpolate its geometry on \(T_0\). If \(l\) is the spare,
\(\delta e_l=W_\tau-G(U)\); if it is the geometry,
\(\delta e_l=G(\gamma U+\delta L_\tau)-\gamma W_\tau\), with
\(\gamma\) the spare seed. After applying \(B\), the **combined**
correction \(q(Y)w\) has zero typed difference at every earlier
other pair, so \(q(\rho)=0\) for all \(\rho\ne\tau\). The resulting
correction is an affine multiple of \(W_\tau\), just as in
§15.24. Those three last-column arguments apply unchanged,
including their 150/750 exact tests: the other spare terms are
zero by the typed differences or the invisible-axis tests.

**Lower rank with two axes.** The fifth geometric image cannot
vanish: at the first nonorigin geometry the exact \(A_*d,A_*Yd\)
reads then kill both axis taps, and the remaining scalar hull
of zero, the current clock and up to two spare clocks contradicts
fifth cleanness. Thus the fifth passive image is a nonzero line.
Its fourth image is zero, since otherwise clock advance would
make the line an eigenline, with zero geometry by the \(\beta\)
moment. The fourth crop is now exactly the two axes. Their
actual tap columns and \(D_5\) are proportional passive fifth
reads. Use the first two **distinct** seeded nonorigin passive
labels \(w,x\); the first has a nonzero axis tap by its short
scalar hull. Subtract proportional actual rows, including the
\(D_5\) correction; preceding seeded repeats can only use \(w\).
The remaining evaluations are \(0,w,x\), which contradict the
same two-polynomial determinant.

**Lower rank with one axis.** Let \(u\) be the axis clock and
\(Z=A_*e_u\) with genuine grade-four preimage. The physical
row 18, of distinct clock \(v\), is seeded even after the causal
shears (no earlier same-clock read). Its exact degree-two
primitive of \(X(X-v)\) makes \(Z_v\ne0\). Thus the fourth
passive image \(U_4\) is nonzero.

If \(U_4\) contains a clock eigenvector it has only spare reads
by \(\beta\). Shear it to a coordinate input, now with an actual
grade-four preimage. If fifth geometry is zero, at its first
nonorigin row the two discarded-input taps are zero by their
paid advances (grades four and five), leaving only the two
remaining spare clocks, zero and the current clock in its
fifth-clean scalar hull, impossible. Otherwise the remaining
fifth image is a line with nonzero geometry; the remaining
fourth image vanishes by the eigenline argument just used.
The two omitted actual input columns have fourth preimages
and the same lower-rank two-axis determinant applies.

If \(U_4\) has no eigenvector, it is a line: if it had dimension
two it would equal the fifth image and be \(Y\)-invariant.
So \(U_4=\operatorname{span}(Z)\) and \(W=\operatorname{span}(Z,YZ)\)
on passive slots. The true grades give
\(D_4=\alpha Z,\ D_5=L(Y)Z,\ A_*Z=T(Y)Z\) there, for affine \(L,T\).
At the actual seeded \(v\)-row the inputs \(0,u,v\) give
\(\alpha=u(u-v)(2u-v)/2\ne0\), as in §15.15.

Take \(v,w,x\) the first three **distinct seeded** nonorigin
nonaxis labels. Before the first \(x\), any zero-seed row with
at most three earlier seeded labels has zero scalar pools by
degrees zero to two, hence \(D_4=\alpha Z=0\) there. If there
are four such labels, they are exactly \(0,u,v,w\) with the axis
the only seeded input at \(u\). The marked input
\(X(X-v)(X-w)\) yields both \(\alpha Z\) and
\(u(u-v)(u-w)Z\); the coefficients differ since \(w\ne v/2\)
by the pinned length-two guard. So again \(Z=0\). These rows
give neither marked scalar nor \(Z\) input before \(x\).

For a seeded \(v\) or \(w\) copy before \(x\), pool the nonaxis
columns into \(0,v,w\), retaining the actual axis column
separately even if \(w=u\); pad absent pools by zero.
The old typed degree-three four-input matrix of §15.15, with
\(\alpha\) subtracted in the axis column, is a unit. Its
same-label right sides are identical, so every such copy has
the same individual axis tap \(Z_v\) or \(Z_w\). Their \(A_*Z\)
inputs therefore pool with their scalar inputs; at the first
\(w\) row the \(w\) term still is its actual diagonal.
The first \(v,w\) rows give the same \(D_5,A_*Z\) targets and
the nonzero \(Z_v,Z_w\) in the old 1260-role check.
At the first \(x\) the five physical input types
\(0,u,v,w,x\) solve the exact same typed equations and violate
the checked \(A_*Z\) residual, including its current diagonal
times \(Z_x\). This uses only grades four and five and the
same products (total 27711) in §15.15; there is no new replay.

**Census.** Physical 19 has \(d_u=u^3/6\ne0\) by the true
leading reflected seed and diagonal \(u/2\), so \(k=0\) is
impossible. Every cubic-active label needs a later dead site
under \(R=0\), so \(k\le4\) in the four-late chart of §15.22.
Sections 15.23–25 exclude all four possible values. Thus with
twelve dead weights, pinned \(m=e=5\), dead literal origin
and \(R=0\), the first live row is by stage seven in a real
width-twenty order-fourteen tableau. With \(R\ne0\) the prior
stage-eight limit is unchanged. No other mask or unrestricted
stage-count bound follows.

### 15.26. A causal word fold restricts the noncyclic nonzero-pool tail

**Rank-one folding.** For a lower-triangular order-\(p\) word
tableau let \(z\) be a single-clock vector with zero sum that
annihilates forward words through grade \(p-1-h\). At its latest
physical support \(j\), normalize \(z_j=1\). Let \(D\) drop
coordinate \(j\), and \(S\) fill it by \(z^{\mathsf T}x=0\),
so \(DS=I,\ SD=I-e_j z^{\mathsf T}\). Define
\(\eta^{\mathsf T}=z^{\mathsf T}AS\) on retained columns, and
let \(\ell\) be its last nonzero physical column (use zero if
none). Triangularity gives \(\ell<j\).

If a vector \(v\) supported in rows \(i\ge\ell\) (on any clocks)
annihilates reflected words through grade \(h-1\) and satisfies
\(z^{\mathsf T}v=1\), set \(R_v=I-vz^{\mathsf T}\), \(P=DR_v\).
The reduced tableau has
\[
   \widehat A=PAS=DAS-(Dv)\eta^{\mathsf T},
   \qquad \widehat b^{\mathsf T}=b^{\mathsf T}S,\qquad
   \widehat C=DCS .
\]
The correction is lower triangular by the definition of \(\ell\);
the plain fold \(DAS\) only redistributes a column to earlier
columns. Also \(SP=R_v,\ PS=I,\ R_v\mathbf1=\mathbf1\),
\(z^{\mathsf T}CS=0\) gives \(S\widehat C=CS\), and \(z^{\mathsf T}c=0\)
makes \(\widehat C\) the actual row-sum clock. Since \(S\widehat A=R_vAS\),
lift a word output and expand occurrences
of \(R_v A=A-vz^{\mathsf T}A\). In a marked term the rightmost
mark pairs \(z\) with a genuine forward word, including the
mark's own \(A\). If its grade is below \(p-h\), it dies.
Otherwise the unmarked exterior of the leftmost mark has
grade at most \(h-1\) in an output word of grade at most \(p-1\).
That genuine reflected word kills \(v\). All marked terms
vanish, so the fold preserves word order. No rooted product
or diagonal condition is asserted for the fold.

**Actual clock of the extra fifth direction.** Keep the real
width-twenty order-fourteen, twelve-dead, pinned \(m=e=5\)
dead-origin mask, now with \(i_a=8,\ R\ne0\) and noncyclic
\(F_5^-\). Let \(d=d^-\), \(K_j=\operatorname{span}(d,Yd,\ldots,
Y^{j-3}d)\), and \(T_f\) be the actual suffix pool of §15.6.
All five \(T_d\) reads are nonzero. The quadratic ratio \(T_f/T_d\)
gives \(F_5^-\cap K_6=K_5\); tightness gives
\(F_5^-=K_5+\mathbb Rw,\ F_6^-=K_6+\mathbb Rw\).
Write \(Yw=\tau w+P_3(Y)d\). If \(T_w/T_d=Q_2\), pooling
gives \(P_3=(X-\tau)Q_2\) on five distinct labels, hence
identically. Thus \(z=w-Q_2(Y)d\) has \(Yz=\tau z,\ T_z=0\).
It cannot vanish on the reverse crop through \(i_b\):
its line would be the \(F_6^-\) restriction kernel, invariant
under both advances by causality, contradicting full
\(E_{11}^+\). The same fullness rules out \(Nz\in\mathbb Rz\).

The one forward clock \(\lambda=1-\tau\) belongs to the shared
set by \(F_7^-\) localization. For a pure \(f\), the block
of \(V^Tf\) at a shared clock \(x\), with \(V\) from §15.2, is
\[
 B_f(x)=JQ(x)f_{i(x)}
        +\sum_{i>i_a,\ b_i=0,\ c_i=x}(AQ(c))_i f_i ,
\]
by the zero complete clock pool and the early \(AQ=0\).
The five paid scalar shifts give \(B_d=0\) on every block,
and \(B_z(\lambda)=0\) by one pairing. The five after-\(i_a\)
dead rows cover four proper shared labels (§15.3), so there
is one surplus clock. If a label has no later dead copy,
\(T_z=0\) kills its single crop read by the nonzero live tap.
At a proper label with just one later site and no active
intermediate term, \(B,T\) on the live/dead pair are
independent: \(B\ne0\) by \(JQ(x)\ne0\), \(B_d=0\) and
\(T_d\ne0\). Thus \(\lambda\) must be the surplus. At
surplus zero its one extra site is late and has \(AQ=0\)
(otherwise \(B_z=0\) kills it). At proper surplus with one
intermediate and one later site the intermediate \(AQ\)
is nonzero, by the same independence test.

**The rightmost leakage.** For word annihilators
\(M_j=(E_{13-j}^+)^\perp\), tightness gives \(M_6=F_6^-\)
and \(M_3=K_3\). Also \(M_5=F_5^-\): a plateau \(M_5=M_6\)
would be a nonzero common invariant subspace annihilating
every forward word. As \(YM_4\subset M_5\), the coefficient
of \(Y^2d\) in \(M_4\subset K_5+\mathbb R z\) must vanish;
hence \(K_4\subset M_4\subset K_4+\mathbb Rz\).
Use \(h=4\) if \(z\in M_4\), otherwise \(h=5\).
In either case \(M_{h-1}=F_{h-1}^-=K_{h-1}\).

Apply the fold with \(j\) the latest support of \(z\) and
\(I=\{i\ge\ell:c_i=\lambda\}\). On this clock \(v\) is
orthogonal through reflected grade \(h-1\) whenever
\(b^{\mathsf T}v=d^{\mathsf T}v=0\). The reduced tableau would
have word order fourteen and 19 stages, forbidden by the
[word-only real floor](DIRK-EARLY-GAINS.md#count): at \(q=7\)
the [even count](DIRK-EVEN-TIGHT-BORDERS.md#both-borders-are-necessary)
gives \(8+r_7+r_6=8+7+5=20\), with no mask or endpoint
hypotheses on the reduced method. Therefore
\[
                 z|_I\in\operatorname{span}(b|_I,d|_I).
\]
In particular a latest dead support \(j\) must have \(d_j\ne0\).

Write \(Nz=\alpha z+P_*(Y)d\), with \(\deg P_*\le3\)
(\(\le2\) when \(h=4\)). Then for retained \(i\),
\(\eta_i=P_*(1-c_i)d_i-z_iP_*(\tau)d_j\).
The roots forced by causality are the labels of nonzero
**actual \(d\)-reads at positions strictly after \(j\)**,
not merely after \(\ell\). If the unique live site of
\(\lambda\) is strictly before \(\ell\), the suffix rank
relation implies \(\ell\) cannot itself have clock
\(\lambda\): on the dead suffix \(z\) is proportional to
\(d\) there, making that coefficient zero.

At proper surplus, \(\ell\) must be strictly after the
first post-\(i_a\) site of the block, counting the live site.
Otherwise the relation \(z|_I=u b|_I+t d|_I\) holds on
the entire block. As \(B_z=B_d=0\) and
\(B_b=JQ(\lambda)b_{i(\lambda)}\ne0\), one gets \(u=0\);
then \(T_z=0,\ T_d\ne0\) forces \(t=0\), impossible.
With both proper copies late and the live site before both,
\(\ell\) is strictly between the two copies: if it were no
later than the first copy, those dead reads would be
proportional to \(d\), and \(B_z=B_d=0\) forces the same
ratio at the live site, again impossible by \(T\).
Hence adjacent copies in that ordering are excluded.
More generally neither of the two late dead copies can be
cubic-clean at or after \(\ell\). Such a copy has \(z\)-read
zero by the suffix rank relation; \(B,T\) on the remaining
two sites would have a nonzero kernel vector from \(z\).
Since \(B\ne0\), their \(B_d=0\) and the omitted \(d\)-read
zero would then give \(T_d=0\), a contradiction.

These are necessary placement conditions in the stated
**noncyclic** nonzero-pool chart, not the exclusion of
all \(i_a=8,\ R\ne0\) tableaux.

### 15.27. A weighted clock mask forces at least three later dead rows

**Claim.** Keep the real width-twenty ordinary order-fourteen,
twelve-dead, pinned \(m=e=5\) mask with dead literal origin, and
\(R\ne0\), with the first and second live rows \(i_a,i_b\).
At least three dead rows follow \(i_b\). If exactly three do,
their clocks are distinct and the actual **word** annihilator
\(M_5^-=(E_8^+)^\perp\) has rank three. At each repeated suffix
clock in that case the actual dead cubic is nonzero, and the
two physical input columns have rank two under the two row
reads \(\beta^T,\beta^TA_*\) in the reverse crop.
This is a necessary condition, not exclusion of the three-
or four-late chart. No ordinary reverse order is assumed.

**Actual compressed output and the scalar obstruction.**

Use the reverse crop through \(i_b\), current clock \(r=1-b\),
and its actual last row \(\beta^T\). Its seven scalar labels
are \(\mathcal X=\{0,r\}\cup\mathcal S\) from §15.6, with
five shared reflected labels \(\mathcal S\). For the crop the
actual row integrates words through grade six, by reflected
\(F_7^-\) localization at the unshared \(r\).
Write \(H(X)=\prod_{\xi\in\mathcal X}(X-\xi)\),
\(P(X)=\prod_{\xi\in\mathcal S}(X-\xi)\), and \(\omega_\xi\)
for the exact degree-six cardinal weights integrated to \(r\).

At each shared clock choose the latest reverse physical
coordinate with nonzero raw output coefficient. Add the
earlier output-bearing rows to that coordinate with their
output ratios; use the causal same-clock similarity and
transform the seed. Its new raw coefficient is the chosen
nonzero one, all other raw coefficients at that clock are zero,
and the product with its transformed seed is the original
nonzero \(\omega_\xi\). Normalize this geometric seed to one.
There are seven geometric coordinates, with weight
\(\beta_\xi=\omega_\xi\); every added spare slot has zero
raw last-row coefficient, with seed \(\gamma_s\) and clock
\(\tau_s\). Keep actual chronological indices; no reordering
or identification of individual taps with their pools.
Use \(A_*,Y,g,d\) for the conjugated crop primitive, clock, seed
and actual cubic pure. At the origin and \(r\) the cubic read
is zero by the anchors. Its \(R\ne0\) five-label moment pool,
with the actual last row, gives
\[
                  \beta_\xi\,d_\xi=\Gamma/P'(\xi)
                  \quad (\xi\in\mathcal S),\qquad \Gamma\ne0.
\]

Put \(\mathfrak w=\beta^T A_*-(\beta\odot(r-c))^T\), with
\(c\) the reflected clocks. Its tests on \(p(Y)g\), \(\deg p\le5\),
vanish by the exact scalar word models
\(\int_0^r Jp(x)\,dx=\int_0^r(r-x)p(x)\,dx\).
Therefore the seven pooled \(\mathfrak w\) coefficients satisfy
\[
       \mathfrak w_\xi+\sum_{s:\tau_s=\xi}\gamma_s\mathfrak w_s
                     =\kappa/H'(\xi),\qquad
       \kappa=\beta_r^2H'(r)\ne0 .
\]
The actual last column gives \(\kappa\); no spare is at \(r\).
The \(\beta_r\) and other scalar weights used below are nonzero
by the pinned checks (also tested directly in the fragment).
Exact word reads \(\mathfrak w Y^jd=0\), \(0\le j\le2\), hold:
\(\beta\) acts on \(A_*Y^jd\) and on \((r-Y)Y^jd\), both pure
of grade at most six. With the pooled scalar formula they give,
for every polynomial \(L\) of degree at most two,
\[
 0=\kappa\Gamma
       \sum_{\xi\in\mathcal S}
        \frac{L(\xi)}{H'(\xi)\omega_\xi P'(\xi)}
   +\sum_s L(\tau_s)\mathfrak w_s(d_s-\gamma_s d_{\tau_s}).
 \tag{*}
\]
Thus all possible correction terms are on numerical repeat labels.

If the correction is supported on at most two labels, choose
\(L\) to be their monic hull, including the empty hull.
The first sum is a unit on every split role. The exact replay
at 100279 checks the 30 ordered proper \(1-a,r\), and every
subset of 0, 1 or 2 of the five shared labels, with counts
30, 150, 300 and products 87039, 58626, 72978. All actual
differences and divided weights are checked; the six proper
roots and all monic divisions give the same finite-free
ordered-root lift as §15.6. Permutation of complementary
proper labels just permutes the summands and mask choices.
Hence (*) is impossible with at most two effective repeat
labels. In particular at most two later dead sites are
impossible, and exactly three later dead require three
distinct late clocks, with each individual correction
\(\mathfrak w_s(d_s-\gamma_s d_{\tau_s})\ne0\).
The second factor is the seed/cubic two-by-two determinant
on that pair after normalization. Its nonvanishing is
clock-similarity invariant and in original coordinates it
is a nonzero scalar multiple of the dead cubic (the original
dead seed is zero). The first factor similarly says
\(\beta,\beta A_*\) have rank two when restricted to that
pair; subtraction of \((r-\tau_s)\beta\) does not change rank.
In particular an unweighted spare cannot be the last
nonfinal crop site.

**Removing a third repeat by the grade-five annihilator.**

Use word annihilators \(M_i^-=(E_{13-i}^+)^\perp\).
\(M_6^-=F_6^-\), \(\dim M_5^-\le4\) by strict advance
(no invariant plateau annihilating full \(E_{11}^+\)).
If the rank is four, let \(K_j\) be the cyclic span of \(d\)
as usual. The quadratic pool ratio also holds for **every**
\(w\in M_5^-\), not just the word pure \(F_5^-\).
Indeed \(Nw,Yw\in M_6^-=F_6^-\) by the actual adjoint
advances, hence \(NYw\in F_7^-\). These two true receiver zeros give
both pooled moments and hence the quadratic ratio.
The same one-clock argument of §15.26 now gives
\(M_5^-=K_5+\mathbb Rz\), \(F_6^-=K_6+\mathbb Rz\), where
\(Yz=\tau z,\ T_z=0\) and \(z\) has nonzero crop. This
derivation does not require the word pure \(F_5^-\) itself
to have rank four.

If there are exactly three later dead sites, their labels
are already distinct by (*). At the one-clock \(\tau\), the
geometric \(z\) vanishes by \(T_z=0\), so \(z\) in the
crop is a nonzero multiple of its sole spare coordinate.
The actual \(\mathfrak w z=0\): its advance is in \(F_6^-\),
and multiplication by the clock preserves its eigenline.
Thus \(\mathfrak w_s=0\) at this spare, leaving only two possible
correction labels in (*), impossible. Consequently
\(M_5^-=K_5\) in the three-late chart and \(F_5^-=K_5\).
Also \(F_4^-=K_4\) there (clock advance in \(K_5\)).
Thus at \(i_a=8,\ R\ne0\) the second live row is \(i_b=10\)
or \(11\); at \(11\) the three-late crop has the cyclic
fifths just established. At \(i_a=9\), this subsumes the
older sole- and two-late exclusions (the local tests in
§§15.6–9 are kept for their other uses). The four-late
and the remaining cyclic distinct-three cases are not
excluded here.

### 15.28. The distinct-three-late nonzero-pool tail is impossible

**Claim.** In the real width-twenty ordinary order-fourteen tableau
with twelve dead output weights, pinned \(m=e=5\), dead literal
origin and \(R\ne0\), there cannot be exactly three dead rows after
the second live row \(i_b\). Combined with the weighted mask, at least
four dead rows follow \(i_b\). At \(i_a=8,\ R\ne0\) this
reduces to \(i_b=10\) with row 9 the unique intermediate.
The present local proof only excludes three later dead rows;
§15.34 resolves the four-late case.

Use §15.27: the three later dead clocks would be distinct;
every actual dead \(d^-\) read there is nonzero, and
\(F_5^-=K_5=\operatorname{span}(d,Yd,Y^2d)\), \(F_4^-=K_4\).
Six live rows follow \(i_b\); with exactly three later dead its
index is 11. The prefix in reverse is the actual crop
\(20,\ldots,11\). A shared label is called *matched* below if it
has a later dead copy in that crop (not if an intermediate row
happens to use it). A genuine live seed at any such clock remains
nonzero until any explicit causal shear.

**No early copy.** Let \(U=\{u,v,w\}\) be the first three
nonzero live reflected clocks, and \(P_U\) their monic hull.
The grade-five pure \(\Delta^-(XP_U)=L(Y)d\) has \(\deg L\le2\).
At each of the three seeded live rows, its scalar input is zero
through that row and the primitive discrepancy is
\(-J(XP_U)(t)\) after seed normalization, nonzero by the pinned
length-three check. Thus its \(d_t\) and \(L(t)\) are nonzero.
Any later dead copy *before the fourth live in reverse* has
zero seed and zero earlier marked scalar inputs for this hull;
its actual \(d\ne0\), so its clock is a root of \(L\), outside
\(U\).

If two such early copies occur, they occupy the two clocks
\(\eta,\theta\) outside \(U\). The third late copy is matched to
a label in \(U\), leaving two labels in \(U\) unpaired.
At the two unpaired sites their cubic is the clean output
cofactor. Canceling \((t-\eta)(t-\theta)\) between the quadratic
\(L\) and the shared hull derivative forces the same value
of \(\omega_t P_U'(t)J(XP_U)(t)\) at those two labels.
This is the old §15.8 scalar comparator. Its 360 unit-containing
pair roles gave 11196; the remaining 540 arbitrary pairs,
neither label the reflected unit, give 4950. Thus no two-early
case survives; three are already impossible by distinctness.

If exactly one early copy occurs, its \(\eta\notin U\) is
original row 17 (before third live) or 16 (after third).
Use the **actual** §15.10 one-early typed residual for either
position, not the §15.8 one-match specialization. Its only
ingredients are the local scalar row inputs, \(d_u=u^3/6\),
\(L(\eta)=0\), actual \(d_\eta\ne0\), and the cyclic affine
\(E/d,Ad/d\) and quadratic \(A Yd/d\) models. Concretely the
first three live discrepancy readouts fix the corresponding
values of \(L\); its vanishing at \(\eta\) sets the same
\(d_w=-J(XP_U)(w)/L(w)\) univariate reduction. Before third
live the seed-zero actual row has \(E_\eta/d_\eta=u+v\)
and its typed difference removes its own diagonal; the extra
physical input in the true \(w\)-row is recovered from \(Ad\).
After third live the \(w\)-row is dense and the typed early
row uses the degree-three scalar basis on \(0,u,v,w\).
This is exactly the same Laurent/Sylvester proof; no input
from a later copy nor a paired forward \(B_f\) identity occurs.
The old 2880 proper-\(\eta\) products are
81979, 77485, 71832. The additional unit-\(\eta\) roles
give 720 each and products 60186, 19670, 52385.
Hence there are no early copies at all. The grade-six
fourth-live fit in §15.8 is not used.

**Four initial live rows.** These are now the actual reverse
indices 19–16, at \(u,v,w,x\), with original 20 as origin.
The fourth cubic \(d_x\ne0\): otherwise cyclicity makes this
a genuinely fifth-clean row, so its degree-four cardinal
weights and zero \(Ad,AYd\) determine the two earlier cubics
as in the 840-role contradiction of §15.10 (90187).
Let \(y\) be the fifth nonzero live label.

If \(y\) is matched, exactly two labels of \(u,v,w,x\) are
matched. The two row-\(x\) obstructions of §15.9 apply before
any actual copy, even if its \(y\)-copy lies before the live
\(y\). If one match lies among \(u,v,w\) and the other is
\(x\), the two unpaired initial cofactor reads, true initial
rows, and arbitrary current cubic \(D=d_x\) give exactly the
affine \(R_1\) and quadratic \(R_0\); the old 10800 roles each
already include a possible unit match, with products
29337 and 62216. If both matches lie among \(u,v,w\),
\(x\) and the remaining initial label \(\rho\) are unpaired.
The clean relation \(d_x=(\lambda_\rho/\lambda_x)d_\rho\),
\(\lambda_\xi=\omega_\xi P_{\mathcal S}'(\xi)\), gives the same
mixed-quintic coefficient map of §15.9. In addition to its
accepted proper-match roles, the unit-matched extension
gives \([1440,1440,1440]\) and products
\([62976,62976,76969]\), by the three possible positions of
\(\rho\). These old first-four tests never use the identity
of the fifth live or the chronology after \(x\).
Thus \(y\) cannot be matched.

**Five initial live rows.** Now all three matched labels
are among \(u,v,w,x\). If the first late copy occurs before
\(y\), its live mate is earlier in reverse and both actual
cubics are nonzero. Subtracting the earlier same-clock
cubic ratio clears every actual fifth pure at the copy,
because \(F_5^-=K_5\). The actual causal shear conjugates
the primitive and carries the seed; the copy becomes
seeded and its pure \(Ad,AYd\) reads vanish. This is exactly
the degree-four scalar cardinal and two-cubic-tap test (22)
in §15.11. Its old proper roles and the already accepted
unit-copy roles of §15.23 cover all four placements.
No forward \(AQ\ne0\) assumption is needed for the shear.

Hence all five live rows precede all copies in reverse.
There is exactly one unpaired label \(\rho\) among the
first four, in addition to \(y\). The true six-input row at
\(y\), the clean relation between \(d_y\) and \(d_\rho\), and
the existing cyclic scalar/advance models are now precisely
§15.12. The same Laurent clearing, \(t^3 F_2\) divisibility,
monic degree-12 quotient and [padded retention](#padded-one-ghost-quotient) apply.
The old proper-match roles persist. With the reflected unit
among the three matched labels, the added 2160 roles in
each of the four \(\rho\)-positions give the products
\[
 \begin{array}{c|rrrr}
 \rho&\text{leading}&\text{norm}\\
 u&62188&20234\\
 v&46741&50809\\
 w&76607&7555\\
 x&11352&59507
 \end{array}
\]
at 100279. All are units. These are new clock roles of the
same equations, not a new model or a leading-degree
assumption at an actual real root.

The cutoffs, actual row reconstructions and scalar arguments
here do not use the first-live physical index, a forward
\(AQ\ne0\) premise, a paired forward \(B_f\) row, or any
ordinary adjoint order. The added exact roles use the same
split finite-free ordered-root lift and guarded divisions as
the shared proof. This completes only the exactly-three-later
nonzero-pool case. The four-late stage-eight problem is handled
separately in §15.34.

### 15.29. Local folding in the four-late nonzero-pool chart

Keep the pinned real width-twenty order-fourteen, twelve-dead
\(m=e=5\) mask with dead literal origin and \(i_a=8,\ R\ne0\).
Thus \(i_b=10\) and four dead rows follow it. This section
uses a local crop, not a reduced full order-fourteen tableau.

The three-late proof in §15.28 needs the actual causal reverse
crop and its stage profiles through grade five, with cyclic
fifths, the seven distinct seeded scalar labels and their
exact scalar output weights, and the five nonzero cubic
output pools. Its three seed-zero copies must have distinct
shared clocks and nonzero cubics. In particular the early
hull, true fourth/fifth row solves, first-copy test and
unpaired cofactor equations do not require that a crop
reduction preserves arbitrary grade-six word outputs.
The cubic cofactor and the specific pooled fifth targets
follow from the preserved grade-five model and output pools.

**Cyclic fifth crop.** If two late dead sites \(s<t\) in
reverse share a clock, put \(q=d_s e_t-d_t e_s\). Their seeds
are zero, and each pure through grade five is cyclic, so
\(q\) annihilates all true stage words through grade five.
It is nonzero: by §15.27 the four late sites have at least
three effective repeat labels; for a double block the
other two dead cubics are nonzero and at least one of the
double is nonzero. Drop the latest support \(j\) of \(q\)
using \(D\), and use the causal same-clock fill \(S\) of
\(q^{\mathsf T}x=0\). The local primitive \(DA_*S\)
preserves all retained stage profiles through grade five
by word induction. Its genuine retained output is
\(\beta^TS\); \(SDg=g,\ SDd=d,\ S\widehat Y=YS\) preserve
the scalar weights and all \(T_d\) pools. The retained
double mate is active: if \(d_s\ne0\) delete \(t\), otherwise
delete \(s\) and \(d_t\ne0\). There are exactly three
distinct active dead copies, contrary to the local bank.

If all four late labels are distinct but one dead is
cubic-silent, its zero seed and cyclic fifth reads make
\(q=e_j\) a valid plain fold at that site. At least three
effective labels force every other dead cubic nonzero.
The same local bank gives the contradiction. Hence with
\(F_5^-=K_5\) the four later labels must be **distinct and
individually cubic-active**.

**Noncyclic proper double.** Let the extra actual fifth
direction be the one-clock \(z\) of §15.26, restricted to
the crop. The two late dead reads \((d_s,z_s),(d_t,z_t)\)
are independent. The dead \(d\) pair is nonzero by the
effective-repeat test. If the dead \(z\) pair were
proportional to \(d\), \(B_d=B_z=0\) and the nonzero proper
live coefficient \(JQ(\lambda)\) would force the same
ratio at the live site. Then \(T_z=0\) and \(T_d\ne0\)
would kill the whole crop \(z\), impossible.

With \(q=d_s e_t-d_t e_s\) normalized at its latest support,
take \(v=z/(q^{\mathsf T}z)\), \(R_v=I-vq^{\mathsf T}\)
and \(P=DR_v\); thus \(SP=R_v\). The local primitive
\(P A_* S\) is causal **provided** its rank-one correction
\(-(Dv)q^{\mathsf T}A_*S\) is lower triangular. This holds
if the two copies are adjacent and either their live mate
is later than both in reverse, or its \(z\)-read is zero:
every touched retained row is at least as late as the
earlier adjacent copy, and the last nonzero retained
correction column precedes the deleted support.
The projection commutes with \(Y\), fixes \(d,g\), kills
\(z\), and leaves the output row \(\beta^TS\) genuine
because \(v_r=0\).

True words through grade four lift to \(R_v\) of the old
ones, since \(q\) annihilates the old grades through three.
If \(F_4^-=K_4\) the same holds through five. Otherwise the
only new grade-five primitive term is a multiple of
\(R_v A_*z\): input grade four can have one actual \(z\)
component. In this case \(z\in F_4^-\) and
\(A_*z=\alpha z+P_2(Y)d\), so that correction is still cyclic.
Clock advances commute with the projection. Hence the
reduced fifths are cyclic in either case, and the scalar
and cubic output pools are preserved as before. This gives
the local three-late contradiction under the stated
causality guard, not for arbitrary noncyclic doubles.

**Early scope.** If the noncyclic doubled copies both
precede the fourth nonzero live in reverse, the grade-five
primitive discrepancy of the degree-four hull (zero and
the first three live labels) vanishes at both seed-zero copies.
Their independent pair reads force its extra \(z\) coefficient
and its cyclic coefficient at the doubled label to vanish. That label
therefore is not among those initial live labels. Each
ordinary early copy gives an outside root of the cyclic
quadratic by its nonzero cubic. Two ordinary early copies,
or both doubled copies plus an ordinary early copy, would
give the same two-unpaired-label comparator of §15.28.
Thus if both doubled copies are early, none of the ordinary
copies are early. The adjacent ordering is then covered
by the guarded fold above; **separation by the third live**
(physical 17 dead, 16 live, 15 dead) is not ruled out by this
fold; see §15.32 for a separate obstruction.
These local folds do not exclude the entire all-distinct chart
or change the unrestricted DIRK14 floor.

### 15.30. A whole-suffix rank test at a late reflected unit

By the strengthened §15.26 fold, \(z|_I\) on the whole physical
suffix \(I=\{i\ge\ell\}\) belongs to the restriction of the actual
opposite word-row space through grade \(h-1\); otherwise an
annihilating \(v\) on \(I\) would give the forbidden word fold.

Consider the pinned \(i_a=8,i_b=10,R\ne0\) chart of §15.29
in which the four late labels are distinct: three proper
shared reflected clocks and unit (original zero). Row 9
has the missing proper clock. Suppose the actual word
annihilator \(M_5^-\) has rank four, even if \(F_5^-\)
itself is cyclic. Use the genuine single-clock \(z\) from
§15.27. The surplus proof of §15.26 applies to it because
it is in \(M_6^-=F_6^-\) and its actual \(B_z=0,\ T_z=0\).
Its clock must be reflected unit; its read at the late
unit dead site \(s_0\) is nonzero (otherwise the live
unit tap would kill the crop by \(T_z=0\)).
The unit geometric read is zero after output normalization
by \(T_z=0\), and \(\mathfrak w z=0\) makes the unit spare
correction zero. Therefore all three proper dead cubic
reads are nonzero by the two-label mask of §15.27.

Use \(h=4\) when \(z\in M_4^-\), otherwise \(h=5\);
as in §15.26, \(M_{h-1}^-=K_{h-1}\). The whole-suffix
test now reads
\[
 z_i=b_i q(Y_i)+d_i p_0(Y_i)\quad(i\ge\ell),\qquad
 \deg q\le h-1,\quad \deg p_0\le h-4 .
\]
Thus \(h-3\) distinct active proper dead labels in that
suffix force \(p_0=0\). If \(s_0\) is still in the suffix
this contradicts \(z_{s_0}\ne0\); otherwise \(h\)
distinct off-unit live labels there also force \(q=0\),
contradicting \(j>\ell\).

There are three active proper dead and five off-unit
live rows after 10. Thus \(\ell\ge13\) when \(h=5\):
with \(\ell\le12\) at most one row after 10 is omitted,
leaving two active proper dead, and if \(s_0\) is omitted
all five off-unit live remain. For \(h=4\) analogously
\(\ell\ge14\): with \(\ell\le13\) at most two are omitted,
leaving one active proper dead, and if \(s_0\) is omitted
at least four off-unit live remain. If the latest support
\(j\) is \(s_0\), at most \(h-4\) of the three proper
active dead remain in the suffix, so at least \(7-h\)
are strictly before \(\ell\), hence before \(s_0\).
These are support restrictions in this rank-four distinct-unit
case, with no all-lives-first assumption and no chart closure.

### 15.31. A signed first-receiver mask excludes one proper triple

Keep the pinned real width-twenty mask of §15 with \(i_a=8\).
The two excess occurrences among the seven preceding dead
rows cannot both be at a single proper shared clock \(\mu\) if
either \(\mu\) is not the first nonzero forward clock or
\(F_4^+=\operatorname{span}(d,Cd)\), with \(d=d^+\).
There is no numerical order hypothesis or late-inventory
hypothesis. Only the stated early proper-triple scope is used.

**Signed mask identity.** In an actual crop with seed \(\mathbf1\), let
\(\beta^{\mathsf T}\) be its last row at clock \(a\), with
scalar pools \(\omega_\xi\) on the clock hull \(H\).
The row \(\mathfrak w=\beta^{\mathsf T}A-
(\beta\odot(a-c))^{\mathsf T}\) has clock sums
\(\kappa/H'(\xi)\) when the paid scalar tests give
\(\deg H-1\) zero moments. Here \(\kappa\) is set by the actual
last column. If a paid mask \(L\) kills all repeats and leaves
three proper singleton labels \(B\) from a nonzero cubic
cofactor \(\Gamma/P'\), \(P=L P_B\), its remaining test is
\[
       \sum_{\xi\in B}\frac{1}{U_\xi P_B'(\xi)}=0,\qquad
       U_\xi=\omega_\xi H'(\xi).
\]
The singleton weights must be nonzero. For
\(H=X(X-a)L P_B\), put \(e_\xi=U_\xi/P_B'(\xi)\).
They are the three-node interpolatory weights for the signed
density \(t(t-a)L(t)\) on \([0,a]\). For the evaluation matrix
\(V\) of \(1,X,X^2\) on \(B\), the inverse bottom-right entry
of \(G=V^{\mathsf T}\operatorname{diag}(e)V\) is the
displayed sum: the last row of \(V^{-1}\) is \(1/P_B'(\xi)\).
The same entry is \((M_0M_2-M_1^2)/\det G\), where \(M_k\)
are the signed moments, since interpolation is exact through
degree two. This identity needs no sign assumption.

**Actual first receiver.** Its six scalar labels are
\(0,a\) and the four proper shared clocks, with hull
\(H=X(X-a)P\), by §§15.1–2. All seeds are one. The true
\(F_6^+\) is dead, so \(\beta\) integrates word inputs through
grade five. The proper cubic pools annihilate powers zero
through two (the origin and current cubic vanish), hence
are \(\Gamma/P'(\xi)\). They are nonzero if the first
nonzero clock \(u\) is unpaired, since \(d_u=u^3/6\) and its
cardinal weight is nonzero. Under cyclic fourths, the
grade-four discrepancy of \(X(X-u)(X-v)\) at the first two
distinct nonzero clocks \(u,v\) instead gives nonzero
\(d_u,d_v\) by its exact primitive and the guard below;
at least one is unpaired.

For this crop the five scalar \(\mathfrak w\)-tests through
degree four are paid by \(\int_0^a Jp=\int_0^a(a-t)p\),
and \(\kappa=\omega_a^2H'(a)\). The test
\(\mathfrak w(C-\mu)d=0\) uses inputs through grade five
and kills the entire proper triple. The origin and current
reads of \(d\) are zero. At each proper singleton the
contribution is
\(\kappa\,\Gamma\,(\xi-\mu)/(H'(\xi)\omega_\xi P'(\xi))\),
so the test reduces to the signed mask identity. For
\(L=X-\mu\) and \(r=\mu/a\), its determinant is
\[
       M_0M_2-M_1^2
       =\frac{a^{10}}{3600}(5r^2-5r+1).
\]

One residue proves every required nonvanishing. The proper
clocks are roots of \(D(X)\equiv4(X-3)^6\bmod5\), with
leading coefficient \(429\) a unit. At any place of the
splitting field over 5 they are integral and reduce to 3.
Thus \(u-2v,v-2u\) and \(5r^2-5r+1\) are nonzero. For
any proper singleton or the current label \(a\), the
cardinal numerator has the form \(J(X\prod_{i=1}^4(X-x_i))(a)\)
with all \(x_i\) proper. In five times this integral only
the denominator-five term survives modulo the place: its
value is \(-(\sum_i x_i)a^5\ne0\). All actual hull derivatives
are nonzero. This gives \(\kappa\ne0\) and nonzero singleton
weights, and the signed test contradicts the determinant
without a split replay.

### 15.32. The early interleaved proper double is impossible

Keep the pinned \(i_a=8,\ i_b=10,\ R\ne0\) chart of §15.29
with noncyclic fifths and both copies of a proper doubled
label \(\tau\) before the fourth nonzero reflected live.
The remaining interleave \(17\) dead \(\tau\), \(16\) live,
\(15\) dead \(\tau\) is impossible. This excludes only the
both-early placement, not all proper doubles or all four-late
layouts.

Normalize the live seeds by diagonal similarity in the reverse
crop, with actual primitive \(N\), clock \(Y\), and seed \(g\).
Let \(U_3=\{u,v,w\}\) be the first three nonzero live
clocks at physical \(19,18,16\), and let \(s,t\) be the
two \(\tau\)-dead sites. At \(s,t\) the reads of \(d,z\)
are independent by §15.29, and \(F_j^-=K_j+\mathbb Rz\)
for \(j=5,6\), with the extra direction at \(\tau\).
Write
\[
 P_4(X)=X\prod_{x\in U_3}(X-x),\qquad
 \Delta(p)=Np(Y)g-(Jp)(Y)g,\qquad Jp(x)=\int_0^x p .
\]
The true grade-five \(\Delta(P_4)\) vanishes at both dead
sites because every available seeded input is a root.
Hence \(\Delta(P_4)=L_2(Y)d\), \(L_2(\tau)=0\), with
\(\deg L_2\le2\). At each \(x\in U_3\), \(L_2(x)d_x=-JP_4(x)\ne0\)
by the pinned length-three integral of §13.

**Actual probes at the live mate.** It suffices to consider
either the fourth or fifth nonzero live in reverse. For a fourth
mate there are no ordinary copies before it, by §15.29.
For a fifth mate put \(U_4=U_3\cup\{x_4\}\), with \(x_4\)
the fourth live, and \(P_5=(X-x_4)P_4\). No ordinary copy is
before the fourth live. The same hull and independence now
give \(\Delta(P_5)=L_3(Y)d\) with \(\deg L_3\le3\),
\(L_3(\tau)=0\), and \(L_3(x)d_x=-JP_5(x)\ne0\) for
\(x\in U_4\) (length four in §13). If the first ordinary
copy precedes the fifth live, its live mate is among \(U_4\).
Both cubics are nonzero, at the dead copy by the three-effective-
label mask of §15.27. Subtract the earlier live coordinate
times the cubic ratio, conjugate the primitive and carry
the seed. This causal same-clock shear makes the copy
seeded and kills all its \(F_6^-\) reads, since the cubic
is cleared and \(z\) has clock \(\tau\). But its actual
\(\Delta(P_5)\) is minus the nonzero hull integral times
its new seed: the earlier seeded numerical labels and
the current seeded copy exhaust only \(0,U_4\).
This contradiction puts both ordinary copies after the
fifth live.

In either case let \(U=U_3\) or \(U_4\), so the true input
prefix at the \(\tau\)-live has seeded labels \(0,U,\tau\)
and just the two extra seed-zero \(\tau\) copies. For
\(k=0,1\), interpolate \(f_k\) of degree at most \(|U|+1\)
on these numerical labels, with zero at \(0,\tau\) and
\(f_k(x)=x^k(x-\tau)d_x\) at \(x\in U\).
The physical columns \(f_k(Y)g,\ Y^k(Y-\tau)d\) agree on
the entire prefix, including the dead copies and current
diagonal. Thus the word pure
\[
             NY^k(Y-\tau)d-\Delta(f_k)\in F_6^-
\]
vanishes at both dead copies and reads \(Jf_k(\tau)\) at the
live mate. The two terms cost at most \(5+k\) and \(|U|+2\),
respectively. Independence at \(s,t\) kills the entire
\(\tau\)-fibre of this pure, so \(Jf_k(\tau)=0\). If \(W_x\)
are the cardinal integral weights to \(\tau\) on \(0,U,\tau\),
the two null moments give
\[
 W_x(x-\tau)d_x=\frac{q(x)}{\prod_{y\in U\setminus\{x\}}(x-y)}
 \quad(x\in U),\qquad \deg q\le |U|-3.
\]
The weights used below are nonzero by the respective exact
checks, so \(q(x)\ne0\) at each \(x\in U\).

**Fourth mate.** The constant \(q\ne0\) and the affine
\(L_2/(X-\tau)\) give \(\sum_{x\in U_3} W_x JP_4(x)=0\)
by the leading three-node divided difference. Interpolate
\(JP_4-(X-\tau)P_4/5\), which is degree at most four, and
subtract the current cardinal contribution. With
\(I=\int_0^\tau(\tau-t)P_4(t)\,dt=\int_0^\tau JP_4(t)\,dt\)
the condition is
\[
                (6/5)P_4(\tau)I=(JP_4(\tau))^2 .
\]
At a place above 5 the proper roots are integral and all
reduce to 3, as \(D_6\bmod 5=4(X-3)^6\) with unit leading
coefficient. The cardinal numerators are monic degree-four
integrals to \(\tau\); multiplying by 5 leaves only
\(\tau^5\ne0\) in the residue field, so all the weights
are nonzero (no reduction of their denominators is needed).
Likewise \(5JP_4(\tau)\equiv\tau^5\), while \(5I\) is integral
(the denominators are \((j+1)(j+2)\), \(j\le4\)).
As \(U_3\) contains a proper root, \(P_4(\tau)\equiv0\).
Multiplying the displayed condition by 25 therefore gives
zero on the left and \(\tau^{10}\ne0\) on the right.

**Fifth mate.** Now \(q(X)=A+BX\). The affine and quadratic
ratios \(L_2/(X-\tau)\) on \(U_3\) and \(L_3/(X-\tau)\) on
\(U_4\) give their leading divided differences
\[
  0=\sum_{x\in U_3}\frac{(x-x_4)W_x JP_4(x)}{q(x)},
  \qquad
  0=\sum_{x\in U_4}\frac{W_x JP_5(x)}{q(x)} .
\]
Indeed the cubic moment cofactor cancels the derivatives of
the two hulls on \(U_4,U_3\); their derivative ratio on
\(U_3\) is \(x-x_4\). Clearing each product of \(q(x)\)
gives binary homogeneous forms of degrees two and three.
Their three and two shifted rows in degree four give a
five-by-five determinant. A common projective root would
kill all five rows by evaluation, including at infinity.

The shared exact replay at \(100279\) tests the 15 unordered
choices of the four proper shared labels, each of four
proper \(\tau\)'s, and each of four \(x_4\)'s. The other
label is reflected unit. Thus 240 determinant factors give
product \(89767\); the scalar weight factors over the 60
shared-set/mate roles give \(88877\). Every node difference,
integral denominator and required weight is a unit on
the split residue roles. The monic ordered-root algebra
as in §15.6 lifts the determinant obstruction to every
actual real clock choice: interchanging the two omitted
proper labels, or permuting \(U_3\), changes no test.

### 15.33. Two proper-triple restrictions from a fourth-profile mask

Keep the proper triple at the first receiver of §15.31.
If a true \(f\in F_4^+\) is constant on its three early \(\mu\)
sites, then \(T_f(\xi)=\omega_\xi f_\xi=G_1(\xi)/P'(\xi)\)
on the four proper labels by the paid \(\beta f,\beta Cf\)
tests. The actual \(\mathfrak w f=0\) test uses input grade
at most five and has no contrast term at the triple. Thus
the interpolant \(q(\xi)=G_1(\xi)/U_\xi=f_\xi/[\xi(\xi-a)]\)
has degree at most two, where \(U_\xi=H'(\xi)\omega_\xi\ne0\)
by the same proper cardinal guard as §15.31, also at \(\mu\).
The weights \(U_\xi/P'(\xi)\) integrate degrees through three
against \(t(t-a)\) on \([0,a]\). Applied to \(q, Xq\), their
sums vanish because \(G_1,XG_1\) have degree at most two.
Hence \(q\) is a multiple of the degree-two orthogonal
polynomial \(X^2-aX+a^2/5\). Equivalently
\[
             f_\xi=c\,\xi(\xi-a)g(\xi),\qquad
             g(X)=5X^2-5aX+a^2.                           \tag{24}
\]
For distinct proper \(x,y\) the comparator
\[
 N(x,y)=x^2(x-2y)(y-a)g(y)-y^2(y-2x)(x-a)g(x)
\]
is nonzero. The exact polynomial \(N/(x-y)\) has value \(a^5\)
at \(x=y=a\) (first put \(y=a\)). At a place over 5 all proper
clocks reduce to 3 by §15.31, so this quotient is a unit.
There is no division by a colliding residue.

**Both repeats before the third nonzero clock.** The only
case not already excluded by §15.31 has \(\mu\) first. Let
\(v\) be the second distinct nonzero clock and \(e=AC^3\mathbf1-
C^4\mathbf1/4\). The actual grade-four discrepancy of
\(X(X-\mu)(X-v)\) is \(f=e-(\mu+v)d\) by the exact second
primitive. Its marked input vanishes through every \(\mu\)
site and the first \(v\). Thus \(f\) is constant on the
triple and reads \(t^3(t-2t')/12\) at \(\mu,v\) (opposite
label \(t'\)). Equation (24) requires \(N(\mu,v)=0\),
contradicting the guard. No cubic-pool assumption is needed.

**Zero cubic pools in the distinct proper-plus-unit tail.**
Assume instead \(i_b=10,R\ne0\), three different proper later
dead clocks and one reflected unit, with all first-receiver
proper forward cubic pools zero. Then the four forward
cubic values on the dead \(\mu\)-block cannot all be
distinct and nonzero.

Indeed the first nonzero clock is \(\mu\), and \(d\) vanishes
on the other early sites and on all lives. Each proper
post-first-live dead site is alone at its clock and has
nonzero \(d^-\): for row 9 use its unmatched live \(T_{d^-}\)
and proper \(B_{d^-}=0\), for the others §§15.29–30.
The five paid clock shifts of \(d^{\mathsf T}d^-\) therefore
kill \(d\) at those proper sites outside \(\mu\). At zero
the only possibly nonzero read is the late unit dead; use
its active reverse cubic in the cyclic case, or the true
unit line \(z\) of §15.30 with \(z^{\mathsf T}d=0\).
So the forward cubic is supported entirely at \(\mu\).

If the four dead values \(d_i\) were distinct and nonzero,
the weights \(w_i=d_i d_i^-\), not all zero, would be
barycentric on those four values by the true rooted
\(d,d^2,d^3\) pairings. For \(f=e\) or \(f=Ad\), the two
true rooted products \(df,d^2f\) give \(\sum w_i f_i=
\sum w_i d_i f_i=0\). These are paid: the largest forward
grade is ten, and for any such input \(h\),
\[
 (d^-)^{\mathsf T}h=b^{\mathsf T}Y^2Ah-b^{\mathsf T}Y^3h/3=0
\]
by integration by parts on its scalar model
(\(Y=I-C\)); both costs are at most thirteen.
The two barycentric tests make \(f\) affine in \(d\)
on the four sites, by killing its cubic then quadratic
interpolation coefficient. Subtracting its slope times
\(d\) makes each fourth profile constant on the early
triple, so (24) applies to these two adjusted profiles.

If the first repeat precedes the third distinct nonzero
clock \(w\), the marked hull used above identifies the
slope of \(e\) as \(\mu+v\) using the distinct two cubic
values. This again requires \(N(\mu,v)=0\). Otherwise
the row at \(w\) has exactly \(0,\mu,v,w\) as inputs.
Since \(d_v=d_w=0\), the true cardinal rows give
\[
 e_v=v^3(v-2\mu)/12,\quad
 a_{v\mu}=-v^3/[6\mu(\mu-v)],\qquad
 a_{w\mu}=\frac{w^3(2v-w)/12+e_w}{\mu(\mu-v)(\mu-w)} .
\]
The actual \(Ad\) reads are \(a_{t\mu}d_\mu\) at \(t=v,w\).
Equation (24) for the two adjusted profiles gives
\(a_{w\mu}e_v=a_{v\mu}e_w\). Substituting
\(e_w/e_v=w(w-a)g(w)/[v(v-a)g(v)]\) reduces it to
\(N(w,v)=0\), again impossible. A zero or equal-pair
forward cubic remains possible under this test; later
repeat branches are not excluded in general.

### 15.34. The grade-seven hull excludes four later nonzero-pool copies

Keep the real width-twenty, twelve-dead, pinned \(m=e=5\)
dead-origin mask. If \(R\ne0\), at least five dead rows
follow the second live row, so \(i_b\le9\); the actual
retap (21) then gives \(i_a\le7\). The conclusion for
\(i_a\) holds for \(R=0\) as well by §§15.22–25. The
argument concerns only this pinned mask and does not change
the unrestricted DIRK14 stage interval.

Use the actual reverse notation \(N=A^\mathsf T,\ Y=I-C,\ g=b\),
\(d=d^-\), and \(K_j=\operatorname{span}(d,\ldots,Y^{j-3}d)\).
The causal prefix **strictly before** the reflected receiver
\(r=1-b\) has seeded labels \(0,S\), where \(S\) contains
the unit and four proper Lobatto labels. Each label has
one genuinely seeded site. All other sites in the prefix
are dead at shared labels. Here an *active repeat* means
a numerical label with a nonzero actual reverse cubic at
some later dead site, not the forward \(AQ\)-activity
convention of §15.3. There are at least three such labels:
in the test of §15.27 a block with all dead cubics zero
has \(d\) proportional to \(g\) and cannot correct the
weighted moment. Write \(\omega_x\) for the actual scalar
cardinal weights to \(r\) on \(0,r,S\) from §15.3. In the
raw receiver row its seeded weighting, divided by the
receiver seed, is exactly this scalar pool.

Set \(P_S=\prod_{x\in S}(X-x)\), \(H=XP_S\),
\(C_x=JH(x)\), \(Jp(x)=\int_0^x p\), and
\(\Delta(p)=Np(Y)g-(Jp)(Y)g\). The true seventh pure
\(\Phi=\Delta(H)\) reads \(-(JH)(Y)g\) throughout the
prefix: \(H(Y)g\) is identically zero on its actual
physical inputs including all diagonals. All \(C_x\ne0\)
by the pinned length-five check of §13. The literal
reflected origin is a zero read of each pure (see §13),
and actual \(F_7^-\) localizes away from the unshared
receiver \(r\), independently of cyclicity (§15.1).
The [tight word borders](DIRK-EVEN-TIGHT-BORDERS.md)
give \(f_6^-=5,\ f_7^-=7,\ M_6^-=F_6^-\) and full
\(E_{11}^+\). The five nonzero cubic pools make \(K_7\)
dimension five.

**One-clock rank-four case.** If \(\dim M_5^-=4\), use
the actual one-clock \(z\) at \(\tau\) from §15.27,
with \(T_z=0\) and nonzero restriction to the prefix.
Its advance \(Nz\in M_6^-=F_6^-\) is a true word pure
even when \(z\notin F_5^-\). The pool identity separates
\(z\) from \(K_7\). At an active repeat off \(\tau\), a
combination of \(K_7,z\) with zero dead read has zero
live read on that label; \(\Phi\) does not. Hence
\(F_7^-=K_7+\mathbb Rz+\mathbb R\Phi\).

Suppose there are exactly four later dead stages. If there
are three active labels, let \(p\) be their cubic hull and
\(v=p(Y)d\). Then \(v\) is zero at every later dead site,
including any silent copy. If there are four active labels,
they are distinct, and \(\tau\) has a unique dead copy
\(s\) with \(z_s\ne0\): otherwise \(T_z=0\) and the
nonzero live tap kill its whole prefix. Take \(p\) to
mask the three active labels other than \(\tau\), and
\(v=p(Y)d-[p(\tau)d_s/z_s]z\). This is again zero at all
later dead sites. In both cases \(Nv\in F_7^-\).

Let \(f\) have degree at most five and satisfy \(f(Y)g=v\)
on the entire true prefix (interpolate the ratio of live
read to seed, with \(f(0)=0\)). If \(a_0,a_1\) are the two
unmasked labels, the actual pools of \(v\) are
\(p(x)T_d(x)=g_{i_b}\omega_x f(x)\). The cubic cofactor
after dividing by \(g_{i_b}\) is \(\Gamma/P_S'(x)\)
with \(\Gamma\ne0\), by the four null moments. Thus
\[
 f(a_i)/\Gamma=1/[\omega_{a_i}(a_i-a_{1-i})]\quad(i=0,1),
 \qquad f=0\ \hbox{at the other scalar nodes}.
\]
No individual repeated raw tap has been identified with
its pool. The genuine \(Nv-\Delta(f)\in F_7^-\) reads
\(Jf(Y)g\) on the prefix. Its dead reads force the
\(K_7\) coefficient to vanish at both of any two masked
active labels \(x,y\ne\tau\). The two live reads then give
\[
                           Jf(x)C_y-Jf(y)C_x=0.              \tag{26}
\]
The shared exact replay below excludes this cross-product
for every two-unmasked role and every comparator pair
among the other three labels. This excludes rank four
including the hidden extra fifth, either duplicated or
distinct, and whether or not one copy is silent.

**Four distinct active labels.** This part does not assume
cyclicity. Write \(U\subset S\) for the four active labels
and \(\psi\) for the unpaired one. \(K_7\) is injective on
the prefix, by the nonzero cubics on the four dead sites
and the nonzero pool at the unpaired live. As above
\(\Phi\) is independent of it on the prefix, so \(F_7^-\)
has prefix rank at least six. Restrict \(F_6^-\) to the four
later dead sites; \(K_6\) has rank four there. Take a
nonzero \(\nu\) in its one-dimensional kernel. If \(\nu\)
vanished on the whole prefix, \(Y\nu,N\nu\) would be in
the same at-most-one-dimensional prefix kernel of \(F_7^-\),
by causality. This common invariant line annihilates the
forward seed (since \(\nu\) is pure), contradicting
full \(E_{11}^+\). Thus \(\nu\) has a nonzero prefix.

Interpolate \(f\) of degree at most five with \(f(Y)g=\nu\)
through the prefix, \(f(0)=0\) at the pure origin.
At the unshared receiver, \(\nu\) and \(N\nu\) vanish
by the actual grade-seven localization, so its exact
row gives \(\sum_{x\in S}\omega_x f(x)=0\), with
zero current \(\nu\)-contribution. The \(F_7^-\) kernel
on the four dead axes has dimension three. It contains
\(\prod_{x\in U}(Y-x)d\), a nonzero column at the unpaired
live and zero on all four paired live sites. Hence the
kernel's projection to the four paired live sites has
dimension at most two. Dividing each live read by its
nonzero seed, this projection contains
\[
                             f,\ Xf,\ Jf,\ JH\quad\text{on }U
\]
from \(\nu,Y\nu,N\nu-\Delta(f),-\Phi\), respectively.

If \(f|_U=0\), the balance also kills \(f(\psi)\), which
is impossible. If \(f|_U\) is supported on just \(\rho\),
the balance gives precisely the two-unmasked interpolant
for \(\rho,\psi\) up to a nonzero factor. The two-dimensional
projection forces \(Jf\) proportional to \(JH\) at the
three zero reads of \(f|_U\), contradicting (26).
Otherwise \(f,Xf\) are independent on \(U\). Thus
\(C_x=q(x)f(x)\) there for \(q(X)=A_0+B_0X\), and \(Jf/f\)
is affine. In particular every \(q(x),f(x)\) on \(U\) is
nonzero. For the degree-five cardinal \(L_x\) on \(0,S\)
put \(G_{yx}=J(L_x-(\omega_x/\omega_\psi)L_\psi)(y)\).
The balance gives \(f=\sum_{x\in U}(C_x/q(x))
(L_x-(\omega_x/\omega_\psi)L_\psi)\). The two leading
divided differences for \(Jf/f\), with multipliers \(1,y\),
give after clearing \(\prod_{x\in U}q(x)\) the quartics
\[
 {\cal F}_k(A_0,B_0)=
 \sum_{x,y\in U}
   \frac{y^k C_x G_{yx}}{P_U'(y) C_y}
   (A_0+B_0y)\prod_{t\in U\setminus\{x\}}(A_0+B_0t)=0,
 \quad k=0,1,\quad P_U=\prod_{x\in U}(X-x).
\]
The four shifts of each form in degree seven make an
eight-by-eight determinant. A common projective root kills
all rows by its nonzero monomial vector, including at
\(A_0=0\) or \(B_0=0\).

**Shared exact guard and chronology.** The
[1237 replay](dirk14-twelve-dead-four-label-lobatto-replay.py)
uses the already split proper roots of §13 and the 30
ordered roles \(1-a,r\). For (26) there are \([540,360]\)
comparisons in the two-unmasked proper/proper and
proper/unit cases, with products \([797,528]\) and
weight guard products \([1103,1098]\). For the eight-by-eight
matrix the proper/unit unpaired counts are \([120,30]\)
and products \([362,7]\). All required cardinal differences,
\(JH\) values and weights are units in the split components;
the integrals use denominators at most seven. The monic
ordered-root algebra of §13 lifts each nonzero determinant
or cross-product to every actual real role. No sampling,
numeric clock ordering, or finite-root assumption is used.

The ordinary nonzero-pool mask already requires four
later dead stages by §§15.27–28. If there were exactly
four, rank four is excluded above; rank three forces
\(F_5^-=K_5\). A duplicate or silent copy then folds, with
no first-live index assumption, to the three-distinct-active
local crop of §§15.28–29. Precisely, at a doubled clock
use \(d_s e_t-d_t e_s\) at its latest support, or at an
isolated silent copy use \(e_s\); the scalar/cubic pools
and the actual profiles through grade five are preserved.
The weighted mask leaves the three retained distinct
copies active. The four distinct active case was just
excluded without cyclicity. Thus at least five dead rows
follow the second live. The six later live rows and
(21) now give the stated chronology.

**The lower chronology.** All five shared labels must occur
before the first live row by the actual missing-label hull
of §15.2, so \(i_a\ge6\). If the omitted label is proper,
the degree-five marked input
\(X(X-a)\prod_{\xi\in\Lambda,\ \xi\ne\lambda}(X-\xi)\)
(with \(\Lambda\) the four proper shared forward clocks)
would vanish at every physical input through the current
row; \(F_6^+\) is dead, so its actual integral to \(a\)
would vanish. Five times that integral reduces at a place
above 5 to its degree-four coefficient times \(a^5\),
nonzero because the coefficient is minus a sum of four
proper roots all reducing to 3. Literal zero is already
present. If \(i_a=6\), the five predecessors are singleton
shared labels and the current \(a\) is also a singleton.
The first proper site is physical 2, with \(d^+_2=u^3/6\ne0\)
by the exact second primitive and \(u=c_2\ne0\).
Its scalar cardinal coefficient is nonzero by the
proper-node guard of §15.31, so the first receiver's
cubic cofactor is nonzero. Apply the same signed test of
§15.31 with any proper \(\mu\) as an artificial mask
\(L=X-\mu\); the paid \(\mathfrak w L(C)d^+=0\) has
only singleton reads. Its Hankel determinant is nonzero
by the same residue, excluding \(i_a=6\). Hence the only
possible first-live physical row is **seven** in this
pinned mask. This is not an existence assertion.

### 15.35. The sole early repeat excludes the pinned twelve-dead family

Keep exactly the pinned \(m=e=5\) dead-origin mask. By
§15.34 the first live row is necessarily seven. Its six
dead predecessors contain all five shared numerical
labels by §15.2, so exactly one label repeats once,
either a proper \(\mu\) or zero. The following argument
excludes both and uses no later placement or \(R\) hypothesis.

Write \(a\) for this first live clock and \(\Lambda\) for
the four proper shared forward labels. Work in the true
forward prefix through row seven with \(d=d^+\),
\(e=AC^3\mathbf1-C^4\mathbf1/4\), output row \(\beta\),
and the signed scalar row \(\mathfrak w\) of §15.31.
All scalar seeds are one; \(F_6^+\) is dead, so the
receiver integrates inputs through grade five. As in
§§15.31,33 use \(P=\prod_{\lambda\in\Lambda}(X-\lambda)\),
\(H=X(X-a)P\), the cardinal weights \(\omega_x\), and
\(G(X)=5X^2-5aX+a^2\). The raw \(\mathfrak w\) clock
pools are \(\kappa/H'(x)\). The current and proper weights
are nonzero by the same degree-four numerator residue
at 5; no weight at numerical zero is divided.

Recall the exact receiver calculation of §15.33 in
raw-pool form. For a fourth pure \(f\) with zero
contributions from \(0,a\), suppose its actual proper
\(\beta,\mathfrak w\) pools are represented by the same
effective values \(f_x\), as \(\omega_x f_x\) and
\(\kappa f_x/H'(x)\). Then \(f_x=\chi x(x-a)G(x)\).
Indeed the two \(\beta\) moments make \(P'(x)\omega_xf_x\)
affine, and the paid \(\mathfrak w f=0\) makes the
interpolant of \(f_x/[x(x-a)]\) degree at most two.
It is orthogonal to \(1,X\) for the sign-definite
density \(t(t-a)\) by the weighted cardinal formula,
so is proportional to \(G\). This needs actual pools,
not equality of individual coefficients. The comparator
\(N(x,y)\) of §15.33 never vanishes at distinct proper
\(x,y\): its polynomial quotient by \(x-y\) reduces
to \(a^5\ne0\) at the common proper residue above 5.

**Proper repeat.** The \((X-\mu)\) Hankel test of §15.31
works with two occurrences instead of three: the other
three proper labels are singleton, and the mask removes
all actual reads at \(\mu\). So the proper cubic pools
vanish. The first nonzero proper site has cubic \(u^3/6\)
by the actual second primitive and hence cannot be a
singleton. Thus \(u=\mu\); all other \(d\)-reads on the
prefix are zero. Both \(\beta d=\mathfrak w d=0\) are
paid. Their row restrictions to the physical \(\mu\) pair
annihilate the same nonzero two-vector and so are
proportional, with ratio \(\kappa/[\omega_\mu H'(\mu)]\)
by the scalar pools. Every fourth pure therefore meets
the receiver calculation with \(f_\mu\) equal to its
actual \(\beta\)-pool divided by \(\omega_\mu\) and the
other values genuinely singleton.

Let \(v,w\) be the second and third distinct proper
labels. If the repeat precedes \(w\), the actual
\(e-(\mu+v)d\) is constant at both \(\mu\) copies,
with reads \(t^3(t-2t')/12\) at \(t=\mu,v\), where
\(t'\) is the other label. This is the scalar marked hull
\(X(X-\mu)(X-v)\) on the entire prefix of those rows.
The receiver shape then gives \(N(\mu,v)=0\).
Otherwise \(0,\mu,v,w\) are the true first four rows,
\(d_v=d_w=0\), and their degree-two and degree-three
cardinal row solves are exactly those of §15.33. The
shape on \(e,Ad\) at the two singletons \(v,w\) gives
\(a_{w\mu}e_v=a_{v\mu}e_w\), since the earlier
\(d_\mu\ne0\). The actual row formulas give
\(e_v w^3(2v-w)+e_w v^3(v-2w)=0\). By the shape
for \(e\) and \(e_v\ne0\), this gives \(N(w,v)=0\).
Both cases are impossible.

**Repeated zero.** Its nonliteral \(d'_0\) cannot
vanish: otherwise all proper labels are singleton,
the first proper cubic \(u^3/6\) gives a nonzero
proper cofactor, and the artificial proper mask of the
exact-six cutoff works since the zero block adds no
term to \(\mathfrak w(C-\mu)d\). Thus \(d'_0\ne0\);
the repeat follows at least two distinct proper nodes,
as \(Ac=0\) at zero would kill the only earlier nonzero
clock tap if there were at most one.

Apply the receiver calculation to \(Cd\in F_4^+\),
which vanishes on both zero sites, to obtain
\(d_x=\chi(x-a)G(x)\) for all four proper singletons,
with \(\chi\ne0\) anchored by \(d_u=u^3/6\).
For any \(f\in F_4^+\), subtract \((f'_0/d'_0)d\)
and apply the calculation to the resulting clean
zero block. Hence \(f_x/d_x\) is affine with intercept
\(f'_0/d'_0\). Every \(d_x\ne0\) since \(G(x)\equiv a^2\)
above 5 and all proper \(x\ne a\).

Let \(u,v,w\) be the first three proper labels. If
the zero copy precedes \(w\), exactly \(u,v\) precede
it. The identity \(X^3=(u+v)X^2-uvX\) on its physical
input labels \(0,u,v\) and \(Ac=0\) give
\(e'_0/d'_0=u+v\). The actual first two \(e/d\) reads
are \(3u/2\) and \(u+v+v^3(v-2u)/(12d_v)\).
The affine intercept gives
\[
            (u-2v)/(2u)=v^2(v-2u)/(12d_v).
\]
Substitute \(d_v=(u^3/6)(v-a)G(v)/[(u-a)G(u)]\);
this is \(N(u,v)=0\), impossible.

Otherwise the true first four rows have the distinct
input labels \(0,u,v,w\), with neither repeat yet
available. The fixed \(d\)-shape and the first two
actual \(e/d\) reads fix its affine model \(E\).
Use the exact degree-two cardinals at \(v\), with
\(d_v\) times their \(X^2\) coefficients, to read
\(Ad(v)\). This and \(Ad(u)/d_u=u/2\) give the affine
model \(Z=(Ad)/d\). The true row at \(w\) uses
degree-three cardinal integrals plus \(d_w\) times
their \(X^2\) coefficients and \(E(w)d_w\) times
their \(X^3\) coefficients, including its actual
diagonal. Its cubic input must read \(Z(w)d_w\).
The shared [1237 replay](dirk14-twelve-dead-four-label-lobatto-replay.py)
checks the residual divided by \(d_w\) in all 360
distinct proper \(a,u,v,w\) roles (product 640).
The nonzero shape factors \((x-a)G(x)\) for \(x=u,v,w\)
give guard product 1012. All required node differences,
actual cubic divisions, and integral denominators are
guarded in the same split algebra of §13. Thus the
required equality is impossible in every real role.

No single early repeat survives. This excludes the real
width-twenty twelve-dead mask with \(m=e=5\) and
dead literal origin, not other twelve-dead distributions
or the whole real DIRK14 width-twenty problem.

### 15.36. Six shared labels and a dead literal origin: the weighted suffix

In real ordinary width-twenty DIRK14 with twelve dead positions,
take \(m=e=6\) and a **dead literal forward origin**. Write \(i_j\)
for the physical \(j\)-th weighted stage. Then
\[
                  i_3\ge11,\qquad i_4\ge15,\qquad i_5\ge16 .
\]
At \(i_3=11\) its actual diagonal is zero and both reflected
sixth and seventh ranks on the four later dead positions are
four. These are necessary conditions on this mask, not an
exclusion.

**Late support.** By §15.1 the eight weighted labels are distinct
pinned Lobatto nodes and the forward \(F_6^+\) is dead-supported.
At a weighted cutoff let \(\mathcal J\) be the \(n\) dead sites
strictly after it, and \(q_h=\operatorname{rank}(F_h^-|_{\mathcal J})\).
The seams of §1 give
\[
 \dim(F_6^+\cap\mathbb R^{\mathcal J})=n-q_7,\qquad
 \dim(F_7^+\cap\mathbb R^{\mathcal J})=n-q_6.
\]
Indeed a \(\mathcal J\)-supported annihilator of \(F_7^-\) lifts to
\(E_6^+\) using \(e_{20}\); its model has seven distinct live
zeros, so is pure and the terminal lift is unnecessary.
A \(\mathcal J\)-supported \(E_7^+\) model vanishes at the literal
origin, outside the cut, and is orthogonal to \(\mathcal P_6\);
the definite \(XP\) test proves purity.

An equal positive dimension at these two grades is impossible:
both advances preserve the late cut, and any seventh zero at
one earlier live site has zero live trace by its seven paid
scalar moments. Thus the late line or space would be invariant
under \(A,C\) and dead-weight supported, annihilating full
reflected \(E_{11}^-\). The same argument works at grades seven
and eight after at least two live rows: the grade-eight six
moments prevent live spill, and the upper dimension bound
\(n-\operatorname{rank}(M_5^-|_{\mathcal J})\),
\(M_5^-=(E_8^+)^\perp\), needs no grade-eight purity assertion.

For the cut through the third weighted row the forward sixth
crop has rank at least four. The first two distinct physical
nonzero clocks give two actual fourth directions: \(d,Cd\)
if both cubic reads are nonzero, otherwise \(d,Ad\).
A proper weighted row in the crop kills \(F_5^+\) by sixth
cleanliness and has nonzero first scalar moment. The
[same-clock quotient](DIRK-EARLY-GAINS.md#what-a-single-gain-would-imply)
rules out plateaux at grades four and five on this crop:
the quotient would have the first three primitive identities
and a nonzero-clock seed, whose first occurrence would force
the current diagonal to be both half and a third of its clock.
Consequently \(q_7\ge n-1\) there.

**One seeded primitive test.** Use the actual reverse order.
Let \(w\) be the current weighted clock, and suppose the strict
prefix has seeded clocks \(0,S\) and raw sites \(\mathcal J\).
Normalize each seeded read by its nonzero seed. Put
\(m_0=|S|\), \(H=X\prod_{x\in S}(X-x)\), \(Q=JH\) and \(q=Q|_S\).
For reads \(f\) on \(S\), let \(p_f\) be their interpolant
anchored at zero on \(0,S\), and \(Tf=Jp_f|_S\). Then
\(v=-\Delta H\) is a true raw-zero \((m_0+2)\)-pure,
with seeded reads \(q\) on the strict prefix. For any raw-zero
pure \(u\) at that grade, with reads \(f\), its two genuine
advances \(Yu,Nu-\Delta p_f\) read \(Xf,Tf\) on the same
strict prefix. This follows from actual equality
\(u=p_f(Y)g\) there, without assuming equality at \(w\).

If the global raw-zero \(F_{m_0+3}^-\) projects injectively
onto its seeded image, the true \((m_0+3)\)-pure
\(([Y,N]-N^2)H(Y)g\) vanishes: its entire strict prefix is zero.
At \(w\) its read is \(-N_{ww}^2H(w)g_w\) with nonzero mark,
so the actual diagonal is zero. The normalized current read
\(\ell\) on the injective seeded image then satisfies
\[
       \ell(q)=Q(w),\quad \ell(Xq)=wQ(w),\quad
       \ell(Tq)=Jp_q(w).
\]
For each raw-zero lower-grade read \(f\) it also satisfies
\(\ell((X-w)f)=\ell(Tf)-Jp_f(w)=0\). These last tests use
only the strict input equality and the now zero diagonal.

**Third weighted cutoff.** Here \(m_0=4,\ n=15-i_3\).
The exact guard gives \(W=\langle q,Xq,Tq\rangle\) rank three
and \(\{f:f,Xf,Tf\in W\}=\mathbb Rq\), using the signed
minor annihilator \(l\) of \(W\) and the three rows \(l,lX,lT\).
If the seeded image of the raw-zero seventh is \(W\), its
hidden kernel has dimension \(7-q_7-3\); the raw-zero sixth
projects to at most one direction. Thus \(5=\dim F_6^-\le
1+(7-q_7-3)+q_6\), so \(q_6=q_7\).
Always \(q_7\le4\) by the three genuine lifts. If \(n\ge5\),
then \(q_7\ge n-1\) forces \(q_7=4\) and seeded image \(W\).
The late invariant contradiction applies.

For \(n=4\), either \(q_7=4\) with image \(W\) and \(q_6=4\),
or \(q_7=3,\ q_6\le2\) with image all four coordinates
(the equality branch would give a late invariant). Both
projections are injective, paying the zero diagonal above.
In the second case at least three seeded directions lift
to raw-zero sixths, so the two calibrated rows
\(\ell(X-w),\ell T-J(\,\cdot\,)(w)\) must be dependent.
The calibrated \(\ell\) is an affine pencil. The exact
quadratic-minor check gives a unit degree-two leader and
coprime reductions in all roles, excluding this case.

**Fourth weighted rank.** Here \(m_0=3,\ n=16-i_4\).
The three seeded sixth lifts are independent, so \(q_6\le2\).
If \(n\ge2\), some fifth has nonzero raw read: otherwise the
first raw's degree-four scalar moments kill all its earlier
seeded taps, and its zero seed contradicts full \(E_{11}^-\).
If \(q_6=1\), a fifth with nonzero raw read spans that line
there, and its \(Y\)-advance forces one active raw clock.
Causally clear later such reads by same-clock subtraction
on the raw coordinates. At the earliest resulting sixth-clean
raw, scalar moments kill all strictly prior seeded taps and
the genuine primitive of that fifth kills its only possible
active raw tap. A zero seed and zero strict row contradict
the same full word span. Therefore \(q_6=2\); the raw-zero
sixth projects isomorphically onto all three seeded reads.

The above commutator and calibration pay the zero diagonal
and the two rows on raw-zero fifths. With a uniquely calibrated
\(\ell\) they have rank two in these roles, so the raw-zero
fifth has dimension at most one. Since \(f_5^-\ge3\), this
forces \(f_5^-=3,\ q_5=q_6=2\). In particular
\(F_5^-\subset M_5^-\subset F_6^-\) gives raw rank two
for \(M_5^-\). If \(n>2\), the equal positive late dimensions
at grades seven and eight contradict invariance as above.
Thus \(i_4\ge14\). At \(i_4=14\) the actual diagonal is zero,
global \(f_5^-=3\), and the reflected grade-five through
grade-seven ranks on the two later dead positions are two.
The [intermediate suffix bounds](https://github.com/dzhang314/RKResearch/blob/f41c28d47be6fc4b6904d798d4a9152b1d564149/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1536-six-shared-labels-and-a-dead-literal-origin-the-weighted-suffix)
remain pinned.

**The fourth boundary is impossible.** Suppose \(i_4=14\), with
the rank-three true reverse fifth and its two independent raw
reads just proved. The true fourth has rank two. Let \(U=\{u,v,x\}\)
be the seeded nonzero clocks before this cut; \(u,v\) are the
original physical 19 and 18. The two raws are the other two
positions among 15, 16, 17.

If the cubic is active at three or more distinct clocks, the
fifth is \(d\mathcal P_2(Y)\) and the fourth \(d\mathcal P_1(Y)\).
The two raw cubes are nonzero at distinct clocks \(\theta,\eta\).
The true fifth \(\Delta H\), \(H=X\prod_U(X-i)\), is raw-zero
and has nonzero seeded reads \(-JH(i)\): its marked input is
zero strictly before the cut. Its quadratic multiplier has
roots \(\theta,\eta\), both distinct from the seeded labels.
Thus the three normalized seed cubes satisfy
\(d_i\propto JH(i)/[(i-\theta)(i-\eta)]\), with \(d_u=u^3/6\).
The actual \(u,v\) moments fix the affine ratios
\(E=\Delta X^3/d,\ Z=Nd/d\), retaining their current diagonals.

Take \(\theta\) to be the first actual raw. Before \(x\), only
the two positive seeds \(u,v\) can contribute to its scalar reads.
Its first positive moment is zero and the second is its cube;
the actual third therefore forces \(E(\theta)=u+v\).
After \(x\), the true \(x\)-row moments through power three
determine its three seeded taps, including the diagonal.
These fix \(Q=NYd/d\) by its three values on \(U\).
At \(\theta\) the exact strict taps
\(\alpha_i=N_{\theta i}g_i/d_\theta^{\rm phys}\) on \(U\)
are the solve for positive moments \(0,1,E(\theta)\).
The true \(N(Y-\theta)d\) masks the current diagonal and
requires \(\sum_U(i-\theta)\alpha_i d_i-Q(\theta)+\theta Z(\theta)=0\).
Both residuals are nonzero in every actual pinned role.

With exactly two active clocks, \(d,Yd\) separate their true
fourth components. Causal same-clock subtraction concentrates
each on one actual coordinate axis, carrying the seed and
preserving the true word spaces. The first two distinct nonzero
**nonaxis** seeded labels \(x,y\) exist: the eight original
distinct live labels supply them even after removing the two
heads, and a newly seeded repeat may be a nonaxis label.
The marks \(p=X(X-x)(X-y),Xp\) through the second such row
can be matched on the two axes by their genuine fourth lifts;
all other available marked inputs vanish. Advancing and
subtracting the scalar discrepancies pays independent fifth
reads \(Jp,J(Xp)\) at the two nonaxis positions (determinant
\(-x^3y^3(y-x)^3/120\)). Along with the axes this contradicts
fifth rank three.

With one active clock, causally concentrate its cubic on the
first seeded head \(u\) and write \(Z_0=Nd\).
The true fourth is \(\langle d,Z_0\rangle\), detected at the
head and the next seeded clock \(v\). If \(YZ_0\) adds rank,
the fifth is \(\langle d,Z_0,YZ_0\rangle\) and the
[actual typed transfer of §16.10](#the-typed-fifth-residual-covers-the-small-kernels)
applies to the first three distinct nonaxis seeded labels
with its existing reflected-unit coverage. Otherwise
\((Y-v)Z_0\in\mathbb R d\), so \(Z_0\) vanishes off the axis
away from \(v\). An earliest seeded nonaxis repeat at \(u\)
before any new seeded clock \(z\) would be fourth-clean.
Its zero \(Nd\) kills the head tap, so the true scalar
hull \(X(X-v)(X-u)\) has zero input there and a nonzero
integral. Without such a repeat the first \(z\) has the
same contradiction with \(X(X-v)(X-z)\). The half-factor
is nonzero for two proper pinned clocks by their common
unit residue over five, and a proper half cannot pair with
the reflected unit. Zero-seed sites add no marked input.

This exhausts \(i_4=14\). The same replay adds the 2520
ordered cyclic roles at \(100279\), with residual products
\([64998,90247]\); the earlier suffix receipts and the
typed bank are unchanged.

### 15.37. A complementary reflected cubic excludes six forward cubic labels

In the fully shared \(m=e=6\), dead-literal-origin mask, choose
\(k=3,4\), or \(5\). Suppose true \(F_k^-\) detects five dead
numerical labels: count a proper label if there is a nonzero
read anywhere at that clock, and count numerical forward
zero only if a **nonliteral dead zero** is read nonzero.
For each \(j=3,\ldots,k-1\) require a distinct selected proper
label with a nonzero **weighted** read of \(F_j^-\). Then the
forward cubic is active on at most five dead labels. In
particular the cubic case includes four proper weighted
cubics and an actual nonliteral complementary cubic tap.

**Actual mixed pools.** Write \(d=\Delta^+X^2\) and \(Z_x\) for
the physical dead fibre at \(x\). The twelve-dead count of §1
puts all true \(F_6^+\), including the rooted square \(d^2\),
on the dead mask. For any \(g\in F_j^-\), \(j\le5\), the
linear pools \(\sum_{Z_x}g_i d_i\) vanish separately by a
degree-five cardinal (cost \(j+3+5\le13\)). In particular,
for the reflected cubic \(u\), the square pools also vanish
in *any* twelve-dead, six-label mask with dead literal
origin: five zero moments give a cofactor line, and a
nonzero entry in every fibre would require two nonzero
physical forward cubes per fibre by the linear test.
This exceeds the budget because the literal cube is zero.

Suppose \(d\) is active on all six labels. Choose a single
\(f\in F_k^-\) realizing the five detections, avoiding the
finitely many zero-read hyperplanes. At a proper detected
label some dead read is nonzero by the zero total pool
(§15.1). The linear test then requires at least two dead
sites there. At zero the literal origin plus an active
site costs two, and a detected nonliteral dead zero costs
three: otherwise the single active site's \(f\)-read is
zero. Thus the census is exact. If the five proper labels
are detected, each fibre is doubled and the unselected
zero is literal origin plus an active site. If four
proper labels and zero are detected, the four proper
fibres are doubled, zero is tripled, and the unselected
proper label is an active singleton. In both cases the
unselected fibre has zero pools against \(d^2\) and every
\(v\in F_6^+\), for any reverse \(g\in F_j^-\), \(j\le k\):
the linear test kills the active site's \(g\)-read, and
the literal origin contributes zero to both products.

At grade \(j\) the pools of \(g_i d_i^2\) and \(g_i v_i\)
have \(8-j\) zero moments by \(j+6+7-j=13\). At \(j=3\)
the unselected zero pool suffices. Inductively, suppose
the pools vanish at grade \(j<k\). At its selected
weighted anchor, the associated \(g\) has nonzero dead
sum. On the doubled fibre two unequal nonzero cubes
would force both \(g\)-reads zero by the two local
moments; two equal nonzero cubes would force zero sum.
Hence there is one active cube and one zero cube, with
\(g\ne0\) only at the latter, where all sixth reads now
vanish. At every later grade the linear test still kills
any \(g\)-read at the active site. Thus each of the \(j-3\)
earlier anchors gives an additional zero pool at grade
\(j\), leaving at most \(8-j\) unknowns. Vandermonde
separates both pooled vectors.

Apply this at grade \(k\) to the chosen \(f\). On each
selected proper double (or on the two nonliteral sites
of a selected zero fibre), one eligible site is active
and at least one has \(f\ne0\). A zero-cube site then has
\(f\ne0\) and every \(v\in F_6^+\) reads zero there.
Otherwise the two active cubes agree and the opposite
nonzero \(f\)-reads force equal sixth reads. Together
with the unselected fibre, this detects \(F_6^+\) by
six numerical active values, constant on active copies
and zero on all silent sites.

**Silent seventh reads.** The genuine \(F_6^++CF_6^+\)
has rank at least six: otherwise it is clock-invariant
and contains six independent powers of \(d\). The full
seventh has rank at most one on the cubic-zero sites.
Through the earliest three distinct proper numerical
labels \(x_i\) at which such sites occur, take
\(p\in X\prod_i(X-x_i)\mathcal P_2\). This cut exists by
the proper weighted rows; no unit precedes it, and any
other silent label through it is zero. Matching the six
active values by an actual sixth \(v\) costs one condition
at most. This gives \(v=p(C)\mathbf1\) on the *whole
physical prefix*, so the true seventh \(Av-\Delta p\)
reads \(Jp(x_i)\), including actual diagonal inputs. The
integral map is injective: simultaneous zeros at the
three labels would make the quadratic multiplier have
an interior root in each of the three sign intervals
between the ordered points \(0,x_1,x_2,x_3\). Thus these
sevenths have at least two independent silent reads,
a contradiction.

**Rank-four fifth, without a detection premise.** In the same
mask, \(f_5^-=4\) alone forces at most five active forward cubic
labels. To see this, suppose \(d\) is active at every dead
label. By §15.1 the true reverse fifth is supported on these
six numerical labels and has zero **total** pool on each.
Let \(T_x\) be its actual image on the full clock block \(x\),
extended by zero off that clock, and \(T=\bigoplus_x T_x\).
Restriction to \(Z_x\) is injective on \(T_x\): its one
weighted read is fixed by its zero total pool. The paid
mixed linear test above puts the dead restriction in
\((d|_{Z_x})^\perp\), so
\[
 \dim T\le\sum_x (|Z_x|-1)=6 .
\]
In particular we have not yet assumed the block projections
to be genuine pures. The [single-gain clock quotient](DIRK-SIXTH-SURPLUS.md#remove-the-invariant-part)
gives \(F_6^-=F_5^-+YF_5^-\subset T\). By the [whole-sixth
noninvariance test](DIRK14-CLOCK-MASK-AND-LEAKAGE.md#the-shared-single-clock-cap)
in the actual reverse flag, \(F_6^-+YF_6^-\) has dimension
at least six. It belongs to both \(T\) and true \(F_7^-\);
thus it equals \(T\) and all six local dimension bounds
are equalities. Every actual forward sixth is dead-supported
and annihilates these now-paid sevenths (grade \(6+7=13\)).
On each \(Z_x\) its restriction is therefore a multiple of
\(d|_{Z_x}\). Applying this to the true rooted square makes
all nonzero cubes equal on their clock. This gives exactly
the six numerical active reads and zero silent reads already
excluded by the compensated seventh above.

**An identified silent label from equal raws.** Keep
\(i_4=15,\ f_5^-=4\), with four proper newest nonterminal
weighted clocks, and suppose the raws at original fourteen
and sixteen have equal clocks. Their true reverse sixth
read rank is two. The earlier raw is fifth-detected: a
zero fifth row would kill all its strict seeded inputs by
the scalar moments through degree four, and there is no
earlier raw. If their sixth rank were one, causally subtract
the earlier raw from the later to clear the latter's sixth
read (using the actual proportionality ratio). This
same-clock similarity preserves the two zero seeds and
the complete reverse word flag. At the later raw, the
degree-zero through four equations kill all five strict
seeded taps. The true primitive of the earlier-raw
detecting fifth kills the only other strict tap, contrary
to full \(E_{11}^-\). On the equal-clock pair the fifth
and sixth read images coincide by \(F_6^-=F_5^-+YF_5^-\).
The paid mixed linear pool now forces both forward cubes
zero **if all other dead cubes at that clock are zero**.
This identifies a label under that extra guard.
The [earlier chronology-specific proofs](https://github.com/dzhang314/RKResearch/blob/c7140d64c6b9ff91b39619ee38525ff863195d0e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1537-a-complementary-reflected-cubic-excludes-six-forward-cubic-labels)
remain pinned; they are not needed for the rank-four
five-label bound.

### 15.38. Five reflected cubic labels force an early unshared second live

Stay in the fully shared \(m=e=6\), dead-literal-origin mask.
Suppose the forward cubic is active on all six dead labels and
the reflected cubic \(u=\Delta^-X^2\) is active on exactly five
numerical labels. If the first weighted clock \(a\) is proper
and the unique unshared proper clock \(b\) is second, then
\(i_b\le9\). This uses neither a fifth-rank hypothesis nor a
statement about a zero-first or unshared-first chronology.

**Paying the five actual receiver pools.** The grade-three
criterion of §15.37 implies that the nonzero numerical-zero
block of \(u\) consists only of its literal and unique weighted
reads: five proper labels, or four proper labels and a
nonliteral dead zero, would be five eligible detections. The
two zero-block reads are opposite by §15.1. Set \(P_\Lambda\)
to the hull of the six dead labels. In (20), \(M_{ab}=0\)
because the unique physical \(b\) column is later than \(a\).
The pinned length-five integral then gives
\(\eta=-J[P/(X-b)](a)/L(a)\ne0\); hence the actual
\(v=\Delta^+P_\Lambda\in F_7^+\) reads \(\eta L\) on the
weighted sites.

For each active numerical block let \(u_x\) denote its full
physical component. The five \(\langle u_x,v\rangle\) have
four zero clock moments (cost \(3+3+7=13\)). At zero the
literal \(v\)-read is zero, whereas its weighted read
\(\eta L(0)\) is nonzero, so this pairing, and therefore
all five pairings, are nonzero. The marked input
\(P_\Lambda(C)\mathbf1\) has support only at \(b\) and the
terminal. Since \(Ae_{20}=0\) and each \(u_x\) has zero total
pool, these pairings are exactly
\(P_\Lambda(b)(N u_x)_r\) at the actual reverse receiver
\(r=1-b\), with \(N\) the reversed adjoint. In particular its
strict past contains the weighted zero row: the only other
zero-block contributor is the unavailable original literal
origin.

**The possible exchanged label.** Strictly before \(r\)
there are six seeded sites on \(0,S\), where \(S\) is the
reflected unit and four proper labels. Write \(P_T\) for the
monic hull of a label set \(T\). Normalize the nonzero
strict seeds and the receiver seed to one. The five active
cubic labels \(U\) either equal \(S\) or exchange an inactive
seeded label \(\rho\) for an active raw-only label \(\mu\).
Here \(\rho\) is cubic-zero at every physical site and the
strict raw block at \(\mu\) has a nonzero cubic, by its
nonzero actual receiver pool. Write \(A_0\subset U\) for
the labels with nonzero cubic at some strict raw.

As \(r\) is unshared, its true seventh read is zero.
The actual scalar row \(\beta\) has the degree-six cardinal
pools \(\omega_x\) on \(0,r,S\); the four paid \(NY^j u\)
tests give the cubic pools \(\Gamma/P_U'(x)\) on \(U\),
with \(\Gamma\ne0\).
The actual \(\mathfrak w=\beta N-\beta(r-Y)\) has scalar
pools \(\kappa/H_r'\), \(H_r=X(X-r)P_S\), by the six scalar
tests of §15.27, with \(\kappa=\omega_r^2H_r'(r)\ne0\)
from its current column. Its paid reads \(\mathfrak w\,l(Y)u\)
vanish for \(\deg l\le2\). If \(|A_0|\le2\), mask every
active raw label by \(l\) of degree at most two. At the
remaining sites all cubic reads entering this test are
seeded, so
\[
   \sum_{x\in S\cap U}\frac{l(x)}
       {H_r'(x)\omega_x P_U'(x)}=0 .
\]
In the exchanged case \(\mu\in A_0\), and
\(P_U'(x)=P_S'(x)(x-\mu)/(x-\rho)\) on \(S\cap U\).
Replacing \(l\) by \((X-\rho)l/(X-\mu)\) restores the same
polynomial mask on \(S\), with zero term at the inactive
seed \(\rho\). The §15.27 test excludes both inventories:
[its existing replay](dirk14-twelve-dead-leading-triple-replay.py)
gives \([30,150,300]/[87039,58626,72978]\) at \(100279\).
Thus there are at least three active raw labels.

**The strict grade-seven comparison.** Suppose there are
at most four strict raws. Use \(K_7=u\mathcal P_4(Y)\) and
the true seventh \(-\Delta^-(XP_S)\) reading \(C_x=J(XP_S)(x)\)
on the seeds and zero on raws. The nonzero actual receiver
pools detect \(K_7\) on the strict prefix. At the comparator
seeds \(B=S\setminus(U\setminus A_0)\), every raw-zero
\(K_7\) column vanishes: a nonzero raw at that label forces
its multiplier zero, or the seed is the inactive \(\rho\).
Since \(C_x\ne0\), the strict seventh rank is at least six.
A true sixth invisible on the whole strict prefix would
then put itself and both advances in the same at-most-one-
dimensional seventh kernel, contradicting full opposite
\(E_{11}^+\) as in §15.34.

Each raw-zero sixth has an anchored scalar fit \(f\) on
the **whole** prefix (degree at most five on the seeded
\(0,S\), with \(f(0)=0\)). The actual primitive minus
\(\Delta^-f\) reads \(Jf\) there. Its unshared receiver
balance is \(\sum_S\omega_x f(x)=0\), since the sixth and
its primitive are zero at \(r\), including the current term.
For \(p=\prod_{x\in A_0}(X-x)\), the true raw-zero
\(p(Y)u/\Gamma\) has fit supported on \(U\setminus A_0\);
there its reads are \(1/[\omega_x\prod_{y\in U\setminus A_0,\ y\ne x}(x-y)]\)
by the actual receiver pools. No raw-only label enters
this interpolation.

* For three active labels, if the raw sixth rank is
  larger than three, an extra raw direction fills \(F_7^-\)
  with \(K_7\) and the scalar seventh. It cannot contribute
  to the raw-zero \(Jf_0\) primitive of the displayed fit.
  Thus \(Jf_0/C\) is constant on \(B\), contrary to (26).
  At rank three the raw-zero sixth is two-dimensional.
  The two unmasked live directions \(p(Y)u,Yp(Y)u\)
  make the raw-zero seventh projection to \(B\) at most
  two-dimensional. Some sixth fit is nonzero on \(B\) by
  the balance, and the projection contains \(C,Jf_0,f,Xf,Jf\).
  This is exactly the §16.1 three-coordinate test, with
  \(B\) in place of its paired seeds. The [same scalar residual
  calculation](dirk14-twelve-dead-four-label-lobatto-replay.py)
  uses the ordered proper omitted/current pair \(h,r\) and
  the split \(100279\) roots
  \(26138,39768,49844,50436,60512,74142\), taking \(S\) in
  that order with \(h,r\) omitted and the unit appended.
  The \(180,120\) residual products are \(69300,23490\),
  separated by whether the unmasked pair contains the unit;
  the needed cross guards are (26) at \(1237\). The test
  divides by no component of the cross product.
* For four active labels, the raw-zero sixth is a line
  (the four actual raw cubic reads detect \(u\mathcal P_3\)).
  The single unmasked seventh axis bounds the comparator
  projection by two. The nonzero fit is not zero on \(B\)
  by the balance, and the projection contains \(C,f,Xf,Jf\).
  This is the §15.34 four-active test, including its
  single-supported-read cross veto and both projective
  quartics (counts \(120,30\), products \(362,7\) at \(1237\)).

All scalar guards use the same split ordered-root lift
as §§15.27 and 15.34. Thus at least five dead rows and
six weighted rows follow \(i_b\), proving \(i_b\le9\).

<a id="1539-the-first-two-weighted-rows-are-eight-and-nine-in-this-case"></a>

### 15.39. A live seventh and the earliest weighted pair

Keep the fully shared \(m=e=6\), dead-literal-origin mask.
If the forward cubic \(d=\Delta^+X^2\) is active on all six dead
labels and \(F_7^+\) has a live read, then
\(F_6^+=d\mathcal P_3(C)+\mathbb R e\) with a genuine sixth
\(e\) on one clock \(\theta\). No reflected-cubic or fifth-rank
hypothesis is needed.

**The actual sixth bank.** On the physical dead mask let \(D_0\)
be the span of the six local \(d_x=d|_{Z_x}\), extended by zero.
This is algebraic and clock-invariant; the individual \(d_x\)
are not asserted to be pures. The mixed pools
\(B_x(v)=\langle v,d_x\rangle\) have four zero moments for
\(v\in F_7^-\) (cost \(7+3+3\)), so their image is in the
affine cofactor plane. On \(F_6^-\) five moments give the
constant cofactor line. This image is nonzero by the
saturation argument of §15.37 starting with \(F_6^-\)
itself: otherwise its numerical images inject by the zero
total pools into the six dead \(d_x^\perp\) hyperplanes,
whose dimension-six sum is filled by the true
\(F_6^-+YF_6^-\). The same forward-sixth and silent-seventh
contradiction follows.

Choose \(z\in F_6^-\) of nonzero constant cofactor. Its values
\(B_x(z)\ne0\) and \(B_x(Yz)=(1-x)B_x(z)\) span the affine
plane; hence \(W=\ker B|_{F_7^-}\) has rank five. By the exact
rank-seven dead restriction of §1 its dead image is injective.
Let \(V\) be the annihilator of that image on the dead positions,
of dimension seven and containing \(D_0\). Actual pairings and
the independent forms on \(D_0\) give
\[
 F_6^+=V\cap z^\perp\cap(Yz)^\perp,\qquad
 F_6^+\cap D_0=d\mathcal P_3(C).
\]
An excess sixth and its clock advance cannot have independent
images modulo \(D_0\): with \(d\mathcal P_4(C)\) they would
fill all seven seventh directions on the dead mask. Its quotient
line is therefore a clock eigenline. Subtract its off-\(\theta\)
\(d_x\)-components in \(V\) and adjust along \(d_\theta\) to
kill the \(z\)-pairing; single-clock support then kills the
\(Yz\)-pairing. This puts the nonzero \(e\) in the actual sixth.
Comparing a fifth and its clock advance on the five other
active labels gives \(F_5^+\subset d\mathcal P_2+\mathbb R e\).
At rank three the fourth and fifth are \(d\mathcal P_1,
d\mathcal P_2\); at rank four \(e\) is an actual fifth and
the fourth lies in \(d\mathcal P_1+\mathbb R e\).

For the chronological application let the first weighted clock
\(a\) be proper and the unique unshared proper clock \(b\)
second, still with all six forward cubic labels. In (20) the
unique future \(b\)-column gives \(M_{ab}=0\); the pinned
length-five integral makes \(\eta\ne0\), so the genuine
\(\Delta^+P_\Lambda\) reads nonzero at \(a\). This earns the
live-seventh premise without any reflected-cubic condition.
The local tests below give \(i_a\ge8\).

**The missing local seven-row case.** All four other shared
proper labels \(U\) must precede the first weighted row by the
degree-five missing-label hull of §15.34; \(b\) is unavailable.
Thus \(i_a\ge6\). The singleton at six, and the seven-row case
with a repeat off the current clock, are exactly the local
signed masks of §§15.34–35: the actual receiver is sixth-clean,
all seeds are one, and the strict physical inputs are literal
zero and the same pinned proper donors. No later old-mask
hypothesis is needed. It remains to exclude \(i_a=7\) with
one old \(a\)-copy.

Now the strict prefix is literal zero and five distinct proper
dead rows on \(T=U\cup\{a\}\). Let \(\omega_x\) be the scalar
degree-five cardinal weights on \(0,T\) to \(a\),
\(\delta\) the actual current diagonal and \(\beta\) its row.
Write \(P_U,P_T\) for monic hulls and \(H=XP_T\).
The row \(\mathfrak w=\beta A-\beta(a-C)\) has scalar pools
\(\kappa/H'(x)\), by moments through degree four, and current
read \(\delta^2\). Its tests on \(d,Cd\) are paid using inputs
through grade five under \(\beta\). The three actual
\(\beta C^j d=0\) moments give the proper cubic pools
\(M(x)/P_T'(x)\), \(M\) affine. At \(x\in U\) this is
\(\omega_xd_x\), at \(a\) it is \((\omega_a-\delta)d_{\rm old\,a}\).
The first four strict proper rows cannot be sixth-clean by
their true short hull; at most one is at \(\theta\), so some
singleton in \(U\) has nonzero cubic and \(M\ne0\).

The marked \(\mathfrak w(C-a)d\) test masks both \(a\) sites.
For \(l_j=\sum_{x\in U}x^j/[H'(x)\omega_xP_U'(x)]\) it says
\(\kappa(l_0m_0+l_1m_1)=0\), \(M=m_0+m_1X\).
All \(yl_0-l_1\) for \(y\in T\) are nonzero by the split
check. Thus a root in \(T\) forces \(\kappa=0\), whereas
\(\kappa\ne0\) fixes \(M\) proportional to \(l_0X-l_1\).
For \(\kappa=0\) the actual \(\mathfrak w\)-row is zero off
the old/current \(a\)-pair, where it is \((-\delta^2,\delta^2)\).
So \(\delta^2d_{\rm old\,a}=0\), and the five strict cubes
now have the full profile \(M(x)/[\omega_xP_T'(x)]\):
when \(\delta=0\) this is the raw old tap, and otherwise
the old cube and \(M(a)\) are both zero.

**Rank four.** As \(\beta e=0\), any strict detection of
\(e\) requires \(\theta=a\) and the old raw \(a\)-tap zero,
so \(M(a)=0\). If \(e\) is invisible instead, the first four
strict proper cubes are nonzero. If the fifth were also
nonzero, \(Ae\in F_6^+\) would vanish at all five old proper
rows by causality, forcing its cubic multiplier zero on
four labels off \(\theta\). The invariant line \(\mathbb R e\)
contradicts full opposite \(E_{11}^-\). Thus the last proper
cube is zero, giving a root \(y\in T\) of \(M\) in this case
too. It follows that \(\kappa=0\) and the cubes have the
fixed normalized profile \((x-y)/[\omega_xP_T'(x)]\).

With \(e\) invisible the first three affine fourth ratios
\(\Delta X^3/d,Ad/d\) have no eigenread. With \(e\) visible
one has \(\delta=\omega_a\ne0\); then \(\mathfrak w e\ne0\)
at the old \(a\), forbidding \(e\in F_4^+\), since
\(\beta A e=0\) would be paid at grade five. The old \(a\)
is genuinely fourth-clean. It cannot be first proper
(\(d_r=r^3/6\)), or second (its first-proper tap
\(a^3/[6r(a-r)]\) makes \(Ad\ne0\)). If third, the actual
positive moments through three on the first two proper
donors and \(a\) force \(Ad\ne0\) on this fixed profile
(360 roles, product 33489). If later, its first three
proper rows are uninterrupted and active, as in the
invisible case. The fixed-profile third-row \(Ad\) test of
the shared §18.13 solver excludes those first three.

**Rank three.** Here the first three proper cubes are
nonzero by true fifth detection. When \(\kappa=0\) and
\(M(a)=0\) the same fixed-profile third test applies
(including \(\delta\ne0\), which forces that root).
For \(\kappa\ne0\), the off-current cubes are fixed up to
scale by \(l_0X-l_1\), and the old \(a\)-cube is free.
The leading actual third comparison is constant if \(a\)
is absent and quadratic if present, with the fourth cube
fixed at either remaining off-current label in the
quadratic case. Finally if \(\kappa=\delta=0\) and
\(M(a)\ne0\), normalize \(M/M(a)=1+q(X-a)\). The leading
comparison is cubic, and both fourth candidates have this
same prescribed profile, without any division by their
possibly zero cubes.

Use the shared [first-four replay](dirk14-six-proper-current-repeat-replay.py)
with `--six-shared-early-pair`. These are the actual moment
solves of §18.13, including their current taps. The leading
third residual is homogeneous cubic in the cube numerators,
with degree at most two if only one varies: the third taps
are square-free bilinear before multiplying by another
cube. The two fourth residuals are degree at most four in
the normalized line parameter, with the **fixed actual**
fourth cube used in both, not its free-cube elimination.
At \(100279\) the marked factors have counts \([120,30]\)
and products \([55091,49063]\); the fixed third-row tests
\([2880,720]/[779,41160]\), both split by whether the
cofactor root is \(a\). The cyclic tests have leading
counts \([720,1080,1800]\) and products \([53871,24218,95482]\);
the quadratic and cubic cases give gcd-unit products
\(44562,51925\) over both fourth choices. The split lift
checks all actually divided weights and the leading units.
Thus a common parameter would be integral and reduce to a
common root; the cleared gcds exclude it without any
division by a sampled cube.

**Adjacency and the older \(a\)-copy.** If \(i_b\le9\),
the pair must be \((8,9)\). If no old \(a\) were available, use
\(Q=P/[(X-a)(X-b)]\) of (21) and \(v=\Delta^+Q\).
Before \(a\) the actual marked input is zero, so
\(v=-JQ\) there, and at \(a,b\) it vanishes by sixth
cleanness. For \(T_0\) fitting \(JQ\) on the five other
nonterminal labels and zero at \(a,b\), one has
\(v=-T_0(C)\mathbf1\) on the whole prefix through the
adjacent \(b\). The true seventh \(Av+\Delta^+T_0\) reads
\(-JT_0\) at both receivers on the \(L\)-line. This
contradicts the same (21) nonzero guard (30 roles, product
40 at \(1237\)). Only the literal absence of an old
\(a\)-input is used, not a globally unshared \(a\).

<a id="1540-the-proper-first-five-cubic-label-subcase-is-empty"></a>

### 15.40. The unshared second weighted row is at least ten

In §15.39's full-six forward proper-first/unshared-second
chart, the actual \((8,9)\) pair is impossible, so \(i_b\ge10\)
without a reflected-cubic assumption. The five-reflected-label
subcase is empty by the opposite bound of §15.38. This does
not exclude zero-first or unshared-first placements or change
the unrestricted real DIRK14 bound.

The seven strict dead inputs at \(a\) contain the six dead
labels \(0,T\), where \(T\) comprises the five shared proper
labels, and exactly one label is doubled. Put \(U=T\setminus
\{a\}\). Every strict proper slot is sixth-detected: through
five use its short hull; at six or seven a hypothetical
sixth-clean row has exactly the actual local inputs of the
clean-row tests in §§15.34–35 and 15.39. At seven those inputs
have one repeat, either off-current or current. The tests use
the actual zero sixth and available pinned scalar labels,
not that the tested row is weighted. Thus each strict proper
slot off the special \(\theta\) in the sixth bank has nonzero
cubic.

**One actual adjacent contrast.** Let \(\beta=A_{i_a,\bullet}\)
and \(\gamma=A_{i_b,\bullet}-[L(b)/L(a)]\beta\). The actual
seventh live trace on \(L\) gives \(\gamma F_6^+=0\). Applying
this same live cancellation to \(\Delta p\), \(\deg p\le6\),
gives the scalar pools
\(\Omega_x=J\ell_x(b)-[L(b)/L(a)]J\ell_x(a)\) of \(\gamma\)
on all seven nonterminal labels, where \(\ell_x\) is their
degree-six cardinal. This includes the actual current \(b\)
input. Let \(\omega_x\) be the degree-five scalar pools of
\(\beta\) on \(0,T\). At each strict singleton \(x\in U\)
these are the two actual taps; the older \(a\)-tap is not
identified with a scalar pool. There are three paid
\(\beta C^j d\) moments and four \(\gamma C^j d\) moments with
zero read, since \(A F_5^+\subset F_6^+\) and
\(\gamma F_6^+=0\).

If the strict repeat is proper, numerical zero contributes
no cubic. On the five proper labels the two physical cubic
pools have numerators \(M\) affine and \(K\) constant over
\(P_T'\). At any three singleton labels of \(U\) one requires
\(\Omega_xM(x)=K\omega_x\). The split matrix
\([\Omega,x\Omega,\omega]\) on those three labels is invertible,
so \(M=K=0\). There is a true active singleton off \(\theta\)
there, contradicting the nonzero \(\omega_xd_x\).

**Strict zero repeat.** If \(\theta\ne0\), the nonliteral
strict zero cube is nonzero. Otherwise its sixth reads
agree with the literal zero. The difference \(z\) of those
two physical axes kills \(E_6^+\); at its first detection
\(7\le k\le11\) subtract the word's scalar model to get a true \(k\)-pure with
\(z^{\mathsf T}v=1\). For the fold of §15.26 the last
residual column \(\ell<t\le7\) precedes the later zero slot
\(t\). Strictly before \(\ell\) there are at most four
distinct proper reads plus literal zero. The proper
sixth reads there are onto by \(d\mathcal P_3+\mathbb R e\):
use the distinct active cubes and \(e\) if a single
\(\theta\)-read is cubic-zero. Subtract a sixth to clear
these rows without changing \(z^{\mathsf T}v\). The
\(h=14-k\) fold is then causal and paid, contradicting the
19-stage word-order obstruction.

The true \(q=\Delta^+P_\Lambda\) has nonzero live read at
\(a\) by the actual first-row (20) test of §15.39. Thus \(F_7^+=d\mathcal P_4+\mathbb R e+
\mathbb R q\): the first six directions are dead and
independent, using the five active labels off \(\theta\).
If \(e\) had no strict read, \((Ae)_a=0\) would kill its
\(q\)-coefficient. Its quartic multiplier would vanish
at five earlier active labels off \(\theta\): the five
proper labels when \(\theta=0\), or the four other proper
labels and the nonliteral zero otherwise. Then \(Ae\) is
on the one-clock line of \(e\), impossible by full opposite
\(E_{11}^-\). So \(e\) is really visible.

Since the singleton contrast taps \(\Omega_x\) are nonzero
on \(U\), the actual \(\gamma e=0\) excludes any
\(\theta\in U\). Thus \(\theta=0\) or \(a\). At either clock
its sole eligible strict read is at the nonliteral zero
or at the one older \(a\); the literal origin and weighted
\(a\) read zero on pures. Hence that physical contrast tap
is zero, and the cubic-weighted contrast pool at \(\theta\)
is zero too. On all six labels the two cubic pools have
numerators \(M\) quadratic and \(N\) affine over \(P_\Lambda'\).
We have \(N(\theta)=0\), so \(N=k(X-\theta)\), possibly zero.
The four actual singleton comparisons are
\(\Omega_x M(x)=k\omega_x(x-\theta)\). The split matrix
\([\Omega,x\Omega,x^2\Omega,\omega(x-\theta)]\) is invertible,
again contradicting the nonzero actual singleton cubes.

The same `--six-shared-early-pair` replay adds only these
scalar factors at \(100279\): the proper triple factors
are \(120/81816\), the \(\omega,\Omega\) guard products
\(78608,5459\), and the zero-repeat determinants for
\(\theta=0,a\) are \([30,30]/[72331,92596]\). All use the
same monic split lift; no determinant divides by a contrast
tap.

### 15.41. The full-six proper-first, unshared-second mask is empty

Keep exactly the full-six forward cubic, fully shared \(m=e=6\),
dead-literal-origin mask with first weighted proper \(a\) and
unique unshared proper \(b\) second. There is no such tableau,
without a reflected-cubic hypothesis. Other placements and the
unrestricted real DIRK14 bound are unchanged.

**The actual reflected cubic has at most two clocks.** Let
\(d=\Delta^-X^2\) in the reflected orientation. Six active
labels violate the five proper detections of §15.37, and
five are excluded by §§15.38–40. At most four remain, so
the four paid moments of \(\langle d_x,\Delta^+P_\Lambda\rangle\)
kill every pairing. The actual support identity of §15.38
makes each precisely \(P_\Lambda(b)(Nd_x)_r\), \(r=1-b\);
all reverse cubic pools at that receiver are zero.

By §15.40 there are at most four strict raw rows at \(r\).
The six strict seeds are on \(0,S\) with \(S\) the unit and
four proper labels; \(h=1-a\) can occur only as a raw clock.
The actual receiver is seventh-clean, with genuine degree-six
scalar cardinal weights. Concentrate its actual output row
at the latest nonzero raw tap per clock, carrying the seed
by same-clock similarity as in §15.27. Each seeded block
leaves a unit-normalizable measurement with zero cubic;
on a raw-only block all seeds stay zero. In the remaining
zero-output sites of each clock causally concentrate the
cubic on the first nonzero coordinate. Each strict active
label needed a nonzero original raw cubic by its zero
pool, so there are at most four distinct dirty axes.

If the global cubic uses at least three labels, its three
powers fill the actual fifth: tightness bounds the rank by
four and §15.37 forbids four. The first nonzero seeded
clean slot \(y\) then needs three distinct earlier seeded
axes by its genuine degree-four short hull. If exactly
three axes precede it they are all seeded, with \(y\)
distinct. In the three-axis case the fourth crop cannot
fill those axes, since advancing their lifts would kill
all their taps at \(y\), contradicting the same short
hull. Thus the fourth crop is \(d\mathcal P_1\) (at four
active labels this follows by clock advance). Interspersed
zero-seed clean spares have no marked scalar or cubic
input. The actual first-clean §15.10 test (840 roles,
product 90187) therefore excludes exactly three axes
before \(y\). Hence four axes precede it, with no spare
and at most one zero seed, in the third or fourth axis
by the original 19/18 visibility. The two typed seed-zero
tests of §15.23 cover all seven possible nonzero clock
values, so also a raw-only ghost, which cannot be seeded.
If all are seeded there is no ghost, and the same section's
proper/unit copy and unpaired tests apply. This excludes
the global three- and four-label cases without a new replay.

**Two labels.** Now causally concentrate the cubic alone
at its first nonzero physical read at each of its two
clocks, in the original actual flag. The two coordinate
axes have genuine fourth lifts from \(d,Yd\). Take the first
two distinct nonzero seeded nondirty labels \(x,y\), at their
first such physical sites. These exist: the earliest nonzero
seed of each numerical block survives the shear and at most
two of the seven nonzero seed labels can occur only on
dirty axes. The marked inputs \(p=X(X-x)(X-y)\), \(Xp\)
fit the two true fourth lifts on the entire prefix through
\(y\): off the axes every seeded input, including both
currents, is at \(0,x,y\). The two primitives minus their
actual discrepancies give fifth reads \(Jp,J(Xp)\) at
\(x,y\), up to the two nonzero seed factors. Their determinant
is \(-x^3y^3(y-x)^3/120\ne0\). Along with the two true axes
this forces rank four at fifth, impossible by §15.37.
This argument allows every seeded or unseeded spare.

**One label.** The actual first nonzero seed at physical 19
has normalized cubic \(u^3/6\ne0\), so zero labels are
impossible. With one label concentrate at this head as above.
The next distinct original seed \(v\) at physical 18 is
unchanged. Normalize nonzero seeds. With \(Z=N(d/d_u)\)
its actual \(Z_v=-v^3/[6u(u-v)]\ne0\), from the degree-two
row on \(0,u,v\). Thus the fourth is \(\langle d,Z\rangle\)
by the strict rank budget. If \(YZ\) is dependent on this
plane then \((Y-v)Z\in\mathbb R d\). The first nonzero
seeded nondirty clock \(x\ne v\), possibly a repeat of \(u\),
is fourth-clean and has zero dirty-head tap \(Z_x\). The
actual \(X(X-v)(X-x)\) mark contradicts that cleanness.
Thus the fifth is \(\langle d,Z,YZ\rangle\).

The typed §16.10 test now applies. Off the head,
\(\Delta X^3=\alpha Z\) with \(\alpha=u(u-v)(2u-v)/2\),
and \(\Delta X^4,NZ\) are affine multiples of \(Z\).
Before the third distinct seeded nondirty label, a zero-seed
row with at most three earlier seeded labels has zero
scalar pools through degree two, hence zero \(\Delta X^3\)
and zero \(Z\). With four earlier labels \(0,u,v,w\) the
\(X(X-v)(X-w)\) mark gives the unequal coefficient
\(u(u-v)(u-w)\ne\alpha\), so that row also reads zero \(Z\).
This argument includes any raw ghost. The seeded repeats
of \(v,w\) have identical \(Z\) by the actual typed solves,
with the head column separate even at the same clock.
The third seeded nondirty label consequently has the
true five-input comparison of §16.10, including its actual
diagonal multiplying \(Z_x\). Its existing 1260 roles
(product 27711) cover the unit and either coincident head
clock. No new replay is needed.

### 15.42. The all-present first unshared proper receiver is not seven

Keep the full-six forward cubic, fully shared \(m=e=6\),
dead-literal-origin mask. Suppose the first weighted clock \(b\)
is the unique unshared proper clock and all five other proper
labels are already available. Its physical row is not seven.
This does not exclude the later all-present or missing-label cases.

Use the [receiver-free five-cubic minimum](#receiver-free-five-cubic-minimum)
with \(f_5^-\le3\) from §15.37. The same pinned seven nonzero
reflected seed labels occur here. Unlike the live-literal-origin
consumer, §15.1 retains the reflected unit and gives zero total
pools on the six labels including forward zero. Five proper cubic
labels violate §15.37, so \(u=\Delta^-X^2\) has exactly five labels,
four proper and the literal/weighted forward-zero pair. Its five
true block components \(u\mathcal P_4(Y)\) fill the mixed cofactor
kernel of §15.39. The nonzero constant sixth cofactor and the two
tests in that section give the same genuine bank
\(F_6^+=d\mathcal P_3(C)+\mathbb R e\), \(e\) on one clock, without
a live-seventh or \(\eta\ne0\) premise. The fifth is cyclic at
rank three, and \(e\) is a genuine fifth at rank four.

At seven the strict rows are literal zero and \(U=S\setminus\{b\}\)
once each, where \(S\) is the six proper labels. Set
\(k_x=J[P/(X-x)](b)\), \(t=\eta L(b)\), with \(P\) as in (20).
The true singleton scalar, adjoint and proper cubic pools are
\[
 \omega_x=(t+k_x)/P'(x),\qquad
 \mathfrak w_x=N(x)/P'(x),\qquad
 \omega_x d_x=M(x)/P_U'(x).
\]
Here \(\mathfrak w=\beta A-\beta(b-C)\), \(N,M\) are affine,
and the true current entry of \(\mathfrak w\) is \(\omega_b^2\).
These use (20), five scalar adjoint moments, and the three true
\(\beta C^j d\) tests. Both \(\mathfrak w d,\mathfrak w Cd\) are
paid by cleanliness of the actual receiver.

**Invisible fifth.** If \(e\in F_5^+\) is invisible through seven,
the first four proper sites are cubic-active by their true sixth
short hulls. If the fifth proper \(y\) were also active,
\(Ae\in F_6^+\) would be zero on at least four active labels
off \(e\)'s clock, forcing its cubic multiplier zero and the
prohibited invariant line. Thus \(d_y=0\). At most one old proper
\(\omega_x\) can vanish (the checked \(k\)-differences), so \(M\ne0\)
and \(M\propto X-y\). All four weights on \(B=U\setminus\{y\}\)
are then nonzero. The two adjoint tests are a signed Hankel system
on \(N\), with \(L_j(t)=\sum_{x\in B}x^j/[(t+k_x)P_B'(x)]\),
\(j=0,1,2\). Multiplying its determinant by
\(\prod_B(t+k_x)\) gives a polynomial, by the pairwise expansion
of \(L_0L_2-L_1^2\). The three barycentric sums show formally that
\(L_j=O(t^{-2})\), so this polynomial is the constant
\(C_0C_2-C_1^2\), \(C_j=\sum_B x^jk_x/P_B'(x)\).
It is a unit. Thus \(N=0\) and \(t=-k_b\) by the current entry.
The actual affine fourth ratios apply through this prefix since
\(e\) is invisible; their leading-third \(Ad\) test excludes the
now fixed cubic shape \(P'(x)/[(k_x-k_b)P_B'(x)]\).

**An ignored old proper tap.** If \(\omega_y=0\), put \(t=-k_y\)
and \(B=U\setminus\{y\}\). All other weights, including current,
are nonzero. The first four proper short hulls detect the true
sixth, so some proper site off \(y\) and off \(e\)'s clock
has active cube and nonzero tap. Thus \(M=\Gamma(X-y)\),
\(\Gamma\ne0\). With \(c_x=[(k_x-k_y)P_B'(x)]^{-1}\), the paid
\(\mathfrak w(C-y)d\) fixes nonzero \(N\) projectively as
\(l_0X-l_1\), \(l_j=\sum_B x^j(x-y)c_x\). Its \(N(y)\) is a unit.
The remaining \(\mathfrak w d\) fixes even the ignored cube:
\(d_y/\Gamma=-P'(y)\sum_B N(x)c_x/N(y)\);
\(d_x/\Gamma=P'(x)c_x\) on \(B\). A visible genuine fifth \(e\)
must be at an ignored old proper singleton by \(\beta e=0\).
If \(e\) were fourth it would also give \(\mathfrak w_y=0\),
impossible. Thus the fourth is cyclic in this case and already
so at fifth rank three. The same leading-third test excludes
the fixed shape. This disposes of rank four and of any old
proper zero weight at rank three.

**Regular cyclic fifth.** Normalize \(M/M(r)=1+m(X-r)\)
at the first proper \(r\), which has nonzero weight and cube.
For the first four proper clocks \(r,s,w,x\) the true
cube numerators of §18.13 are
\(h_i=i(i-b)[1+m(i-r)]/(t+k_i)\).
Use the actual \(R_0,R_1,R_2\) moment solves there, including
the current diagonals. They are homogeneous of degrees \(3,4,4\)
in the leading three/four cubes, with each individual exponent
at most two by the square-free scaled tap equations.
Clearing the products of squared denominators gives \(F,G_1,G_2\)
of bidegrees at most \((3,3),(4,4),(4,4)\) in \(m,t\).

Each padded \(\operatorname{Res}_m(F,G_j)\) has \(t\)-degree at
most 24 and contains the exact factor \(\prod_{i=r,s,w}(t+k_i)^4\).
Indeed shift the slope to the root of \(1+m(i-r)\) for \(i=s,w\),
or reverse the homogeneous slope chart for \(i=r\), where
its root is at infinity. A cube exponent \(q\) contributes
\(q\) in that local slope coordinate and \(2-q\) in \(t+k_i\).
Thus both coefficient arrays have valuation floors \(2,1,0,\ldots\).
In the padded Sylvester matrix the first column uses a
shift-zero row. The second either uses shift one, contributing
another two, or uses the other shift-zero row; then the third
contributes at least one more beyond the first two's three.
Every determinant term has valuation at least four. The three
factors are distinct by the checked \(k\)-differences and
none vanishes at an actual regular candidate. Raw degree 24
and coprime degree-12 quotients at the split prime exclude
the regular case without assuming an actual slope leading degree.

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
with \(\texttt{--physical-ten-fourth-cube --six-shared-first-seven}\).
At \(100279\) the invisible Hankel and fixed third, ignored-tap
third, and cyclic quotient gcd/difference guards have counts
\([30,720,1800,720,720]\) and products
\([34239,26437,89766,94369,64765]\).
The divided weight and fixed-profile guard products are
\([52900,32333,94714,49063,38886]\); the two cyclic leaders give
\([76133,7293]\). Exact interpolation uses the proved degrees,
and the unit resultants lift as in §13.

<a id="1543-a-first-weighted-zero-has-all-five-proper-clocks-and-occurs-at-least-ten"></a>

### 15.43. A first weighted zero is impossible

Keep the full-six forward cubic, fully shared \(m=e=6\),
dead-literal-origin mask. If \(\eta=0\) in (20), the first
weighted site is at most nine. In particular it cannot
be at numerical zero: that receiver gives \(\eta=0\),
but its own taps exclude all positions through nine.
No other mask or unrestricted stage bound is asserted.

**Paid seventh.** As in §15.42, the reflected cubic \(u\)
has four proper blocks and the literal/weighted zero pair,
with no other numerical-zero read. Each detected proper
block needs two dead sites by the local mixed pool, the other
proper block needs one, and zero needs literal and active
nonliteral sites. The one extra dead site is at the clock
\(\theta\) of the true sixth \(e\); the dead orthogonal of the
five actual \(u\)-blocks is \(V=D_0+\mathbb R e\), where
\(D_0=\bigoplus_x\mathbb R d_x\) is algebraic. The sixth is
\(d\mathcal P_3+\mathbb R e\); either \(e\) is fifth or the
fifth is \(d\mathcal P_2\).

Let \(U\) be the five shared proper labels, \(b\) the
unshared proper one, \(P_\Lambda=XP_U\), \(q=\Delta P_\Lambda\).
For \(\eta=0\), \(q\) is a dead seventh. Its five \(u\)-block
pairings have four zero moments (cost \(7+3+3\)), and its
zero-block pairing vanishes separately by the two literal
and weighted reads. Hence \(q\in V\). Before weighted \(b\)
its proper reads are the checked nonzero \(-JP_\Lambda(x)\):
both possible marked inputs, at \(b\) and the terminal, are
future. Off \(\theta\) all those proper cubes are consequently
active and equal on repeats.

Three distinct proper \(\theta\)-states before \(b\) exhaust
that dead fibre. There \(q\) is a nonzero common linear read
of \((d,e)\), and \(d^2\) is another linear read. If the
\(q\)-coefficient of \(e\) were nonzero, elimination gives
a monic quadratic for \(d\), allowing only two states.
Thus \(q\in D_0\), the cubes tie nonzero, and the \(e\)-reads
are distinct. A fifth \(e\) would give zero \(u_\theta\)
moments of \(1,e,e^2\) (respectively \(q\), the local
pair, and the true rooted grade-thirteen pair), killing its
dead block. So the fifth is cyclic.

**Earliest folds.** In a cyclic fifth, a same-clock contrast
killing the seed and \(d\) and detecting \(e\), latest at
\(j\le7\), takes the grade-six fold of §15.26: use \(e-dR\)
to clear the rows before its last residual column \(\ell<j\).
In the applications there is at most one earlier nonliteral
\(\theta\)-read; if it must be cleared it is active. Fit its
\(e/d\) and put roots at the at most three other earlier
nonliteral active clocks. If it need not be cleared, use
\(e\). This includes the first two tied proper states and
the two nonliteral zeros with the first active.

There is no proper equal-sixth pair among the first nine
initial raws (or any shorter such prefix). For the earliest
pair at \(j\le9\), its axis difference kills \(E_6^+\). At
first detection \(7\le k\le11\), subtract the scalar model.
To fold it with \(h=14-k\), fit and subtract its true pure
reads strictly before \(\ell<j\) using seventh pures.
There are at most seven rows in this fit. Earlier
off-\(\theta\) proper reads are singleton. Three earlier
\(\theta\)-states would have tied cubes and second at most
six, already folded. Two distinct proper \(\theta\)-reads
are independent in \((d,e)\) by their common nonzero
\(q\)-read; at zero the two nonliteral directions are
independent intrinsically. Thus \(d\mathcal P_4+\mathbb R e\)
fits whenever there are at most five active numerical labels,
including a possible lone cube-zero \(\theta\)-read via \(e\).

Otherwise \(j=9,\ell=8\) and the first seven consist of
literal origin and six distinct active reads (including
nonliteral zero). A visible \(e\) fits the missing direction.
If \(e\) is zero through seven, row eight either changes
a proper cube, giving a second contrast by \(d,Cd\), or
gives a new \(e\)-read (a tied proper repeat, or the second
nonliteral at \(\theta=0\)). A genuine fifth \(e\) gives
the second contrast in the latter case. These alternatives
make \(E_5^+\) rank eight there, contradicting the nonzero
fold residual supported through eight which kills \(E_5^+\).
In the remaining cyclic alternatives use the contrast
latest at eight that kills seed and \(d\) and detects \(e\),
on the two proper or the three zero sites. The true \(e\)
itself is causal since it is zero through seven. This
also folds.

**The common eighth-site obstruction.** Suppose the first
seven are literal origin and one active site on each dead
label, and a cyclic seed/cube contrast latest at eight
detects \(e\). Its nonzero fold residual (otherwise use
\(e\) directly) kills \(E_4^+\) through seven. The degree-four scalar rank is five; \(d\) adds
the independent numerical-zero contrast, giving rank six. Since \(Cd\) has no zero contrast, it matches
\(p(C)\mathbf1\) there with \(p=XD_3,\ \deg D_3\le3\).
The genuine \(A(Cd)-\Delta p\) reads \(Jp\), including
the current diagonals. In the cyclic fifth its quadratic
multiplier has root zero at the active zero. Thus
\(J(XD_3)=X(\alpha+\gamma X)D_3\) at six labels, identically
by degree five. The lowest term gives \(\alpha=0\) and
the others \(D_3=cX^k\), \(c\ne0,\ 0\le k\le3\).

If \(q=dR_4(C)\), the active zero gives \(R_4(0)=0\)
and interpolation of \(R_4(X)/X\) through the five
proper labels requires
\[
       \sum_{x\in U}\frac{JP_\Lambda(x)}{x^{k+1}P_U'(x)}=0 .
\]
The unchanged [shared replay](dirk14-external-clock-replay.py)
with \(\texttt{--six-shared-zero-first-ninth}\) gives
primitive guard 41952 and \([6,6,6,6]\) residual roles
with products \([99504,64358,60104,26385]\) at \(100279\).

**Nine initial dead rows.** With no proper equal-sixth pair,
the exact block counts force all proper firsts, one active
nonliteral zero, and a proper \(\theta\)-triple. Its cubes tie
and fifth is cyclic. The second \(\theta\) is eight, or it
folds earlier; the third is nine. This gives the common
contrast and \(q\in D_0\). If \(q\notin d\mathcal P_4\),
it pays all of \(D_0\), so \(F_7^+=D_0+\mathbb R e\).
A contrast killing seed and \(e\) on the three proper
\(\theta\)-sites kills \(E_7^+\) and is latest at nine.
At first detection, the true \(D_0\) fits all reads before
its last residual column (at most the first seven singleton
active reads, and literal zero). The fold is impossible.
Thus \(q=dR_4(C)\) and the common obstruction applies.

**First weighted zero through nine.** From its absent
\(b\)-tap in (20), \(\eta=0\) and all scalar pools of its
actual row \(\beta\) vanish. Off-\(\theta\) proper singletons
have zero taps; \(\beta d=\beta Cd=0\) separates the possible
cubic pools at \(\theta\) and numerical zero. If only
literal/current remain, their zero-sum taps give identical
word reads, impossible.

For proper \(\theta\) the sole active nonliteral zero has
zero tap. A proper triple would fold at its second, at most
seven. A singleton or a pair with unequal cubes has zero
taps by the scalar and cubic pools. Thus the nontrivial
retap is a tied-cube pair with \(\beta e\ne0\), forcing the
cyclic fifth. Its second is eight. For \(\theta=0\), the
independent \(d,e\)-reads of the two nonliteral zeros force
\(\beta e\ne0\) or collapse, so the fifth is cyclic here too.
A first cube-zero nonliteral folds directly with \(e\),
which has no earlier read. A sole active nonliteral has
zero tap, so both are present. Their contrast killing seed
and \(d\) would fold if latest at most seven, so it is
latest at eight.

The seven preceding raws exhaust the available singleton
proper and earlier zero sites. This is the common inventory. Since \(Ae\) has a live read and seven
scalar moments bound the live seventh image by one,
\(F_7^+\cap Z=d\mathcal P_4+\mathbb R e\). The dead \(q\)
has no \(e\)-coefficient by identical reads at the tied
proper pair, or zero reads at the two independent zero
sites. Thus \(q=dR_4(C)\), again impossible. This closes
the first-weighted-zero case.

The [earlier lower-side proof](https://github.com/dzhang314/RKResearch/blob/0c771c82f76b5015dfbbdb62ad40732a704dc5e8/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1543-a-first-weighted-zero-has-all-five-proper-clocks-and-occurs-at-least-ten)
and its unchanged exact mode remain pinned.

## 16. A live literal origin delays the first nonzero live to stage nine

Fix the real width-twenty order-fourteen, twelve-dead
\(m=e=5\) mask, now with a **live literal forward origin**.
Its first nonzero live row has physical index at least
nine. Moreover zero is not a dead numerical label and
this row's proper clock \(a\) is the unique unshared
proper live clock. These local facts give the receiver bank;
§16.4 dispatches the full exclusion in this exact mask.

By §13.2, the literal live origin gives the pinned
Lobatto inventory and \(F_7^+\) is dead. The actual
\(a\)-row therefore integrates word inputs through grade
six, since their primitive discrepancies are in \(F_7^+\).
Its physical scalar prefix, including the current
diagonal, must have at least seven numerical labels:
otherwise its degree-at-most-six hull would have zero
marked input but a nonzero pinned integral to the
proper current node (the length checks of §13).
The only possible labels are \(0,a\) and the five shared
dead labels. Hence zero is not dead, \(a\) is unshared,
and all five shared proper clocks \(\Lambda\) occur
before \(a\) as dead sites. A putative \(a\)-row at
stage seven sees all singleton labels; at stage eight
exactly one proper label repeats, once.

Use the actual prefix primitive \(A_*\), output row
\(\beta^{\mathsf T}\), \(P=\prod_{x\in\Lambda}(X-x)\),
\(H=X(X-a)P\), and the degree-six cardinal weights
\(\omega_x\) to \(a\) on \(0,a,\Lambda\). The shared
[1237 replay](dirk14-twelve-dead-four-label-lobatto-replay.py)
checks the proper/current weights (\([30,6]\) factors
and products \([170,153]\)) under the finite-free
Lobatto lift of §13. In particular the current
\(\beta_a=\omega_a\) is nonzero. As in §15.31 put
\(\mathfrak w=\beta^{\mathsf T}A_*-
(\beta\odot(a-c))^{\mathsf T}\).
Its six scalar moments through degree five vanish by
the genuine degree-six row, giving clock pools
\(\kappa/H'(x)\) with \(\kappa=\beta_a^2H'(a)\)
from the actual last column. The physical origin
and current pure reads vanish. The four paid moments
of \(d=d^+\) thus give \(T_d(x)=\Gamma/P'(x)\) on
the proper shared labels.

If \(\Gamma\ne0\), choose two proper shared labels
\(\mu,\nu\), including the repeat if present, and
mask \(L=(X-\mu)(X-\nu)\). The test
\(\mathfrak w L(C)d=0\) costs at most grade six at
\(\beta\); it removes all reads at both labels.
For the other three proper singleton labels \(B\),
put \(P_B=\prod_{x\in B}(X-x)\), \(U_x=H'(x)\omega_x\).
This gives \(\sum_{x\in B}1/[P_B'(x)U_x]=0\).
By the signed Gram calculation of §15.31, now for
density \(t(t-a)L(t)\), it demands
\(M_0M_2-M_1^2=0\), with
\(M_j=\int_0^a t^{1+j}(t-a)L(t)\,dt\).
The three cardinal weights \(U_x/P_B'(x)\) are
nonzero, so the Gram is invertible.
At a place over 5, \(D_6\bmod5=4(X-3)^6\) and all
proper roots reduce to 3. Scale \(t=ax\): the residues
of \(5M_j/a^{5+j}\), \(j=0,1,2\), are the degree-four
coefficients of \(x^{1+j}(x-1)(x-\mu/a)(x-\nu/a)\),
namely \(1,-3,3\). All other integration denominators
are units. Thus \(25(M_0M_2-M_1^2)/a^{12}\equiv3-9\ne0\).

At stage seven the first proper stage is physical 2,
with true cubic \(c_2^3/6\ne0\) by the exact second
primitive. Its singleton weight is nonzero, so
the excluded \(\Gamma\ne0\) case applies. At stage
eight, \(\Gamma=0\) makes \(d\) vanish except at the
repeated pair \(\mu\), the first proper clock. Both
\(\beta d=\mathfrak w d=0\) are paid, so their raw
two-coordinate rows there are proportional, with
ratio \(\kappa/[\omega_\mu H'(\mu)]\) by the scalar
pools. Consequently for every genuine fourth pure
\(f\), its true proper \(\beta,\mathfrak w\) pools are
\(\omega_x f_x,\kappa f_x/H'(x)\), respectively,
for the same effective values \(f_x\)
(the \(\beta\)-pool divided by \(\omega_x\)).
No repeated individual tap is identified with a pool.

The paid \(\mathfrak w f,\mathfrak w Cf\) tests make the
interpolant \(q\) of \(f_x/[x(x-a)]\) on the five
proper labels have degree at most two. The signed
weights \(H'(x)\omega_x/P'(x)\) integrate degree at
most four against \(t(t-a)\) to \(a\). Hence the
three true \(\beta C^j f\) moments (\(j=0,1,2\))
give vanishing \(qR\) integrals for every \(R\) of
degree at most two. Take \(R=q\): since \(0<a<1\)
the density is strictly negative inside, so \(q=0\).
This would make every proper effective fourth read
zero. At the second distinct proper singleton \(v\),
the genuine fourth discrepancy of \(X(X-\mu)(X-v)\)
has the nonzero read \(v^3(v-2\mu)/12\), by its
true zero marked input and the pinned length-two
test. That excludes stage eight and proves the claim.

### 16.1. Nonzero reflected cubic pools force equality

In this same live-literal-origin chart let \(r=1-a\) be
the reflected clock of the second live row, and let \(R\)
be its actual five-label reflected cubic pool. If
\(R\ne0\), the first nonzero forward live row is exactly
nine, with exactly five later dead rows. This leaves
the zero-pool case open.

The strict reverse prefix at \(r\) has seeded labels
\(0,S\), where \(S\) consists of the other five proper
Lobatto roots. Numerical unit is unshared at the
reflected literal-forward-origin row, outside this
prefix. The actual shared localization of §15.1 applies
without a dead-literal-origin hypothesis: \(F_7^-\)
vanishes at \(r\), and the literal reflected origin
is pure-zero. Its normalized actual scalar receiver
weights are the degree-six cardinal integrals
\(\omega_x\) to \(r\) on \(0,r,S\). The four paid
\(NY^j d^-\) reads at \(r\), \(j\le3\), give the
normalized cubic pools \(\Gamma/P_S'(x)\), \(\Gamma\ne0\).
Hence the actual weighted repeat mask of §15.27
applies with this \(h=1\) inventory. Its causal seed
normalization and actual grades are unchanged. The
only new guard is the nonzero scalar mask sum for
each erased subset of the five shared labels of
size at most two. The shared split-1237 replay in
§16 checks \([6,30,60]\) roles and products
\([1197,404,968]\). There must be at least three
numerical labels with a nonzero later dead cubic.

Here is a direct grade-seven test if there are exactly
three such active labels \(U\), allowing additional
physical duplicates or silent sites. Write
\(p=\prod_{x\in U}(X-x)\), \(H=XP_S\), and use
\(\Phi=\Delta^-(H)\) of §15.34, reading \(-JH(Y)g\)
on the actual strict prefix. There \(K_7+\mathbb R\Phi\)
has rank six, from the three active dead labels,
the two unpaired live cubics read by nonzero pools,
and the nonzero live \(\Phi\) with zero dead reads.
The actual dead restriction of \(K_7\) has rank three.
For the two unpaired shared labels \(a_0,a_1\) the
actual pure \(p(Y)d^-/\Gamma\in F_6^-\) reads
\(f_0(Y)g\), with \(f_0(a_i)=
1/[\omega_{a_i}(a_i-a_{1-i})]\), zero elsewhere on
\(0,S\). Its primitive minus \(\Delta^-(f_0)\)
reads \(Jf_0(Y)g\) and is a dead-zero seventh pure.

If the true dead restriction of \(F_6^-\) has rank
larger than three, choose one sixth pure independent
of \(K_7\) on that mask. Together with \(K_7,\Phi\)
it fills \(F_7^-\), so the new sixth coefficient
in any dead-zero seventh pure vanishes. The zero dead
read of a remaining \(K_7+\mathbb R\Phi\) pure forces
its \(K_7\) polynomial coefficient to vanish at all
active labels. Applied to the preceding \(Jf_0\)
primitive, this would make \(Jf_0/JH\) agree across
the three active live labels, contrary to the
cross-products (26) with the current five-proper
role inventory.

If the dead rank is three, the actual dead-zero
\(F_6^-\) kernel has dimension two and is injective
on the prefix: otherwise an invisible sixth pure
and both advances lie in the same at-most-one-
dimensional seventh prefix kernel, contradicting
full \(E_{11}^+\) as in §15.34. Its scalar profiles
\(f\) have \(\sum_S\omega_x f(x)=0\) by the true
unshared \(Nv\) read at \(r\). They cannot all be
supported only at the two unpaired sites, which
would leave at most one dimension after the balance.
In \(F_7^-\) the dead-zero kernel has dimension at most four
and the two independent unpaired axes \(p(Y)d^-\),
\(Yp(Y)d^-\) vanish on the paired live sites. Thus
its paired projection has dimension at most two.
After dividing by the individual live seeds it
contains \(C=JH\), \(L=Jf_0\), and \(f,Xf,Jf\) for
every sixth-kernel \(f\), using actual word advances
and the true \(Nv-\Delta^-(f)\) read. This accounts
for all dead sites, including silent extras.

On the three paired labels take \(\ell=C\times L\).
Its three components are nonzero by (26).
Then \(A=\ell\cdot(XC)\), \(B=\ell\cdot(XL)\) are
not both zero: otherwise \(X\ell\) would be a
multiple of \(\ell\), impossible on three distinct
labels with all three components nonzero. The
conditions on \(f,Xf\) force a nonzero paired
\(f\) to be proportional to \(BC-AL\). Scale to
that vector, subtract an \(f_0\) multiple to set
the first unpaired value zero, and use the balance
to fix the second. Now the required \(\ell\cdot Jf=0\)
fails in every role. The shared replay gives 180
cross-products with product 1158 and 60 residuals
with product 552. Neither case uses a folded crop.

If there were at most four physical later dead
rows, the remaining possibility would be four
distinct active copies. The actual four-active
grade-seven kernel of §15.34 does not assume cyclic
fifths and transfers unchanged: it uses the same
\(K_7,\Phi\), actual unshared grade-seven zero, one
unpaired axis, and two affine tests on the four
paired lives. Its projective quartic test at
\(h=1\) gives 30 proper-unpaired roles, product 302.
All tests use the monic ordered-root lift of §13
and the shown nonzero cardinal and primitive
denominators. Thus at least five dead rows follow
the second live. There are six live rows after it,
so it is no later than physical nine, as claimed.

<a id="162-two-doubled-clocks-with-nonzero-cubic-reads"></a>

### 16.2. The shared aligned fourth and fifth tests

Use an actual normalized word receiver \(r\), with five other
proper nodes \(S\), literal zero, and nonzero proper scalar
weights \(\omega_x\). Write \(P_S=\prod_{x\in S}(X-x)\),
\(H=X(X-r)P_S\), and let
\(\mathfrak w=\beta N-\beta(rI-Y)\).
Its seeded clock pools are \(\kappa/H'(x)\) with
\(\kappa=\omega_r^2H'(r)\ne0\), as in §16. A pure has
**aligned** proper reads \(f_x\) when the actual
\(\beta,\mathfrak w\) block reads are respectively
\(\omega_x f_x,\kappa f_x/H'(x)\); this is not an
identification of a raw repeated-clock tap with its pool.

For an aligned fourth pure, the paid
\(\mathfrak w f,\mathfrak w Yf\) tests make the
interpolant of \(q_x=f_x/[x(x-r)]\) on \(S\) have
degree at most two, by its two highest divided differences.
The weights \(H'(x)\omega_x/P_S'(x)\) integrate through
degree four with density \(t(t-r)\,dt\) to \(r\), by the
degree-six scalar cardinal rule. Thus the three
\(\beta Y^j f\) tests, \(j\le2\), make \(q\) orthogonal
to itself, forcing \(q=0\) by the definite sign on
\(0<t<r\). For an aligned fifth pure the paid tests
\(\mathfrak w f,\beta f,\beta Yf\) give degree at most
three and orthogonality to \(1,X\). The two-dimensional
shape on \(S\) is consequently
\[
 \operatorname{span}(B_2,B_3),\qquad
 B_2=X(X-r)(5X^2-5rX+r^2),\quad
 B_3=X(X-r)(14X^3-21rX^2+9r^2X-r^3).
\]
The displayed polynomials follow by integrating the
two moments; definiteness gives rank two of the moment
constraints.

In particular, when the first three proper measurements
at distinct \(U\subset S\) have the integral
\(J(X\prod_{x\in U}(X-x))\) as an actual fifth read,
its three reads must belong to this same shape. The
three columns \(B_2,B_3,J(X\prod_{x\in U}(X-x))\)
instead have a nonzero determinant on every one of
the 60 split-1237 roles, product 154. This is the
same retained [exact replay](dirk14-twelve-dead-four-label-lobatto-replay.py),
with the usual proper-root lift of §13.

<a id="163-one-tripled-early-clock"></a>

### 16.3. The trace off one marked clock

Let \(t\in S\) be the only unaligned fibre, and let
\(B=S\setminus\{t\}\). Suppose a genuine profile \(f\)
has aligned unit-seeded measurement reads on \(B\),
and the tests
\(\mathfrak w(Y-t)f,\beta(Y-t)f,\beta Y(Y-t)f\)
are paid. These tests erase the entire \(t\)-fibre.
Since \((x-t)/P_S'(x)=1/P_B'(x)\), the first test
makes the interpolant of \(f_x/[x(x-r)]\) on \(B\)
have degree at most two. The other two tests, by
the degree-four weighted cardinal rule in §16.2,
make it orthogonal to \(1,X\) for
\(s(s-r)(s-t)\,ds\) on \([0,r]\). Thus the read
shape is a line \(V_t(x)=x(x-r)G_t(x)\), with
\(G_t\) the cross-product of the two moment rows.

The moment rows are independent and \(V_t(x)\)
is nonzero on \(B\). Indeed all proper roots
reduce to 3 at a place above 5 (§16). Scale \(s=rz\).
The residues of
\(5\int_0^1z^{1+j}(z-1)(z-t/r)\,dz\) for \(0\le j\le3\)
are \(0,1,-2,1\). Their two consecutive moment
rows have cross-product with coefficients \(2,3,4\)
in ascending order; its value is 4 at \(x/r=1\).
This uses no division by a colliding proper
difference. The replay retains this scale choice
as \(\texttt{stage9_trace}\).

<a id="164-one-doubled-clock-with-nonzero-cubic-reads"></a>

### 16.4. The orientation with at most three extra sites

At the actual first proper live stage \(k\), the
seven-node argument at the start of §16 gives all
five shared proper labels strictly before it.
There are \(k-7\) extra physical sites beyond
\(0,S\) in the strict forward prefix. The strict
reflected prefix has the other six live sites and
\(14-k\) extra dead sites. These extra counts sum
to seven, so choose an orientation with at most
three. The actual receiver has the word bank of
§16.1 in reflection or §16.6 forward. Nonzero
cubic pools would require at least five extras by
the word argument there. Thus the chosen receiver
has zero cubic pools.

For the zero-pool arguments, pad this strict
prefix to exactly three extras, if necessary.
Insert coordinates immediately before the actual
receiver, after every original strict predecessor,
at any shared **proper** clock. Give each inserted
coordinate zero seed and a zero row and column of
the primitive. Extend the actual word system and
its profiles by zero there; \(N,Y\), scalar marked
inputs, pure discrepancies, \(\beta,\mathfrak w\)
and all paid tests then have their exact original
values on the real coordinates. This is a formal
word extension only. No ordinary tableau, full
augmented \(E_{11}\), or augmented width bound is
claimed. The first two original proper seeded
positions are unchanged (§16.5), as are all required
word ranks and the pure-zero literal/current
anchors. The added rows have no nonzero cubic
or raw tap and are not pivots for any causal
concentration below.

A cubic-active label needs an extra site: an
original singleton has one nonzero seeded scalar
tap and its cubic pool is zero. The actual first
proper cubic is nonzero, so there are one, two
or three active labels. Three requires three
real extras and is excluded by §16.7. Two is
excluded by §16.9 and one by §16.10. The latter
two arguments use only the stated original
prefix visibility and preserved word bank.
In particular a dummy cannot be a true lifted
spare coordinate, a seeded measurement, or the
nonzero raw spare in the last-column argument.
This exhausts the chosen orientation and excludes
the stated live-literal-origin family.

<a id="165-at-least-three-dead-stages-follow-when-the-reflected-pool-vanishes"></a>

### 16.5. Original visibility and preserved earlier checks

The [leading two-seed-clock lemma](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#1-a-general-leading-two-seed-clock-lemma)
applied **before padding** makes the first three
original coordinates of both orientations seeded
and distinct. In this mask the first is the
literal zero, the next two are proper, and
\(d_u/g_u=u^3/6\ne0\) at the first proper row, by
the exact second primitive. This includes the
original reflected physical 19 and 18. Later
equal-clock causal changes leave the first
occurrences at these two clocks seeded.

The full physical-nine exclusions and the
at-most-two-late reflected proof are preserved
in [the earlier proof and receipts](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#162-two-doubled-clocks-with-nonzero-cubic-reads)
and their [immutable exact runner](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/dirk14-twelve-dead-four-label-lobatto-replay.py).
They are not needed by the shorter dispatch.
The active stage-eight local calculation at the
start of §16 remains an independent provider
for adjacent masks.

### 16.6. The forward cubic pools vanish in both remaining placements

**Scope.** Real width-twenty ordinary order-fourteen DIRK
with twelve dead output weights, fully shared \(m=e=5\),
and live literal forward origin. At the first proper live
physical stage \(k\), if \(k\le11\), the **actual forward**
cubic pools are zero. This includes early inventories with
three or four repeated labels, which the two-label signed
mask alone does not erase. It does not assume a value of the
reflected pools.

By §16 the current clock \(a\) is the unique unshared proper
live label. Its strict physical prefix uses precisely the
six numerical labels \(0,\Lambda\), where \(\Lambda\) is the
set of the other five proper Lobatto roots; only the literal
origin is live. The actual receiver is word-exact through
grade six, and all forward \(F_7^+\) pures vanish at the
current live site by §13.2. The literal origin has no pure
read. The tight borders give true \(f_6^+=5,f_7^+=7\) and
full opposite \(E_{11}^-\).

To put the forward crop into the actual §16.1 form, for
each repeated proper label subtract its first physical
coordinate from every later same-clock coordinate strictly
before \(k\). This is an invertible lower triangular map
\(S\) commuting with \(C\), and it changes neither the
literal origin nor the current coordinate. Apply the
full numerical word change of basis
\(N'=SAS^{-1},\,g'=S\mathbf1\), with unchanged \(C\); the
output covector is \(b^{\mathsf T}S^{-1}\). Word profiles
and pures are transformed by \(S\); the opposite ones
are transformed by \(S^{-\mathsf T}\), since its operator
is the transpose, its clock is \(I-C\), and its seed is
\(S^{-\mathsf T}b\). Thus all required full and cropped
word ranks and causal advances are the true transported
ones. There is no assertion that the transformed method
is ordinary rooted-order with the new seed. In fact the
output \(b\) is unchanged here because every altered row
is dead.

The new strict prefix has exactly one nonzero seed at
each label \(0,\Lambda\), and \(k-7\) seed-zero sites on
\(\Lambda\). The actual \(a\)-row is \(\beta'=\beta S^{-1}\)
and its seed is still one, so its true scalar cardinal
weights and its cubic pools are unchanged. Explicitly,
for a clock-block projection \(P_x\),
\(\beta'P_x(Sd)=\beta P_x d\) since \(S\) commutes with
\(P_x\). The current seventh pure remains zero.

Now use the word argument of §16.1 in this orientation,
with \(r=a\), \(S_{\rm labels}=\Lambda\), and the same
seven scalar nodes. All numerical guards are unchanged:
the weighted masks force at least three active seed-zero
labels on nonzero pools, the three-active grade-seven
kernel handles any number of extra sites, and if there
are four such sites with four active labels the
four-active quartic kernel applies. These arguments only
need the causal seeded crop, its actual output through
grade six, vanishing \(F_7\) at that output, and the
tight sixth/seventh/full-opposite word ranks just
transported. The parameter convention \(h=1\) simply
means the omitted eighth Lobatto label is the literal
unit, not a further assumption on orientation. Thus
nonzero forward pools require at least five seed-zero
extras, contrary to \(k-7\le4\). No new arithmetic is
needed.

In particular the forward orientation chosen by §16.4
with at most three extras must have zero cubic pools.

### 16.7. One proof for three distinct active doubled labels

In the real ordinary order-14, width-20, fully shared twelve-zero-weight
family with a live literal forward origin, the following two inventories
are impossible:

- The first proper live stage is stage ten. Among its eight preceding
  zero-weight stages, three distinct proper abscissae are doubled and
  each such pair has a nonzero forward cubic read.
- The first proper live stage is stage eleven. Its three following
  zero-weight stages have distinct proper reflected abscissae and each
  has a nonzero reflected cubic read.

The two statements reduce to the same paired word problem. In the
first, take receiver clock \(r=c_{10}\), primitive \(N=A\),
clock \(Y=C\), and seed \(g=\mathbf1\); in the second, take
\(r=1-c_{11}\), \(N=A^{\mathsf T}\) in reverse, \(Y=I-C\),
and \(g=b\). Use \(d\) for the actual cubic discrepancy in the
chosen orientation. In either orientation let \(S\) be the other five
proper Lobatto roots. The numerical strict prefix consists of the
literal zero and five proper labels \(S\), with three of those
proper labels doubled and two singleton. In reverse each pair
initially has one seeded live coordinate and one seed-zero coordinate;
in forward both coordinates initially have unit seed. The three
paired cubic two-vectors are nonzero by hypothesis. This is the zero-pool alternative of §16.4; in the other alternative
§§16.1 and 16.6 already exclude the chosen orientation. The receiver integrates word
inputs through grade six; the literal origin and actual current
\(r\) have zero pure reads. The tight word border gives
\(f_5\le4\), \(f_6=5\), and the true cardinal weights on proper
labels are nonzero (§§16–16.1).

In a normalized crop let \(\beta\) be the actual receiver row,
\(\mathfrak w=\beta^{\mathsf T}N-(\beta\odot(r-y))^{\mathsf T}\).
Write \(y_i=Y_{ii}\). The **seed-weighted** scalar row pools
\(\sum_{i:Y_i=x}\beta_i g_i\) and
\(\sum_{i:Y_i=x}\mathfrak w_i g_i\) are respectively
\(\omega_x\) and \(\kappa/H'(x)\), \(H=X(X-r)\prod_S(X-x)\);
these are the actual scalar moment identities of §16.1.
Outside the three paired labels the live cubic is zero since
\(R=0\). At each pair the two raw rows \(\beta,\mathfrak w\)
annihilate its cubic two-vector: the first does by \(R=0\)
and the second by the three paid \(\mathfrak w Y^j d=0\)
tests on the three distinct active clocks. Thus they are
proportional there, since each cubic two-vector is nonzero.

Causally concentrate each pair's raw receiver row at its
latest nonzero-raw-tap coordinate by a same-clock shear:
absorb the earlier coefficient using its ratio to the later
(if the later is nonzero), otherwise keep the earlier.
This carries the seed and also concentrates \(\mathfrak w\)
by proportionality. The resulting measurement seed is
nonzero because its clock scalar pool \(\omega_x\) is nonzero.
Normalize the measurement seeds to one, retaining each dirty
axis's actual seed, which may be zero. All true word profiles
and the tight rank bounds survive as simultaneous similarities
commuting with the clock. No ordinary adjoint products are
used. There are now five proper measurement coordinates with
actual raw \(\beta,\mathfrak w\) weights \(\omega_x,\kappa/H'(x)\),
and three dirty axes (one per active clock) with both raw
weights zero. The cubic is nonzero on every dirty axis and
zero at measurements and anchors. Hence \(d,Yd,Y^2d\) span
the three dirty axes on this crop.

The signed measurement Gram as in §16 gives zero fourth
measurements: for \(f\in F_4\), the two genuine
\(\mathfrak w f,\mathfrak w Yf\) tests put the interpolant of
\(f_x/[x(x-r)]\) in degree at most two, and the three true
\(\beta Y^j f=0\) tests force orthogonality to itself for
the definite density \(t(t-r)\) to \(r\). Fifth measurements
lie in the two-dimensional scalar shape
\[
 \mathcal B=\operatorname{span}\{B_2,B_3\},\quad
 B_j=X(X-r)Q_j,\qquad
 Q_2=5X^2-5rX+r^2,\quad Q_3=14X^3-21rX^2+9r^2X-r^3 .
\]
Indeed the paid fifth \(\mathfrak w f,\beta f,\beta Yf\)
give degree at most three and orthogonality to \(1,X\)
for that same density by the true cardinal formula.
The dirty-axis kernel has rank at least three from \(K_5\);
thus the fifth measurement rank is at most one and the
sixth measurement rank is at most two.

**A nonzero fifth measurement.** The two actual scalar moments and
nonzero proper weights force at least three nonzero measurements of
its generator \(\psi\). Thus \(\psi,X\psi\) fill the true measured
sixth. The three actual fifth axes \(d,Yd,Y^2d\) pay every hidden
mark, so §16.7a excludes the rank-one bank. The
[earlier Cramer proof](https://github.com/dzhang314/RKResearch/blob/97bc942e4c3c2a7f08b43293bc947a5bc255bba0/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#167-one-proof-for-three-distinct-active-doubled-labels)
and its 30/701/547 check remain the provider for the unit-inclusive
transfer in §17.

**Zero fifth measurements.** Every clean proper
measurement integrates true scalar powers through
degree four at its row, since all its \(F_5^-\) reads
vanish. At the first such measurement, if fewer than
three genuinely seeded dirty axes preceded it, the
scalar hull of all available seeded labels including
the current one would have degree at most four and
nonzero integral by the pinned length checks. This
is impossible. Thus the three dirty axes occupy the
first three nonzero proper slots \(u,v,w\), all with
nonzero seed. In particular the first clean measurement
\(x\) cannot repeat one of those clocks (same hull
argument), so \(x\) is a singleton. After the
normalization any still seeded dirty axis can itself
be scaled to unit seed, which preserves its zero raw
output taps. Through \(x\) there are exactly the five
distinct physical scalar inputs \(0,u,v,w,x\).

Let \(W_i\) be the degree-four cardinal integral to
\(x\) for its actual taps from \(i=u,v,w\); these are
nonzero by the exact guard. The true \(Nd\) and \(NYd\)
reads at \(x\) vanish (grades four and five). Since
\(d_x=0\), the actual head cubics therefore satisfy
\[
                   d_i=\Gamma/[W_i P'_{uvw}(i)],\qquad
 P_{uvw}=(X-u)(X-v)(X-w),\quad \Gamma\ne0 .
\]
There are two possibilities for the next clean
measurement (all dirty axes are already past).

* If it is the first copy at \(t\in\{u,v,w\}\), the
  scalar pools are the degree-four cardinals to \(t\)
  on \(0,u,v,w,x\). The typed row \(N(Y-t)d=0\)
  eliminates the repeated clock's raw tap; all other
  head taps are actual singleton cardinals. The
  resulting sum cannot vanish: all 1080 roles give
  nonzero residual (product 292), and the common
  \(W_i\) guards give product 207.
* Otherwise it is the last singleton \(y\), before any
  copy. At this row the true six scalar inputs are
  \(0,u,v,w,x,y\). Its taps are degree-five cardinal
  integrals to \(y\), plus their \(X^5\) coefficients
  times the single true sixth read \(\Delta(X^5)_y\);
  the lower primitive discrepancies are zero. In the
  two rows \(Nd=NYd=0\), eliminate that read by the
  \(2\times2\) determinant of constant and linear
  coefficients. No slope is divided. The 720 ordered
  distinct proper roles give nonzero product 766.

Every check uses the same split-1237 monic ordered-root
algebra of §13. Proper cardinal differences and \(W_i\)
are guarded; antiderivative denominators are within the
same small paid range. The residuals use only the physical
head taps just proved singleton; no other placement claim
or ordinary rooted identity in the re-expressed crop is used.

### 16.7a. Three actual passive reads exclude a rank-one fifth

Suppose a genuine passive fifth \(z\) spans the passive fifth and the
sixth restricts to \(z\mathcal P_1\). Match all other marked inputs by
actual fifth coordinate lifts. Through the first three distinct seeded
proper labels \(R\) from the six pinned proper roots, the only other
seed-carrying passive labels allowed are zeros with zero fifth read.
Seed-zero rows can have other clocks.

For each passive clock subtract from every later row its carried
seed ratio times the first seeded same-clock row. This clears the
later seeds. The invertible lower triangular, clock-commuting map
conjugates the primitive and carries the true word flags and hidden
coordinate lifts; no rooted products are transported.

Put \(K=XP_R\). Through the actual third read, \(K,XK\) mark only
the paid hidden coordinates. Their compensated sixths read
\(A=JK|_R,B=J(XK)|_R\) after seed division. Section 2 gives rank two.
An earlier seed-zero site with nonzero \(z\) would force the two
affine multipliers to share its clock root, making their rank at
most one. Thus each such actual spare has zero \(z\)-read on this cut.

The fixed cross \(\ell=A\times B\) has nonzero components. As
\(\ell\) kills \(z,Xz\), the proper seed-divided profile is proportional
to \(z_x=1/(\ell_xP_R'(x))\). Fit it by \(p_z=\sum_{x\in R}z_xL_x\)
on \(0,R\). This matches the whole passive cut, including the
unseeded rows, and the hidden marks cost at most five. Hence the
actual sixth primitive requires \(\ell^{\mathsf T}Jp_z|_R=0\).
The [shared replay](dirk14-six-proper-current-repeat-replay.py)
\(\texttt{--rank-one-three-passive-reads}\) checks all 20 unordered
proper triples at each of \(1237,100279\), with cross-component and
forbidden primitive products \([1068,172]\), \([56369,18292]\).
The fixed minors lift by §13. No spare contrast or fourth read is needed.

### 16.8. Four distinct active doubled labels

**Scope.** Real ordinary order-fourteen width-twenty DIRK,
exactly twelve dead output weights, fully shared \(m=e=5\),
live literal forward origin. Suppose the first proper live
row is physical eleven and the nine dead predecessors
consist of four doubled proper labels and one singleton.
If each doubled block contains a nonzero forward cubic
read, this inventory is impossible. This is not a claim
about inactive pairs, higher repeats, all stage eleven,
or a reflected crop with initially seed-zero axes.

For the forward proof, use the forward-pool transfer: this actual receiver's
forward cubic pools vanish. The initial word seed is one,
ordinary \(F_7^+\) vanishes at the receiver, and its actual
row integrates through input grade six on the seven
scalar nodes of §16. In particular its proper scalar taps
are nonzero. By the zero cubic pools its singleton has
zero cubic. As in the shared no-spare lemma, at each of
the four pairs causally concentrate the raw \(\beta\)-row
at the latest nonzero output tap, with its seed carried.
This is only the \(\beta\) concentration; we do not
assume that four \(\mathfrak w\)-axis taps vanish.
The measurement seed is nonzero by the nonzero scalar
\(\omega_x\), and is normalized to one. The other row
of each pair is a nonzero dirty cubic axis with zero
raw \(\beta\) tap. **Every dirty axis is seeded**: if
the later tap was nonzero the dirty row is the
untouched earlier coordinate, and otherwise there
was no shear and the dirty row is the untouched
later coordinate. Thus all dirty seeds stay one
in this forward application. Simultaneous causal
clock-preserving changes retain the actual word data
and \(f_5\le4,f_6=5\); no ordinary order is asserted
for the changed seed.

We can now use the orientation-free part of §15.23.
The four distinct dirty axes give four independent
actual \(d,Cd,C^2d,C^3d\) in the sixth prefix space.
Thus its measurement rank is at most one. Any fifth
measurement profile and its clock advance lie in that
line. The distinct measurement clocks and the paid
\(\beta f=0\) with nonzero measurement weights rule
out a nonzero line invariant under the clock. So all
measurements are fifth-clean.

If the fifth prefix filled the four dirty axes,
their individual primitive columns on measurements
would have rank at most one (use actual fifth
preimages and causality). The first two nonorigin
measurements have distinct clocks \(w,x\), and the
first has some nonzero axis tap (otherwise its
only effective scalar inputs are \(0,w\)).
Subtract a multiple of the two actual scalar
rows to cancel all four axis inputs; the remaining
evaluations are at \(0,w,x\) only. The two polynomials
\(p=X(X-w)(X-x)\) and \(Xp\) give the nonzero
§15.23 determinant \(-w^3x^3(x-w)^3/120\),
a contradiction. Hence the actual fifth prefix is
\(d\mathcal P_2(C)\), and the fourth is
\(d\mathcal P_1(C)\) by the clock advance on four
distinct axes.

The first proper measurement has at least three
earlier axes, or its zero-input scalar hull
(including its own clock) would have degree at
most four and nonzero pinned integral. If exactly
three axes precede it, this measurement is
distinct from them for the same reason. The
unchanged local first-clean test of §15.10 then
uses its exact degree-four cardinal row and
actual \(Ad=ACd=0\) to reconstruct the first
three axis cubics and contradict the actual
third-axis scalar and \(Ad\) reads. Its old 840
ordered roles cover four distinct proper clocks.
Thus the first four proper slots are the four
seeded axes. If the first measurement is a copy
of one of these, its fifth-clean degree-four
pools and actual typed \(A(C-\mu)d=0\) are
precisely the proper first-copy tests in §15.11,
whose 720 roles per marked position include
every all-proper ordered quartet. This leaves
only the unpaired fifth proper clock.

For that first unpaired clock, the identical
first-unpaired fifth-clean norm of §15.23 applies.
It needs only the four preceding genuine seeded
axes and their cyclic ratios, the actual fifth
cleanliness \(d_y=D_{5,y}=0\), and the actual
\(Ad=A Cd=0\) at the six-input row \(y\). The
two typed equations eliminate its actual diagonal;
the fixed \(t^3F_2\) boundary factor and resultant quotient
are unchanged. The [padded retention](#padded-one-ghost-quotient)
covers a finite actual profile on \(F_2=0\). There is no forward nonzero-pool
assumption and no division by the geometric
diagonal or \(q_1\). The old 1800 roles have
a unit among the five chosen labels. Widen just
this *existing* norm loop and its already paid
boundary guards to the 720 ordered all-proper
five-tuples at 100279 (one omitted proper
receiver). Every norm is again nonzero, product
64359. Earlier formulae and older roles are
unchanged. This excludes the all-active
four-pair forward inventory.

**Reflected application.** In the same family, suppose the first
proper live stage is ten and the four later dead stages occur
at distinct proper reflected abscissae, each with nonzero
reverse cubic. The actual \(R=0\) receiver at \(r=1-a\) has the
same five paired or singleton proper labels and input grade-six
bank of §16.1. Its strict prefix initially has one live seed at
each label of \(0,S\) and four seed-zero copies. Concentrate only
the actual \(\beta\) row as in the forward proof. If the later tap is nonzero, only the later row is changed,
and the dirty axis is the original earlier row. Otherwise
there is no shear, and the dirty axis is the original later
row. Thus in either ordering a physical row that is a dirty
axis keeps its original zero/nonzero seed, up to a
nonzero scaling.
The cubic at the unpaired live site vanishes by its nonzero weight.
The word rank argument above transfers without any change, using
\(Y=I-C\) and \(N=A^{\mathsf T}\) in reverse. In particular the
measurements are fifth-clean and the true fifth and fourth prefix
profiles are \(d\mathcal P_2(Y)\) and \(d\mathcal P_1(Y)\).

The first proper measurement must have at least three
earlier **seeded** axes (otherwise the hull of its entire
available seeded clocks, including its current clock,
has degree at most four and a nonzero pinned integral,
contrary to actual fifth cleanness). If exactly three
physical axes precede it, all three must therefore be
seeded, and its clock must be distinct from them by the
same hull test. The old first-clean check of §15.10 applies:
the actual degree-four cardinal row and \(Nd=NYd=0\)
reconstruct the earlier cubics for the true third-axis
test. Its 840 ordered roles already include all proper
quartets. Thus the first four actual nonorigin slots
are the four axes. Physical 19 and 18 are originally
live by the independent word-only seed visibility at
§16.5, so, as dirty axes, their seeds are untouched.
The first measurement needs at least three seeded
axes among these four physical axes; this rules out
two zero seeds immediately. Therefore any lone zero
seed lies at the third or fourth axis, not at 19/18.

For a third- or fourth-axis zero seed, the previously
tracked §15.23 typed guards already cover the
all-proper inventory. The shared replay's
reverse_four_axis_seed_guards uses labels=[1]+proper,
with every ordered four-axis tuple and every first
measurement clock outside the three seeded axes.
Thus it includes all actual proper-only roles, even
if the first measurement clock equals the zero-seed
axis clock, under the original [3360,3360] role counts
and [81352,58609] products. No additional zero-seed
replay is needed.

If all four axes are seeded, the proper-copy and all-proper
unpaired checks are exactly those of the forward case, including
the 720/64359 norm. This completes the reflected case with no new
arithmetic or ordinary adjoint assumption. Repeated or inactive
copies are not covered.

### 16.9. Exactly two cubic-active abscissae among three extra sites

**Scope and actual bank.** In either chronological word
orientation take the seven-node proper receiver bank of the
live-literal-origin, fully shared twelve-dead width-twenty
ordinary DIRK14 chart, including the inert zero-seed padding of §16.4.
The current proper node \(r\) and literal
origin are true zero pure reads, the genuine output is exact
through input grade six, and \(f_6=5\). There are five other
distinct proper labels \(S\), with actual nonzero scalar
cardinals \(\omega_x\), and exactly three extra physical sites
on these labels in the strict prefix (beyond one per proper
label and literal zero). The actual cubic pools at the
receiver all vanish. An active numerical block has a nonzero
actual cubic read somewhere in it. We exclude **exactly two**
active blocks. This applies to either chosen zero-pool receiver of §16.4;
it neither assumes nor concludes rooted order for a
transformed orientation.

Use the genuine primitive \(N\), clock \(Y\), seed \(g\),
cubic \(d=\Delta(X^2)\), output row \(\beta\), and
\(\mathfrak w=\beta N-(\beta\odot(r-c))^{\mathsf T}\).
The seeded scalar pools are respectively
\(\omega_x\) and \(\kappa/H'(x)\), \(H=X(X-r)P\),
\(P=\prod_S(X-x)\), by the true output tests.
On each active block both raw rows annihilate the cubic:
for \(\beta\) this is the zero pool, and the paid
\(\mathfrak w d,\mathfrak w Yd\) separate the two blocks.
On each block causally clear all cubic reads after its
earliest nonzero cubic via equal-clock subtraction.
Conjugate the primitive, carry the seed and both raw rows.
The only remaining nonzero cubic reads are two dirty
axes on distinct clocks, with zero raw \(\beta,\mathfrak w\)
taps. Their span is the two-dimensional subspace of the fourth prefix flag
\(U_0=\operatorname{span}(d,Yd)\) supported on those two axes.
The remaining strict proper sites consist of one per
label except one label \(t\) with two non-dirty physical
coordinates. Normalize any nonzero non-dirty seeds as
needed. Their seeded pools remain unchanged; on the
four singleton coordinates \(B=S\setminus\{t\}\) their
seeds are nonzero by the scalar guard. No componentwise
product is used.

**A shared fifth-rank floor.** At the first two distinct seeded
non-dirty proper reads \(x,y\), the inputs in
\(X(X-x)(X-y)\mathcal P_1\) vanish through that cut except on the
two true fourth axes. These match every exceptional mark, so §2's
paid primitive rank gives two independent fifth reads, including
when \(t\) repeats or a spare seed vanishes.

**Independent raw \(t\)-pair.** Suppose the raw
\(\beta,\mathfrak w\) rows on the two non-dirty \(t\)-slots
are independent. Any fifth with zero reads on \(B\)
has zero \(t\)-reads by the true \(\beta,\mathfrak w\)
tests, since both ignore the dirty axes. Thus the
fifth \(B\)-trace has rank at least two. It lies in
\[
       W=\{f:\ \sum_{x\in B}\omega_x(x-t)f_x=0\}
\]
by the paid \(\beta(Y-t)f\) test (unit singleton seeds).
If it filled \(W\), it and its clock advance would
span four measured directions because \(W\) has a
normal all of whose coordinates are nonzero. Together
with the two independent dirty axes in the sixth
space this would exceed five. Hence the fifth
\(B\)-trace \(U\) has dimension two and \(U+XU\) has
dimension three: it is at least three since \(W\)
contains no coordinate axis, and at most three by
the same sixth-space bound. The true sixth kernel
on \(B\) is precisely the two dirty axes.

Choose nonzero \(\psi\in U\) with \(X\psi\in U\)
(by the one-dimensional clock exit). They are
independent, since \(W\) contains no axis. Take a
true fifth lift \(z\) of \(\psi\). Its clock advance
and a suitable fifth lift of \(X\psi\) differ on the
prefix by a true sixth with zero \(B\)-reads, hence
only by the clock-invariant dirty axes. Therefore
\(Yz\) has a genuine fifth prefix lift, and \(Y^2z\)
has a genuine sixth prefix lift. The actual fifth
and sixth prefix spaces are consequently
\(U_0+\operatorname{span}(z,Yz)\) and
\(U_0+\operatorname{span}(z,Yz,Y^2z)\).

Scale \(z\) so its singleton reads are
\(V_t(x)=x(x-r)G_t(x)\), where \(G_t\) is the
same cross-moment quadratic of the tripled-fibre
proof, for \(s(s-r)(s-t)\,ds\) on \([0,r]\).
Indeed, the lifted true tests
\(\mathfrak w(Y-t)z=0\) and
\(\beta(Y-t)z=\beta Y(Y-t)z=0\) give its degree-two
interpolant and two orthogonalities as in §16.3.
These tests cost at most six precisely by the
lifts just proved; a generic \(Y^2\) of a fifth
would not be paid. The proper mod-5 guard from
that proof gives \(V_t\ne0\) at every \(B\)-site.

Let \(x,y,w\) be the first three seeded measurements
from \(B\). If the first seeded non-dirty \(t\)-slot
comes after \(w\), the marked input of
\(K=X(X-x)(X-y)(X-w)\) through \(w\) is supported
only on the dirty axes, so \(JK\) on \(x,y,w\)
is a true fifth read. Its values divided by
\(V_t\) must be affine there. This is the first
720-role exact residual below.

If the first seeded non-dirty \(t\)-slot comes
before \(w\), put \(P_0=X(X-t)(X-x)(X-y)\),
\(P_1=(X-w)P_0\). Through the later of \(y\)
and that \(t\)-slot the marked \(P_0\) input can
only hit the dirty axes; through \(w\) the same
is true of \(P_1\). Consequently \(JP_0\) is a
fifth on the first two \(B\)-sites and the actual
seeded \(t\)-slot, and \(JP_1\) is a sixth on
the first three \(B\)-sites and that \(t\)-slot.
Let \(L,Q\) interpolate their normalized \(B\)-reads,
affine and quadratic respectively. At the chosen
\(t\)-read both are multiples of the same unknown
unit-seed \(z_t\), so
\[
                 JP_0(t)Q(t)-JP_1(t)L(t)=0 .
\]
No \(t\)-read, coefficient of a multiplier, or
individual output tap is divided. The exact
replay of the two alternatives uses all 720
distinct proper \(r,t,x,y,w\) roles at 1237.
Their products are 134 and 30; the \(V_t(x),
V_t(y),V_t(w)\) guard product is 197. All
interpolation differences and integration denominators
are guarded. The monic ordered-root lift of §13
applies with no new numerical-order assumption.

**Proportional raw \(t\)-pair.** Otherwise the two
raw rows there are proportional (neither is zero
by the seeded pools). Causally concentrate the
actual \(\beta\) at its latest nonzero raw tap,
also concentrating \(\mathfrak w\), leaving one
spare with both raw taps zero. The resulting five
proper measurement seeds are nonzero, normalize
to one. The true fifth measurement shape is
\(\operatorname{span}(B_2,B_3)\) of the shared
three-axis no-spare proof, where \(B_i=X(X-r)Q_i\).
It cannot be filled: the four profiles
\(B_2,B_3,XB_2,XB_3\) would then lie in the sixth
measurements. They are independent by five
distinct labels and degree at most four after
the common factor. In particular
\(14XQ_2-5Q_3-7rQ_2=2r^2(2X-r)\ne0\),
and \(XQ_3\) supplies degree four. Four measured
directions plus two dirty axes would exceed
\(f_6=5\).

By the shared fifth-rank floor (including a seeded spare), the measured
fifth is a line \(\mathbb R\psi\), and the actual spare is a third
hidden fifth input after subtracting its dirty reads. The two paid
\(\beta\)-moments force \(\psi,X\psi\) independent, filling the measured
sixth. The two dirty axes and the actual spare pay all hidden inputs
for §16.7a, including a seeded spare off the selected labels.

Thus exactly two active numerical blocks are
impossible with three extra sites, whether
the raw multiplicities are three pairs or one
triple and one pair. The result does not cover
four extra sites or one active block.

### 16.10. The final one-active case

**Exact scope.** Use the zero-pool seven-node word bank of §16.4:
real width twenty, ordinary order fourteen, twelve dead output weights,
fully shared \(m=e=5\), live literal forward origin. There are exactly
three extras in the chosen orientation, allowing the inert padding there.
We exclude exactly one active numerical cubic label in that orientation.
An active label means some individual cubic read is nonzero, not a
nonzero pool.

Write \(r\) for the current unshared proper clock and \(S\) for the
five other proper Lobatto labels. The literal zero read and the current
read of genuine pures through grade seven vanish. The true normalized
receiver row \(\beta\) integrates scalar inputs through degree six
and annihilates pure inputs through grade six; \(f_6=5\).
Use the actual primitive \(N\), clock \(Y\), seed \(g\),
\(Jp(x)=\int_0^x p(t)\,dt\), and
\(\Delta p=Np(Y)g-(Jp)(Y)g\).
True pures advance by \(N,Y\), one grade each; \(\Delta p\)
has grade at most \(1+\deg p\). The true row
\(\mathfrak w=\beta N-\beta(rI-Y)\) annihilates pures of
grade at most five. Its scalar seeded pools on
\(T=\{0,r\}\cup S\) are \(\kappa/H'(x)\), where
\(P=\prod_{x\in S}(X-x)\), \(H=X(X-r)P\), and
\(\kappa=\omega_r^2H'(r)\). The actual \(\beta\) seeded pools
are the degree-six cardinal integrals \(\omega_x\).
All proper scalar weights and necessary short proper
cardinal integrals are nonzero by §§13 and 16.

The first two original proper rows \(u,v\) are seeded
and distinct by §16.5, with \(d_u/g_u=u^3/6\ne0\).
Use these actual positions before any padding; no full
augmented word space is needed. The later shears
preserve the nonzero seeds of the first occurrences
at \(u,v\), and they and the literal origin are
normalized as needed.

Causally clear \(d\) on all later copies of \(u\).
Its single remaining axis has zero raw \(\beta\)
and \(\mathfrak w\) taps by the zero pool and the
true \(\mathfrak w d=0\). On the other proper sites
concentrate \(\beta\) at the latest nonzero raw tap
of each fibre by a causal same-clock basis change.
The five resulting measurement seeds are nonzero by
\(\omega_x\ne0\); normalize them to one. Two extra
non-dirty sites, called spares, have zero raw \(\beta\)
taps but arbitrary seeds. These operations conjugate
\(N\), carry \(g\), and contragrediently carry
\(\beta,\mathfrak w\); they commute with \(Y\). All
arguments below concern actual prefix restrictions
of genuine words; no reflected rooted products or
ordinary-order assertion after a shear is used.

**Common geometry caps and aligned case.**

Let geometry mean the five proper measurement coordinates.
For \(f\in F_4,F_5,F_6\), the tests against
\(\beta,\beta Y,\ldots\) through grade six give geometric
profiles in \(G\) times polynomials of degree at most
\(1,2,3\), respectively, where \(G(x)=1/(\omega_xP'(x))\).
If the fifth geometry had rank three, it would fill
\(G\mathcal P_2\), and clock advancement would give
four independent sixth geometric directions. The
sixth prefix kernel on geometry would be precisely
the \(d\)-axis. Choose true fifth lifts of \(G,XG,X^2G\).
The clock shift of the first minus the second has
only a \(d\)-axis read in its sixth prefix. Thus the
first lift and its first clock shift both have
grade-five prefix lifts. Repeat to show the same
for its second clock shift. This pays
\(\mathfrak w L(Y)f=0\) for the lift \(f\) of \(G\),
with \(L\) the quadratic vanishing at both spare
clocks (add another proper label if equal). The
mask removes both raw spares; the remaining sum is
\[
 \kappa\sum_{x\notin Z(L),\,x\in S}
       \frac{L(x)}{\omega_x H'(x)P'(x)} ,
\]
nonzero by the actual proper quadratic mask of §16.1
(the same sum as for its formal cubic pools). The
tested profile really has a fifth lift; an arbitrary
second shift of a fifth would not be paid. Thus
fifth geometry has rank at most two. Fourth
geometry has rank at most one, since a full
\(G\mathcal P_1\) advances to three fifth directions.

If both spare \(\mathfrak w\) taps are zero, the full
aligned fourth Gram in §16 gives zero fourth geometry.
Take the first two distinct proper seeded non-dirty
labels \(x,y\) and the first such physical site at each.
The degree-three hull \(p=X(X-x)(X-y)\) has no marked
input through the second site except at the single
dirty axis, where its input can be matched by \(d\).
Consequently \(Jp\) there is a true fourth profile
(after normalizing the seeded reads), nonzero at
both labels by the length-two guard. Both sites must
be the spares, seeded and at distinct clocks. Any
proper measurement before the second spare would
be at one of the same two labels and see the same
nonzero fourth. Thus both spares precede all proper
measurements.

If their fourth trace has rank two, both coordinate
axes have true fourth prefix lifts, subtracting
\(d\) if needed. The degree-four hull of zero and
the first three proper measurements fits all
marked inputs on the three axes, and its integral
is true fifth at the measurements. This contradicts
the existing 60/154 fifth-shape test of §16.2.
Otherwise the nonzero fourth spare mode reads
nonzero at both distinct clocks. That mode and
its clock shift lift both spare axes at grade five.
Along with \(d\) they leave fifth geometry at
most one direction. If nonzero, its read
\(\psi\) and \(X\psi\) fill the sixth geometry:
independence follows from the two paid \(\beta\)
moments and nonzero weights. The three actual fifth
axes pay all hidden marks in §16.7a. If fifth geometry is zero,
at its first proper row the possible scalar
seeded labels are zero, \(u\), two spare clocks,
and the current clock. All five must be seeded
and distinct, else a short scalar hull contradicts
fifth cleanness. The degree-four scalar cardinal
at \(u\) is nonzero by the length-three guard;
there is only the dirty head at \(u\), so its
tap contradicts the true \(Nd=0\) there.

If at least one spare \(\mathfrak w\) tap is nonzero,
fourth geometry is nonzero. Otherwise the very same
first-two hull puts its two nonzero nondirty reads
on the two distinct spares. Applying the true
\(\mathfrak w,\mathfrak w Y\) fourth tests to that
one hull separates and kills both raw spare taps.
Hence in every unaligned case fourth geometry is
a line, nonzero at at least four of the five labels,
as its \(G\) numerator is affine. Its shifts give
fifth geometry of rank two and sixth geometry of
rank at least three.

**The typed fifth residual covers the small kernels.**

Two nonzero raw spare \(\mathfrak w\) taps at the same
clock may first be concentrated at their later
coordinate (shear just the two spares, both already
raw \(\beta\)-zero and cubic-zero). If there are two
nonzero raw spare taps at distinct clocks, a
geometry-zero fourth is only \(d\), by
\(\mathfrak w,\mathfrak w Y\). A geometry-zero
fifth beyond \(d\) would have two nonzero spare
coordinates by \(\mathfrak w f=0\), so its clock
advance and \(d\) give three independent
geometry-zero sixth directions. The three geometric
directions make six, impossible. Thus the actual
fourth/fifth prefixes are
\[
        \langle d,Z\rangle,\qquad
        \langle d,Z,YZ\rangle,\qquad Z=N e_u
\]
where \(e_u\) means the actual cubic prefix divided
by \(d_u\), not an assumed pure coordinate outside it.
Indeed \(Z\) is a true fourth prefix and at \(v\)
its tap is nonzero by the degree-two cardinal,
so it is not in the \(d\)-axis.

If there is exactly one nonzero spare tap
\(\mathfrak w_s\) at clock \(\tau\), call the other
spare \(j\) (it may have the same clock).
A geometry-zero fourth, or fifth, can only have
reads on the dirty head and \(j\). If \(e_j\) has
a genuine fourth prefix lift, use the independent
\(t\)-pair part of §16.9 with the two actual
marked axes \(e_u,e_j\) and \(t=\tau\).
That proof requires two genuine coordinate
lifts of grade at most four, raw \(\beta,\mathfrak w\)
zero and clock-invariant on the prefix. It uses
these axes only in matching the two inputs of
the hulls and in the two-axis sixth dimension
budget; it does not require them to be distinct
cubic clocks. The remaining six proper coordinates
have one double, \(\tau\), with independent
raw \(\beta,\mathfrak w\) there because
\(\beta_s=0,\ \mathfrak w_s\ne0,\ \beta_{\rm geom}\ne0\).
So the same 720/[134,30]/197 test excludes a
true fourth \(e_j\), even at a triple before the
axes are removed. If \(e_j\) has no fifth lift
either, the same small fourth/fifth prefixes above
follow, using the two independent fifth geometry
reads \(Z,YZ\).

Here is the precise transfer of those small
prefixes to §15.25's one-axis typed residual.
On nonaxis sites write
\(D_4=\alpha Z,\ D_5=L(Y)Z,\ NZ=T_1(Y)Z\)
with \(L,T_1\) affine, using the actual grades.
The first two seeded proper rows \(u,v\) give
\(Z_u=u/2,\ Z_v=-v^3/[6u(u-v)]\), and
\(\alpha=u(u-v)(2u-v)/2\ne0\) as in §15.15.
The value at the head is needed only for \(NZ\).
Take \(v,w,x\) to be the first three distinct
proper seeded nonaxis labels, including their
first actual sites. Before the first \(x\), an
unseeded row with at most three earlier seeded
labels has zero scalar pools by the degree-two
primitive, so \(D_4=\alpha Z=0\) there. With
four earlier seeded labels they must be
\(0,u,v,w\), with the head the unique seed at
\(u\). The marked \(X(X-v)(X-w)\) input gives
also \(D_4=u(u-v)(u-w)Z\); the two coefficients
differ since \(w\ne v/2\). Thus the same zero-input
claim holds. These rows supply neither scalar
marks nor \(Z\) reads to the typed system.

For a seeded repeat of \(v\) or \(w\), pool
just the nonaxis columns on \(0,v,w\), keeping
the actual dirty tap separate even if \(w=u\).
The same unit cubic typed matrix in §15.15
gives identical \(Z\) at the repeat and its
first such physical site (pad missing pools
by zero). Normalize every surviving nonzero seed to one before this
comparison, including seeded spares. At the first \(x\) the five scalar
types \(0,u,v,w,x\) therefore supply exactly the
actual \(NZ\) check in §15.25, including its
current diagonal times \(Z_x\). It has no real
solution by the old 1260 roles at 100279 (residual
product 27711). All proper roles, including
\(w=u\) or \(x=u\), were already covered.
This transfer assumes no earlier nonaxis
seed was at a new label omitted from these
three by chronology.

**A single measured spare and a genuine fifth hidden axis.**

It remains that \(\mathfrak w_s\ne0\) is the sole
spare tap, at \(\tau\), and \(e_j\) genuinely lifts
at grade five but not four. Neither site can be
an artificial dummy: both its raw tap and all its
word-profile reads are zero. Fourth geometry is
a line. Its actual generator \(z\) can be chosen
with geometry
\(V_\tau(x)=x(x-r)G_\tau(x)\) on \(B=S\setminus\{\tau\}\),
where \(G_\tau\) is the cross-moment quadratic
of §16.3 for \(t(t-r)(t-\tau)\,dt\).
Indeed, the paid \(\mathfrak w(Y-\tau)z=0\) and
\(\beta(Y-\tau)z=\beta Y(Y-\tau)z=0\) give exactly
that shape after removing the single fibre,
without any division by a raw tap there. It is
nonzero on all four \(B\) labels by the same
guard. On the \(\tau\)-pair (geometry \(\ell\),
spare \(s\) of seed \(\gamma\)), the typed contrast
\(\delta=z_s-\gamma z_\ell\) is nonzero: if zero,
this particular fourth profile has aligned pools
on all five labels, so the full fourth Gram
would kill its nonzero geometry. These are the
reads of the genuine fourth before adjustments.

Subtract the two axes from \(z\) to zero its
reads there. Its passive reads do not change.
After this adjustment \(z,Yz,Y^2z\) still have
true prefix lifts of grades at most five, five
and six, respectively: for the adjustment even
\(Y^2 e_j\) on the prefix is a scalar multiple
of the same true fifth lift. The three are
independent on geometry. Along with the two
axes they fill the entire sixth prefix, whose
passive part is \(\{q(Y)z:\deg q\le2\}\).
Let \(U\) be the strict pre-receiver physical rows with the two
axes removed (do not fold the tableau),
\(B_*=N[U,U]\), \(G(p)=p(Y_U)g_U\). On \(U\)
we have
\[
 B_*G(p)=G(Jp)+q_p(Y_U)z\quad(\deg p\le5),
 \qquad B_*z=q_z(Y_U)z,
 \qquad \deg q_p,\deg q_z\le2 .
\]
For the first statement compensate the two axis
inputs by their genuine grade-five prefix lifts
before applying \(N\); then subtract the true
\(\Delta p\) profile. The actual difference from
\(G(Jp)\) is therefore sixth. For the second use
the genuine adjusted fifth \(z\), whose two axis
inputs are already zero. Lower triangularity alone
justifies using only the strict prefix here.

There is a sixth-clean seeded site of clock
\(\tau\) no later than the later mate. If the
earlier mate has zero \(z\)-read, it is already
clean and necessarily seeded by \(\delta\ne0\).
Otherwise subtract its appropriate multiple
from the later mate; the latter is sixth-clean
and its new seed is nonzero by the same contrast.
At the clean site the taps from the two axes
are zero: their actual primitive profiles have
grades four and six, paid at that site. Its
exact scalar degree-five primitive therefore
requires all four other proper measurements
to be earlier. Otherwise the hull of the
available labels (zero, current \(\tau\),
and at most three other proper clocks) has
degree at most five and has nonzero integral
at \(\tau\) by §13. This contradicts the clean
read. Hence the later mate is the last passive
site, also in the original coordinates before
this temporary cleaning. It cannot be the
spare: if last passive, its own \(\beta_s=0\)
and all later \(\beta\) taps except the current
receiver are zero. The receiver contributes
only \(\beta_rN_{rs}=\beta_r\beta_s=0\) to
\(\mathfrak w_s\). Thus \(\ell\) is last
passive, and \(s\) is earlier. Undo the
temporary cleaning before the following test.

Put \(T_0=\{0\}\cup S\) and let \(L_\tau\) be
the degree-five cardinal on \(T_0\). If
\(\gamma=0\), then \(e_\ell=G(L_\tau)\).
The earlier \(s\)-row reads zero on this
column, and has seed zero and \(z_s\ne0\).
Thus \(q_{L_\tau}(\tau)=0\) and the actual
diagonal of \(\ell\) is \(JL_\tau(\tau)\).
The only \(\beta\)-nonzero sites at or after
\(\ell\) are \(\ell,r\). The actual raw row
formula and the seeded scalar pool now demand
\[
 \omega_\tau\big(JL_\tau(\tau)+\omega_r-r+\tau\big)
     =\kappa/H'(\tau).
\]
Clearing \(H'(\tau)\) yields the first exact fail.

If \(\gamma\ne0\), interpolate the adjusted
geometric \(z\) by \(V\) on \(T_0\), zero at 0.
Then
\(\delta e_\ell=G(p)-\gamma z\) for
\(p=\gamma V+\delta L_\tau\).
Apply \(B_*\). All its earlier physical rows
are zero in column \(\ell\). On those rows
\(G(p)=\gamma z\), hence for the four earlier
unit-seed geometry sites and the earlier
nonzero-seed \(\tau\)-spare we obtain
\(Jp(x)=q(x)p(x)\) for a common quadratic \(q\).
Divide \(p\) by \(\gamma\). Its four values
on \(B\) are \(V_\tau(x)\ne0\), and at 0 it
is zero. Thus \(p=p_0+bL_\tau\) for one scalar
\(b\), where \(p_0\) is zero at \(0,\tau\) and
has the four fixed values. The cubic divided
difference of \((Jp)/V_\tau\) on \(B\) must
vanish. Its nonzero linear pivot fixes \(b\).
The now fixed quadratic \(q\) (interpolate
at the four \(B\)-labels, whose cubic term is
zero) must also satisfy \(Jp(\tau)=bq(\tau)\).
This fails in every role. Neither a raw pure
read at \(\ell\) nor \(b\) is divided.

The companion replay appends to the tracked
split-1237 Lobatto runner. All thirty ordered
proper \(r,\tau\) roles are tested, using the
existing \(G_\tau\) scale of \(\texttt{stage9_trace}\).
The products of the zero-seed residual, nonzero-seed
residual, pivot, and \(V_\tau\) guard are respectively
859, 565, 1166, 733. Clock differences,
integration denominators (at most seven),
\(H'(r),H'(\tau),\omega_r,\omega_\tau,\kappa\)
are nonzero at the split place. The monic full
ordered-root finite-free lift of §13 therefore
proves the nonvanishing over the actual real tuples.
In particular this computation has no role
depending on spare chronology or on a seed ratio.

These three cases exhaust one active numerical
label among three extras. In this *fully shared,
live-literal-origin* family, the orientation with
three extras has at least one active label by its
first seeded proper cubic, and at most three
because a zero cubic pool with nonzero singleton
scalar tap precludes an active singleton. The
two- and three-active cases are §§16.9 and 16.7.
With the dispatch of §16.4 this excludes the entire
indicated live-literal-origin family, not other clock
masks or unrestricted width twenty.


## 17. One exterior dead clock with a live literal origin

For real ordinary width-twenty DIRK14 with twelve dead output
weights, assume the literal forward origin is live. The eight
live clocks are then distinct pinned Lobatto nodes, with all
forward seventh pures vanishing on the live rows. Use \((m,e)\)
for the number of dead numerical labels and the number shared
with the seven nonterminal live labels, as in the
[shared-clock chronology](DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md#2-chronology-forced-by-shared-labels).
**The chart \(m=5,e=4\) is empty.** A dead numerical zero would
share \(y=1\) with the literal forward origin, the last nonzero
reflected live row. All four shared labels occur among the first
four reflected nonzero live rows by the [actual shared-clock bound](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#the-actual-fourth-shared-receiver-in-the-twelve-dead-dirk14-mask),
so no dead numerical zero is possible in this chart.
Write \(\lambda\) for the sole exterior dead label.
Sections 17.2–7 reduce to the first two proper live positions
\((9,11),(9,12),(10,12)\); §17.8 excludes them all by the
reverse raw rank and the forward late pure spaces.
A dead numerical unit is not the literal live terminal; its
specialization is also treated in §§17.4–6. This is not a new
unrestricted stage bound.

### 17.1. Actual exterior columns and physical availability

For \(s=m-e\ge1\) exterior labels, let \(T_\lambda(x)\) be the
sum of actual row taps from dead sites at \(\lambda\) into the
live row at \(x\), and \(\Omega_x\) its output weight.
For \(1\le s\le7\),
\[
       \sum_{x\ {\rm live}}\Omega_x T_\lambda(x)P(x)=0
       \qquad(\deg P\le6-s).
\]
Indeed in reflection \(Y=I-C,N=A^{\mathsf T},g=b\), the
spectral detector of the shared-clock chronology supports
\(F_d^-\) on the dead labels for \(d\le7-s\). Its \(14-d\)
paid scalar moments kill the numerical pools there:
\(14-d\ge7+s\ge m\). Apply this to the true discrepancy
\(\Delta p=Np(Y)g-(Jp)(Y)g\), \(\deg p\le6-s\),
\(Jp(x)=\int_0^x p\). The exterior primitive model has zero
pool, even for dead unit: the only live seed there is the
literal reflected origin with \(Jp(0)=0\).
Also \(A_{\cdot,20}=0\) by triangularity and \(D(1)\).
The grade bound is genuine and does not give an eighth-pure
retap. A nonzero column (or linear combination) has at least
\(8-s\) nonzero live taps by polynomial isolation and must
first occur no later than the \(s\)-th nonzero live clock
in physical order. Its degree-seven scalar interpolant has
factor \(x\) and the displayed pairing also holds as an
integral by the actual Lobatto rule.

Let \(L_\mu\) be the cardinal on the seven nonterminal live
labels. Testing the actual scalar input \(L_\mu(C)\mathbf 1\)
at every live row gives its physical pooled tap
\[
   M(x,\mu)=JL_\mu(x)-\sum_\lambda T_\lambda(x)L_\mu(\lambda).
\]
This is not an identity for individual repeated-site taps.
For \(s=1\) the exterior column lies in the scalar shifted
Legendre span of degrees six and seven; its literal zero
read and \(L_6^{\rm Leg}=(2x-1)L_7^{\rm Leg}\) at Lobatto
nodes give \(T_\lambda(x)=q x L_7^{\rm Leg}(x)\). In the stated
\((5,4)\) chart the first two proper live clocks \(a,b\)
are unshared by pinned chronology. Put \(B\) for the other
four proper clocks, \(D=B\cup\{\lambda\}\),
\(P=\prod_D(X-x)\), and \(H=X(X-a)P\).
At \(a\) the actual row \(\beta\) integrates scalar degree
six and kills actual pures through grade six. Its clock
pools are \(\omega_x=JL_x(a)\), using the cardinals on
\(\{0,a\}\cup D\) with absent labels assigned zero.
In particular \(\omega_\lambda\ne0\): its numerator has
only zero and five pinned proper nodes, paid by the length-five
guard of §13. Thus \(q\ne0\) and an exterior stage precedes \(a\).

At most one of the five proper \(\omega_x\) can vanish. If
the weights of \(u,v\) vanish, their degree-six numerators
force \(M_0M_2=M_1^2\) for
\(M_j=\int_0^a x^j K(x)\,dx\),
\(K=X\prod_{y\in(B\cup\{a\})\setminus\{u,v\}}(X-y)\).
The two integrands are \(K(X)(X-\lambda)(X-u)\) and the
one with \(v\); subtract and then substitute. At a place
over \(5\), the proper roots reduce to \(3\), so after
scaling \(x\) by \(a\), \(5M_j/a^{5+j}\) has residues
\(1,-3,3\). The determinant is nonzero.
For the true row \(\mathfrak w=\beta A-\beta(aI-C)\)
the six scalar moments give pools \(\kappa/H'(x)\),
\(\kappa=\beta_a^2 H'(a)\), because the unique current
raw tap is \(\mathfrak w_a=\beta_a^2\). If any shared
label were missing, its weight would be zero and
\(\beta_a\ne0\), yet the six moments would kill all
pools on at most six labels. Consequently **all five
dead labels physically precede \(a\)**. The usual
two-receiver retap is unavailable: a hull killing five
dead labels and the literal seed zero has degree six,
and its second primitive costs eight.

### 17.2. Physical seven and eight are impossible

Let \(d=\Delta(X^2)\) be the cubic discrepancy. Its
literal zero and current reads vanish, and paid
\(\beta C^j d=0\) for \(0\le j\le3\) makes its five dead
pools \(\Gamma/P'(x)\). The true cubic at physical two
is \(u^3/6\ne0\). At physical seven all dead labels are
singletons. If \(\beta_a\ne0\), a vanishing scalar tap
would force \(\Gamma=0\) and restrict \(d\) to that
singleton, killed by its nonzero \(\mathfrak w\) tap.
Otherwise put \(U_x=\omega_x H'(x)\); the genuine
\(\mathfrak w C^j d\), \(j\le2\), make \(1/U_x\) affine
on \(D\), by the top three cofactor coefficients.
Pair this interpolant with itself in the scalar rule
with weights \(U_x/P'(x)=x(x-a)\omega_x\). The pair
vanishes by the cofactor identity but equals the
definite-sign \(x(x-a)\) integral of a nonzero square.
No node other than the receiver must lie in \((0,a)\).

When \(\beta_a=0\), put \(Q=X\prod_B(X-x)\). Its actual
degree-six cardinal equation requires
\(\lambda=J(XQ)(a)/JQ(a)\); all dead scalar weights
are nonzero. At physical seven, the genuine rooted
grade-six input \(d^2\) then requires
\(\sum_D(\omega_x P'(x)^2)^{-1}=0\).
For the exceptional ratio, this sum and all
denominators are nonzero in the exact 30-role checks.
The weights may be computed without \(a\) by the
degree-five rule since its tap is zero.

At physical eight, exactly one predecessor label
\(\tau\) repeats. First assume \(\beta_a\ne0\).
If \(\Gamma=0\), the true \(\mathfrak w,\mathfrak w C\)
tests kill any possible zero-\(\beta\) singleton cube,
leaving only the repeated fibre. Both raw rows kill
its nonzero \(d\), so their two-vectors there align,
even if its \(\beta\) pool is zero. For any actual
fourth pure \(f\) the \(\mathfrak w\) pools are
\(\kappa q(x)/P'(x)\) with \(\deg q\le2\), by the two
paid moments. The \(\beta\) pools are then
\(x(x-a)\omega_x q(x)\), including zero-\(\beta\)
singletons by the zero weight. The three \(\beta\)
moments and the same definite Gram give \(q=0\) and
all singleton fourth reads zero. The first cubic
head \(u\) is physical two. The
[leading-clock lemma](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#1-a-general-leading-two-seed-clock-lemma)
makes physical three a different singleton \(v\), so
\((Ad)_v=0\) kills its only nonzero-clock predecessor
tap, forcing \(d_v=v^3/6\ne0\). This is impossible.

If \(\Gamma\ne0\), the two
\(\mathfrak w (C-\tau)C^j d\) tests, \(j=0,1\), give an
affine interpolant of \(1/U_x\) on the four singleton
labels and a singular degree-one signed Gram for
\(x(x-a)(x-\tau)\) on \([0,a]\). After scaling its
determinant is \((5(\tau/a)^2-5\tau/a+1)/3600\).
A proper \(\tau/a\) reduces to one at \(5\); hence
\(\tau=\lambda\) and \(\lambda/a=(5\pm\sqrt5)/10\).
The exact cardinal guards at these two ratios give all
\(\omega_x\ne0\), including the repeated label's pool.
If \(C^3d\) had a true fifth lift, the third masked
test would give a constant interpolant and force
\(\lambda/a=1/2\). As \(C^3d\) has no fifth lift, any fifth direction \(z\)
outside \(\operatorname{span}(d,Cd,C^2d)\) is independent
of the four-dimensional cyclic sixth prefix. It obeys
\((C-\nu)z=q_3(C)d\) by the five-dimensional sixth cap.
Its two paid \(\beta\) moments give pools \(R_2/P'\),
so \((X-\nu)R_2=\Gamma q_3\) by interpolation on \(D\).
Subtracting a quadratic multiple of \(d\) yields a
nonzero one-clock fifth, necessarily at the double.
Both raw taps kill it and therefore align on the
double, which restores the impossible unmasked
Gram of physical seven. Thus the actual fourth and
fifth prefixes are cyclic.

The two cubes on the double cannot be proportional
to their seeds (the same unmasked Gram). A seeded
fifth-clean mate is either the earlier stage or
obtained at the later stage by causal same-clock
subtraction. Its short scalar hull forces all first
four nonzero seeded labels to occur without any
earlier physical repeat. In the original coordinates,
call them \(u,v,w,x\). Singleton cubic values are
\(\Gamma/(\omega_yP'(y))\). The scale is fixed by
\(d_u=u^3/6\) unless \(u=\lambda\); the sole free
quantity is then that scale, or the first raw
\(\lambda\) cube if \(u\ne\lambda\).
The degree-three solve at \(w\) uses the affine
ratios of \(\Delta X^3,Ad\) fixed at \(u,v\).
The degree-four solve at \(x\) uses in addition
the quadratic ratios of \(\Delta X^4,A(Cd)\)
fixed at \(u,v,w\). All current diagonal terms
are included. These are the shared after-fourth
solver of [the six-shared chart](DIRK14-SIX-SHARED-ZERO-CLOCK.md#4-three-actual-probe-chronologies)
and its three residuals: the \(Ad\) error at
\(w\), and \(Ad,A(Cd)\) errors at \(x\).
If \(\lambda=v,w\), its cube is nonzero by the
same short hull, and the quadratic is Laurent
only when \(\lambda=v\); if \(\lambda=x\) or is
omitted, the first residual is a guarded
nonzero constant. The replay lifts the quadratic
pivots and quotient image at \(100279\), with both
roots of the additional split monic quadratic.

It remains to check physical eight with \(\beta_a=0\).
As at seven, the exceptional \(\lambda\) is fixed,
and all pooled scalar weights at dead labels are
nonzero. Equal cubes at the double would give the
same impossible rooted square sum. The true raw
\(\mathfrak w\) now has zero pools, so would force
equal cubes if nonzero; hence \(\mathfrak w=0\).
The zero current diagonal and true rooted grade-seven
cleanliness give an ordinary order-seven tableau on
the preceding seven rows, normalized by nonzero \(a\).
Its local reverse quadratic discrepancy is nonzero:
at the last nonzero output \(\beta_j\),
\(A_{jj}=a-c_j\) by \(\mathfrak w=0\), and that
discrepancy reads \((a-c_j)^2\beta_j/2\).
The paid local pairing implies \(\dim E_4^+\le6\).
The degree-four scalar model space has rank five;
its intersection with true fourth pures is at most
the line
\[
     p_*(x)=x(35x^3-60ax^2+30a^2x-4a^3)
\]
by the literal zero and the three scalar moments.
It is nonzero at every dead label: \(x/a\) is
integral at \(5\) also for the exceptional
\(\lambda\), by the \(5\)-scaled numerator and
denominator residues \(6,-4\) of \(J(XQ)(a)/JQ(a)\)
after normalizing \(a=1\). The cubic factor
reduces to \(-4\).

If \(\Gamma\ne0\), \(d,Cd\) are independent and
would span the fourth pures and contain \(p_*\).
Their scalar combination must vanish at the
unequal double, impossible. If \(\Gamma=0\),
\(\beta d=\beta d^2=0\) on that pair force a
single dirty cube at the first head \(u\),
with raw \(\beta_u=0\). Its true fourth
\(Z=Ae_u\) is independent of \(d\); otherwise
that stage deletes to a six-stage order-seven
DIRK, violating the [order-seven floor](../lean/RKCert/ReviewedNative/DIRKUniform.lean#L107).
Consequently \(Z_y\) off the head must be
proportional to \(p_*(y)\), and the same
fourth cap forces \(\Delta X^3\) proportional to
\(Z\) there. The distinct physical-three \(v\)
gives \(Z_v=-v^3/[6u(u-v)]\) and ratio
\((\Delta X^3)_v/Z_v=u(u-v)(2u-v)/2\).
At physical four \(w\ne v\), allowing \(w=u\).
Use \(Z_w=Z_v p_*(w)/p_*(v)\) as the actual
head tap and solve the two remaining taps on
\(v,w\) by moments one and two, with \(d_w=0\).
The true fourth residual is nonzero in all
2400 exact ordered roles, including \(w=u\)
with a separate current diagonal.
This completes the uniform \(i_a\ge9\) proof.

### 17.3. A dead unit and the finite-exception transfer

Now put \(\lambda=1\). Both physical nine and ten
use actual seven scalar nodes \(0,a,S\), \(S=B\cup\{1\}\),
and full pure payment through six. Unit is a **seeded
measured clock**, not a zero-seed endpoint spare.
All current and measured cardinal weights and the
short scalar hulls are nonzero in their exact roles
(the current exceptional zero-diagonal clock
reduces to \(3\) at \(5\), not \(1\)).
When at most two labels have active extras, a quadratic
mask in the paid \(\mathfrak w\) bank erases those
labels, padding if necessary. Nonzero cubic pools
would then force the three unmasked singleton/seeded
points to make the signed Gram of \(x(x-a)(x-u)(x-v)\)
to be singular. Its normalized three \(5\)-scaled
moments reduce to \(1,-3,3\) for two proper masks;
if one is unit they are \(1,1,0\). Both determinants
are units.

At physical nine there are two extras, so this
proves zero pools. Use the local two-extra
proofs of [historical §§16.2–16.4](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#162-two-doubled-clocks-with-nonzero-cubic-reads),
with the new roles including unit. The aligned
first-three fifth determinant, the masked
fourth quadratic \(V_t\) and pair comparator,
the triple primitive, and the two independent
one-active pair chronology equations all use
the same actual taps and diagonal as there.
The explicit \(V_t\) and comparison checks
replace the old proper-only modulo-\(5\) test.

At physical ten there are three extras. For
nonzero pools, causal first-seed subtraction
and the preceding mask force **three distinct
active seed-zero labels**. The grade-seven
kernel of [historical §16.1](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#161-nonzero-reflected-cubic-pools-force-equality)
uses the true current-receiver word payment,
\(K_7+\Delta(X\prod_S(X-x))\), and the four-dimensional
upper bound for the seventh kernel on the three
actual raw axes. Its three cross coefficients for
each choice of the two unpaired labels and its
final scalar-balanced residual pass with unit
roles. The latter is denominator-free in the
cross coefficients, and its split prime is
independent of their split prime. For zero pools
apply the historical linear/primitive banks of §§16.7, 16.9 and
16.10 with unchanged original leading seed visibility. Here the
[older Cramer test](https://github.com/dzhang314/RKResearch/blob/97bc942e4c3c2a7f08b43293bc947a5bc255bba0/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#167-one-proof-for-three-distinct-active-doubled-labels),
not the proper-only §16.7a reader, is extended to unit. The new
checks also extend both zero-fifth orders,
the independent raw pair, and both spare seeds
in the final column. The earlier typed 1260-role
small-prefix test and short scalar hulls already
include unit. The \(d^2\) inputs used by these
local proofs are actual rooted forward inputs
before shearing, not reflected ordinary-order
assumptions.

The replay [dirk14-external-clock-replay.py](dirk14-external-clock-replay.py)
checks these roles and denominators by the monic
ordered-root split-place lift of §13, with unit
fixed, never a seventh proper root. For example,
at \(1237\) the stage-seven square products are
\([708,680,749,160]\), the stage-eight zero-diagonal
products are \([927,704,661]\), and the unit-nine
products are \([1025,686,370,853,791,996,1179]\).
The unit-ten kernel has 900 cross coefficients
(product 236) at \(1237\) and 300 final residuals
(product 27993) at \(100279\); all zero-pool and
cyclic pivot receipts are asserted in the replay.

For general \(\lambda\) replace unit by the variable
in these **same ordered roles**. The analytic steps
only need distinct measured nonzero labels and
actual graded payment (the sign-definite density is
on the integral interval \((0,a)\), not on the
measured nodes). Exclude zeros and poles of:
the clock and cardinal denominators and weights,
the short and half-factor hulls, the signed
two-mask Gram, the just-listed stage-nine and
stage-ten families, and the historical typed
1260-role scalar, cardinal and last-diagonal
guards with their intended same-clock equalities.
There are finitely many rational functions over
the fixed proper-root number field. Each is
defined and nonzero at \(\lambda=1\) for every
actual ordered proper tuple, by the corresponding
finite split-place replay or the two-mask
modulo-\(5\) computation. Thus none is identically
zero and the union of their zeros and poles is
finite algebraic. Away from it the exact physical
nine/ten contradictions carry over, with no
positivity or interval hypothesis on \(\lambda\).
No exclusion of that exceptional set is needed
for the generic placement theorem.

 ### 17.4. The actual exterior retap

Use reverse physical order \(N=A^{\mathsf T},Y=I-C,g=b\). Set
\(r=1-c_b,s=1-c_a\), \(S\) the four other proper reflected labels,
\(\xi=1-\lambda\), \(H=X\prod_S(X-x)\), \(q=JH,\ I=Jq\). The exterior
spectral detector makes \(F_6^-\) vanish at \(r,s\). The seven paid scalar
tests on a true seventh pure give total numeric pools proportional to
\(1/P'(x)\) at the eight roots of \(P=(X-\xi)(X-1)(X-r)(X-s)\prod_S(X-x)\).
Only the zero read at the literal reflected origin has been removed:
\(\xi=0\) still has its dead unit pool. Both \(r,s\) are individual reads,
with normalized ratio \(\rho=g_rP'(r)/(g_sP'(s))\).

For \(Z=\Delta X^6\) this gives \(\eta_s=\rho\eta_r\) where
\(\eta_x=Z_x/g_x\). The marked input for \((X-r)H\) is zero
through \(r\), so \(\eta_r=-J((X-r)H)(r)=I(r)\). Therefore
the normalized primitive at \(x=r,s\) through degree six
is \(Jp(x)+\eta_x[X^6]p\). Use the true sixth \(\Phi=\Delta H\).
Before \(r\) it is \(-q(Y)g\), at \(r,s\) zero, and at each
actual middle dead stage \(j\) it is \(H(r)g_rN_{jr}\).
Thus, for \(M=H(r)g_r\sum_{r<j<s}N_{sj}N_{jr}/g_s\) in
**physical** order, the true seventh \(N\Phi\) reads
\[
 (N\Phi)_r/g_r=-I(r)-\eta_r/6+q(r)^2/H(r),\quad
 (N\Phi)_s/g_s=-I(s)-\eta_s/6+\omega_{s,r}q(r)+\omega_{s,s}q(s)+M .
\]
The \(r\)-diagonal is \(q(r)/H(r)\); the actual \(s\)-cardinals
for \(r,s\) are \(H(X)(X-s)/(H(r)(r-s))\) and
\(H(X)(X-r)/(H(s)(s-r))\). Put \(D=q/H\),
\(K=(D(s)-D(r))/(s-r)\), \(F(x)=(1+K)I(x)-q(x)^2/H(x)\).
Those cardinals give \(\omega_{s,r}q(r)+\omega_{s,s}q(s)=
q(s)^2/H(s)+(\eta_s-I(s))K\), so the seventh pool ratio
gives \(M=F(s)-\rho F(r)\).

At \(\xi=0\) write the ratio as \(\rho_0\); in general
\(\rho=\rho_0s(r-\xi)/(r(s-\xi))\). Adjacency therefore requires
\(rs(F(s)-\rho_0F(r))+\xi(-rF(s)+\rho_0sF(r))=0\). The exact unit residual
and linear coefficient are nonzero in all 30 ordered roles. Swapping
\(r,s\) scales the equation by \(-1/\rho_0\), giving at most fifteen
exterior clock values for adjacency, none the unit. Thus at the unit
\(i_b\ge i_a+2\ge13\), leaving at most two dead rows after \(b\). This paid
retap does not require late exterior taps to vanish.

### 17.5. The remaining dead-unit inventory

At the unit, the strict reverse crop of \(r\) has seeded labels \(0,S\)
(four distinct proper in \(S\)) and at most two seed-zero extras; a dead
unit has numerical \(Y=0\), not the literal origin. The [leading-clock
lemma](DIRK14-CLOCK-SEED-RANK-AND-ACTUAL-SHARED-TUPLES.md#1-a-general-leading-two-seed-clock-lemma)
gives two initial true proper seeds at distinct labels. The actual
normalized row \(\beta=N_{r,:}/g_r\) integrates degree five and kills true
pures through five. For \(P_S=\prod_S(X-x), H=XP_S,\ H_r=(X-r)H\), its seeded
pools are the six-node cardinals \(\omega_x\). The actual \(\mathfrak
w=\beta N-\beta(rI-Y)\) kills pures through four; its five scalar tests
give pools \(\kappa/H_r'\), \(\kappa=\omega_r^2H_r'(r)\) by the real last
column. Use \(d=\Delta X^2\). All fourth/fifth/sixth spaces below are
genuine cropped word spaces.

**Common trace tests.** For aligned proper reads \(f_x\) (the physical
measurement seed normalized, and no remaining raw contribution in the
tests), \(\mathfrak w f=0\) puts \(f_x/[x(x-r)]\) in degree at most two.
Then \(\beta f,\beta Yf=0\) give the line \(V_r=X(X-r)Q_2\),
\(Q_2=5X^2-5rX+r^2\), by the definite \(X(X-r)\) Gram. If \(\mathfrak w
Yf=0\) is paid as well, the quotient is affine and the same Gram gives
zero.

A two-axis test uses two genuine fifth lifts in the kernel of scalar
geometry (the literal origin is already zero). If fifth geometry has rank
at least two, it has rank exactly two, and sixth rank at most three. Since
the fifth image \(W\) is killed by \(\omega\) with no zero entry, it is not
clock-invariant. Thus \(W=\langle z,Xz\rangle\) and sixth geometry is
\(z\mathcal P_2\). The two fifth moments give
\(z_x=(A+Bx)/(\omega_xP_S'(x))\). The actual \(JH(Y)g\) is sixth with no
zero proper read, so all \(A+Bx\ne0\). Interpolate \(f|_S=z,\ f(0)=0\) in
degree at most four. Correcting a fifth representative by the two true axes
lifts the entire scalar input \(f(Y)g\), so \(Jf(Y)g\) is sixth as well.
For \(G=JH,Jf\), the cofactor test is \(\sum_S\omega_xG(x)/(A+Bx)=0\).
The [ramified check below](#the-four-proper-ramified-checks) rules out
both homogeneous equations. If the axes are fourth, the first two clean
seeded labels \(x,y\) give rank two: \(p=X(X-x)(X-y),Xp\) match the
axes, and the true \(Jp,J(Xp)\) two-read determinant is nonzero, also
for seed-zero axes.

**No late unit.** The proper cubic pools are \(\Gamma/P_S'(x)\) by the
three paid moments. For \(\Gamma\ne0\) and at most one active raw clock,
mask it (or any one label) in \(\mathfrak w(Y-\tau)d=0\). The remaining
three readings give the last diagonal of the inverse Gram for weights
\(x(x-r)(x-\tau)\omega_x\) and require it zero. Its principal cofactor is
nonzero: the first three scaled moments at five are \(0,1,-2\), by actual
degree-five quadrature. For two distinct active raw clocks \(t,q\), the
true sixth prefix is \(d\mathcal P_3(Y)+\mathbb R\Delta H\): the nonzero
pools give four cyclic directions, and \(\Delta H=-JH(Y)g\) is independent
by the active raw/seeded pairs. The fifth \((Y-t)(Y-q)d/\Gamma\) has scalar
prefix \(f\) supported at the two unpaired clocks \(x,y\) with values
\(1/(\omega_x(x-y)),1/(\omega_y(y-x))\). Its true sixth primitive
correction has scalar profile \(Jf\), which would be proportional to \(JH\)
at the paired clocks, contrary to the nonzero primitive cross below.

Thus the pools are zero. No extra contradicts the first cubic. On each
active block both rows kill the cubic (separate two blocks by \(\mathfrak
w,\mathfrak w Y\)). Use causal same-clock subtraction to concentrate each
head, preserving the word bank and its seed. The measured seed stays
nonzero: if the earlier head was seeded, its raw mate cube must be nonzero
by the original zero cubic pool and nonzero scalar pool; if earlier raw,
the later seed stays nonzero. With one copy the trace \(V_r\) and the
first-two actual fourth \(Jp\) contradict the scalar cross below. Two
distinct active pairs have true fourth axes \(d,Yd\), so the two-axis test
applies.

**One active proper block, two extras, zero pools.** This includes a silent
unit spare. Concentrate \(d\) on its actual head, and normalize one clean
seed per proper label. Any second nonzero clean seed in a double is cleared
causally; a spare already seed-zero before its mate stays so. The fifth
passive image \(W\) after removing \(d\) has rank two or three by the same
first-two \(p,Xp\) argument, and sixth rank at most four. Its only possible
eigenline is \(e_{\rm spare}-(\beta_{\rm spare}/\omega_t)e_t\) for proper
spare clock \(t\), or the spare axis itself at \(t=0\) (then \(\beta_{\rm
spare}=0\)). For rank two with such an eigenline a passive fourth outside
it has \((Y-\nu)f\) in that line. Then at most one proper read survives off
the spare fibre; \(\beta(Y-t)f=0\) kills it, contrary to the first-two
nonzero actual \(Jp\) reads. Without an eigenline fourth passive rank is
one; \(Z=Nd/d_u\) is nonzero at the actual second seeded proper row by its
degree-two cardinal. The prefixes are \(\langle d,Z\rangle,\langle
d,Z,YZ\rangle\). The [typed 1260-role
transfer](#1610-the-final-one-active-case) uses precisely these grades,
exact zero-seed initial moments and the actual final diagonal; a zero-clock
spare is not a seeded role. For rank three with an eigenline quotient by it
and \(d\): the effective proper \(t\)-read is \(f_t+(\beta_{\rm
spare}/\omega_t)f_{\rm spare}\) when \(t\ne0\), preserving scalar inputs,
so the two-axis test applies.

For rank three without an eigenline, \(W+YW\) has rank four. The conditions
\(Yz,Y^2z\in W\) cost at most one dimension each; the first three shifts of
a nonzero choice are independent, else their span would contain an
eigenline. True passive fifths and sixths are \(z\mathcal P_2,z\mathcal
P_3\). For proper \(t\), the \(JH\) read is zero at the spare and nonzero
at its same-clock primary, so \(z_{\rm spare}=0\). Any fifth-clean spare is
impossible: its zero seed and degree-four primitive kill all earlier seeded
pools, then \(Nd=0\) kills the individual dirty tap. Its diagonal cannot
create any word, contradicting full \(E_{11}^-\). For \(t=0,z_{\rm
spare}\ne0\), raw-zero sixths instead are \((Yz)\mathcal P_2\). The genuine
fifths \(Yz,Y^2z\) give the same affine cofactor numerator for \(Yz\).
Correcting its scalar interpolant only by \(d\) pays its \(Jf\). Both
\(JH,Jf\) belong to this raw-zero sixth geometry, so the same binary test fails.

**Late-unit rank and the single-copy cut.** If no proper raw cube is
active, at least one unit cube is active: otherwise the shared affine trace
makes \(d=0\). Then \(Yd\) is true fourth, raw-zero, and scalar on the
strict prefix with \(f\propto V_r\) by the shared quadratic trace. More
generally for any such fourth with \(\deg f\le4\), \(f,Xf,X^2f,Jf\) are
actual raw-zero sixths (advance and subtract the true \(\Delta f\)). Here
their four proper reads are independent by the ramified check, so the raw sixth
restriction is at most the line of \(d\). Two late sites would leave a
sixth-clean one: either its cube is zero or two active unit cubes can be
cleared at the later one by a causal same-clock shear. At a zero-seed
sixth-clean row scalar degrees through five kill all earlier seeded taps,
and \(Nd=0\) kills the only other possible raw tap, contrary to full
\(E_{11}^-\).

If a proper copy \(t\) is active and the unit silent, the proper cubic
pools are again \(\Gamma/P_S'\). When \(\Gamma\ne0\), use the raw-zero
fourth \((Y-t)d\): its scalar profile has \(f(0)=f(t)=0\) and values
\(\Gamma/(\omega_xP_{S\setminus\{t\}}'(x))\) elsewhere. Its first three
shifts have rank three off \(t\), and \(Jf(t)\ne0\) by the check below. The same
sixth-rank contradiction rules this out. Its zero-pool alternative was
proved above.

With just one late unit \(j\), write the known proper cubic
\(d_x/g_x=D_0\psi(x)\) with \(\psi=(X-r)Q_2\). The actual raw tap satisfies
\(\beta_jd_j=-D_0r^3(\omega_0-r/12)\ne0\). On fourth geometry the two rows
\(\beta Y\) and \(\mathfrak w-(\mathfrak w_j/\beta_j)\beta\) are
independent: dependence makes \(\mathfrak w_x/\omega_x\) affine, whose
square in the definite \(X(X-r)\) rule has zero integral by the cofactor
identity. The raw read is determined by \(\beta\); thus the actual fourths
are \(d,Yd\). The leading proper \(u,v\) calibrate the affine \((\Delta
X^3)/d,Nd/d\) using true moments one and two and the actual diagonal. If
the unit occurs next, its two positive input moments \(0,d_j\) give
\((\Delta X^3)_j/d_j=u+v\), contrary to the affine value at zero. Otherwise
the third proper actual row has the three positive input moment solve
through degree three and fails its \(Nd\) fit. All guards are exact in
these 360 and 720 roles, retaining current-column values.

Finally with both mixed raw cubes active but **all** actual cubic pools
(including the unit pool) zero, \(d,Yd\) give two fourth axes after proper
concentration; the unit axis already has zero seed. The shared two-axis
test excludes this.

The [exact replay](dirk14-external-clock-replay.py) retains the single-unit
chronology in mode `--reverse-unit`, using the split monic role lift of §13. Thus a remaining
unit case has two late dead, so \(i_b=13,\ i_a=11\), with one middle stage.
The late sites are one unit and one proper, both with nonzero actual
reflected cubics and a nonzero actual reflected cubic pool vector.

#### The four-proper ramified checks

Write \(P=P_S,\ H=XP,\ K=(X-r)H,\ c_*=1/2\), and \(Jf(t)=\int_0^t f\).
In the valuation ring \(\mathcal O\) at a place over five take \(\pi^6=5\) and write \(x_*=(x-c_*)/\pi\).
The identity
\[
 D_6(c_*+X)=429X^6-495X^4/4+135X^2/16-5/64
\]
makes \(D_6(c_*+\pi T)/(429\cdot5)\) monic integral with residue \(T^6-1\).
The six proper roots reduce to \(h=\bar c_*\ne0\), and their six \(x_*\) have distinct residues in \(\mu_6\).
Put \(U(T)=5\int_0^r(K(X)-K(T))/(X-T)\,dX\) and \(A=5JH\).
Their residues are \(h^5T,hT^5\): only the coefficient of \(X^4\) in either integrand survives,
and \(-r-\sum S\) reduces to \(0\), \(-\sum S\) to \(h\).
Thus \(U(x)=5\omega_xK'(x)\) is a unit at each proper cardinal, and \(JH(x)\ne0\) there.

For an integral polynomial \(G\) of degree at most five, put \(B=5JG\).
The primitive difference at \(t_0=c_*+\pi a_0\) is
\[
 (A(t_0)B(t)-B(t_0)A(t))/5=\int_{t_0}^t R,\qquad R=A(t_0)G-B(t_0)H .
\]
Here \([X^4]R\in5\mathcal O\), as both terms reduce to the same product modulo \(5\mathcal O\).
If \(\widehat R(T)=R(c_*+\pi T)/\pi^j\) is integral with \(0\le j\le3\),
\((A(t_0)B(t)-B(t_0)A(t))/(5\pi^{j+1})\) reduces to \(\int_{\bar a_0}^{T}\overline{\widehat R}\).
Indeed the single nonunit integration divisor \(5\) is on the \(T^4\) term:
its unscaled coefficient lies in \(5\pi^4\mathcal O\) even after translation.

**Two-axis cofactor.** A common projective root may be taken algebraic. Write \(L(X)=A_1+B_1X\) for its
linear denominator, and scale so \(\ell(T)=L(c_*+\pi T)\) is primitive integral.
Let \(d=\bar r_*\) and \(Q=\prod_{x\in S}(T-\bar x_*)\). The scaled weights \(5\pi^4\omega_x\)
reduce to \(h^5/[(\bar x_*-d)Q'(\bar x_*)]\).
After multiplying the first homogeneous equation by \(25\pi^4\), a reduced denominator
zero at one of the four measured roots gives exactly one nonzero term. A constant
reduced denominator gives a nonzero multiple of \(-1/Q(d)\).
Otherwise let \(s\) be its finite residue root, outside those four roots; the first equation,
after legitimate division by the denominator values, gives \(F(1)=0\), where
\[
                      F(M)=\sum_{Q(a)=0}\frac{M(a)}{(a-d)(a-s)Q'(a)} .
\]
The simultaneous scalar interpolant has \(f(0)=0,\ f(x)=L(x)/(\omega_xP'(x))\).
Use \(G=\pi f/5\): \(G/X\) is the remainder of \(\pi(X-r)L/U\) modulo \(P\), so
it is integral (\(\pi L\) is integral and \(U\) is a unit in the monic quotient).
The distinct scaled nodes give \(G(c_*+\pi T)/\pi^2\) integral with residue
\(h(T-d)\bar\ell(T)/\bar U(h)\) by interpolation; \(H(c_*+\pi T)\) is divisible by \(\pi^4\).
With \(B=\pi Jf,\ t_0=c_*,j=2\), the primitive difference now gives from the two
actual equations \(F(M)=0\) for \(M(T)=\int_0^T(v-d)(v-s)\,dv\).
If \(s\ne d\), partial fractions in the two tests give \(Q(d)=Q(s)\), then \(M(d)=M(s)\);
the affine polynomial part of the second test has zero top divided difference.
But \(M(s)-M(d)=-(s-d)^3/6\ne0\). If \(s=d\), the first test requires \(Q'(d)=0\),
whereas \(Q'(d)/Q(d)=5/(2d)-1/(d-e)=-1/(d-e)\) for the omitted proper residue \(e\).
This covers all projective denominators, including reduction at a marked clock or infinity.

**Other scalar checks.**
* For the two paired labels \(u,v\), take the stated \(f\) and set \(G=f/5=X(X-u)(X-v)q\);
  the affine \(q\) interpolates \((X-r)/U\) on the other two labels. This is integral by
  remainder modulo the monic two-node hull; scaled interpolation gives \(G(c_*+\pi T)/\pi^3\) with residue
  \(h(T-\bar u_*)(T-\bar v_*)(T-d)/\bar U(h)\). At \(t_0=u,j=3\) the primitive difference
  gives the \(JH,Jf\) cross divided by \(\pi^4\), with residue a unit times
  \(-(\bar v_*-\bar u_*)^3(\bar u_*+\bar v_*-2d)/12\).
  There is no distinct midpoint in \(\mu_6\): \(a+b=2d\) gives \(a^{-1}+b^{-1}=2/d\) by
  Frobenius, hence \(ab=d^2\) and \(a=b=d\).
* \(Jp(x)=x^3(2y-x)/12\) for \(p=X(X-x)(X-y)\) is nonzero by the residue (also swap \(x,y\)).
  Its cross with \(V_r\), divided by \(y-x\), has all-equal specialization \(h^7/12\)
  by \(V_r(r)=0,V_r'(r)=r^3\). The \(Jp,J(Xp)\) two-read determinant is
  \(-x^3y^3(y-x)^3/120\) exactly.
* \(V_r\) is nonzero on \(S\), and \(JV_r/V_r=X(X-r)(2X-r)/(2Q_2)\) has cubic
  remainder modulo \(P\) with leading residue \(1/h^2\), because \(Q_2\) reduces to \(h^2\).
  This proves independence of \(V_r,XV_r,X^2V_r,JV_r\) there.
* In the masked late primitive test, \(G=f/(5\Gamma)=X(X-t)q\), where \(q\) is the degree-two remainder of
  \((X-r)/U\) on \(S\setminus\{t\}\). Its residue is the expansion of
  \((X-h)/(h^5 X)\) modulo \((X-h)^3\), with leading coefficient \(-1/h^7\).
  Hence \(Jf(t)/\Gamma=5JG(t)\) reduces to \(-1/h^2\).

These scalar proofs replace only the fixed `proper` and `late` groups of
the [historical split replay](https://github.com/dzhang314/RKResearch/blob/f63153bd39e7c0ce35a5aecd7bac2afdee48e064/ai-generated/research/dirk14-external-clock-replay.py).

### 17.6. The last mixed pair at the dead unit

In this crop let \(t\in S\) be the late proper
copy, \(U=S\setminus\{t\}\), and \(G=J(XP_S)\).
The three paid cubic moments give pools
\(M(x)/(XP_S)'(x)\) on \(0,S\), \(M=A+BX\ne0\).
At least four pools survive, so \(d\mathcal P_3(Y)\)
has rank four. With \(\Delta(XP_S)=-G(Y)g\)
this fills the true sixth prefix: a cyclic
vector zero on the proper raw is zero at
its seeded mate, where \(G(t)\ne0\). The true
fifth \(Y(Y-t)d\) is scalar there with
\(f_0(0)=f_0(t)=0\), \(f_0(x)=M(x)/(\omega_xP_U'(x))\)
on \(U\). The entire raw-zero sixth geometry
is \(\langle f_0,Xf_0,G\rangle\). The true
scalar fifth lift pays \(Jf_0\) and gives
\[
 \mathcal C=\det_{x\in U}[f_0(x),xf_0(x),G(t)Jf_0(x)-Jf_0(t)G(x)]=0 .
\]
If fifths were not cyclic, their rank would
be four and their two raw reads rank two,
by \(d,Yd\). A second raw-zero fifth has
profile \(C_0f_0+C_1Xf_0+C_2G\).
Its \(\beta\) test gives \(C_1B+C_2T=0\),
\(T=\sum_S\omega_xG(x)\). Its \((Y-t)\)-advance
has zero \(t\)-read, so in sixth geometry is
\(f_0\) times an affine polynomial. A zero
of \(M\) on \(U\) forces \(C_2=0\), then
\(B\ne0\) forces \(C_1=0\), impossible.
Otherwise the top divided difference gives
\(C_1+C_2\sum_U\omega_x(x-t)G(x)/M(x)=0\);
\(C_2\ne0\), so
\[
 \mathcal N=T\prod_U M(x)-
 B\sum_{x\in U}\omega_x(x-t)G(x)\prod_{y\in U\setminus\{x\}} M(y)=0 .
\]
Its homogeneous cubic/cubic resultant with
\(\mathcal C\) is nonzero. Hence fifths are
\(d\mathcal P_2(Y)\), and true clock advance
and independence through \(Y^3d\) give
fourths \(d\mathcal P_1(Y)\).

Both raw sites follow all four seeded proper sites \(u,v,w,x\). Use the
[actual cyclic first-four
tests](https://github.com/dzhang314/RKResearch/blob/bc82e9f20/ai-generated/research/DIRK14-SIX-SHARED-THREE-EXTRAS.md#the-first-four-actual-proper-reads)
and [exact
guards](https://github.com/dzhang314/RKResearch/blob/bc82e9f20/ai-generated/research/dirk14-six-shared-zero-clock-replay.py);
these use only the actual affine fourth and quadratic fifth ratios, not
their older pool count. \(u,v\) precede both raws, and no \(u,v,w\) is
fifth-clean by the short hull. A raw \(h\) before \(w\) gives \(\Delta
X^3/d=u+v\) by its two seeded positive moments. Two such distinct raws
would make the affine ratio constant, contrary to \(3u/2\) at \(u\). For
\(h=u,v\) the leading reads and nonzero half factors contradict it; for
\(h=w\) a causal same-clock subtraction would make \(w\) prematurely
fifth-clean. Otherwise the before-third two tests at \(w\) use the \(\Delta
X^4/d,N(Y-h)d/d\) ratios determined at \(u,v,h\). If the first raw is
between \(w,x\), its marked hull \(X(X-u)(X-v)(X-w)\) has zero fifth read
there and nonzero at each earlier seeded mate, so \(h\) cannot duplicate
those clocks. The after-third tests are the actual \(Nd\) error at \(w\)
and \(N(Y-h)d\) error at the first raw, with its diagonal killed. The
proper/zero guards are \(46939,99022\) and \(92741,42480\) at \(100279\).
There is no second earlier raw input and no division by the fourth seeded
cube.

**Proper raw first.** The true fourth \((Y-t)d\) is scalar through this raw
with \(f(0)=f(t)=0,\ f(x)=f_0(x)/x\) on \(U\). Its fifth primitive
correction is \(Jf(Y)g\) there, including the current column. The cyclic
multiplier vanishes at the active raw \(t\), so \(Jf(t)=0\) at its seeded
mate. This linear form has nonzero resultant with \(\mathcal C\).

**Unit raw first.** Write \(w_x=xd_x\) at seeded proper clocks, \(z=w_t\),
and \(\phi=\phi_0+zL_t\) the anchored interpolant, with \(L_t\) the
cardinal on \(0,S\). The fifth \(N(Yd)-\Delta\phi\) is \(J\phi(Y)g\)
through the first raw unit. Its cyclic multiplier vanishes at zero, hence
\(J\phi(x)=q_1(x)w_x\) on the seeded sites for affine \(q_1\). At the last
raw proper \(j\) the only new \(Yd-\phi(Y)g\) input is its own \(td_j\).
Its actual fifth read \(tN_{jj}d_j\) gives \(q_1(t)=N_{jj}\), so
\(J\phi(t)=N_{jj}z\) even at \(z=0\). On \(U\) the affine relation gives
\(R_3+zR_2=0\), \(R_3=\det_U[w,Xw,J\phi_0]\), \(R_2=\det_U[w,Xw,JL_t]\),
with no division.

Because \(j\) is last before the receiver,
\(\mathfrak w_j=\beta_j(N_{jj}+\omega_r-r+t)\);
the proper pool gives \(t\beta_jd_j=M(t)/P_S'(t)-\omega_tz\).
With \(a_x=\kappa/H_r'(x)\), multiplying the
true \(\mathfrak w Yd=0\) by \(z\) yields
\[
 Q_0+zQ_1+z^2Q_2
 =z\sum_{x\in S}a_xw_x+
 (M(t)/P_S'(t)-\omega_tz)
 [J\phi_0(t)+z(JL_t(t)+\omega_r-r+t)]=0 .
\]
The necessary sextic \(R_2^2Q_0-R_2R_3Q_1+R_3^2Q_2=0\)
is valid also at \(R_2=0\). Its homogeneous
resultant with \(\mathcal C\) is nonzero.

The [same replay](dirk14-external-clock-replay.py) tests 120 ordered roles
at \(100279\), products \([23688,18089,3567]\) for the noncyclic,
proper-first and unit-first resultants. There is no division by a vanishing
seeded read or omitted projective chart. This excludes only \(\lambda=1\)
in the exact real width-twenty, live-literal-origin, \(m=5,e=4\),
twelve-dead chart without dead numerical zero. No conclusion is drawn about
the other exterior clocks, the finite exceptional set, or the unrestricted
stage interval.

### 17.7. Only finitely many exterior clocks can survive

In the same chart, **\(i_a\ge11\) is impossible for every
exterior \(\lambda\)**, where \(i_a,i_b\) are the first two
proper live indices. First exclude \(i_a\ge11,\ i_b\ge13\);
then handle the adjacent \(11,12\) case. Thus any candidate
must have \(i_a=9,10\). The final transfer also excludes all
consecutive proper receivers. The finite first-eleven guard
of §17.3 still applies; it does not classify those values.
The previous [finite-only proof](https://github.com/dzhang314/RKResearch/blob/13934c2cdc67230fb8db3996f8fe558f10069df4/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#177-only-finitely-many-exterior-clocks-can-survive)
remains pinned.

**Which local cases are unchanged.** Keep \(r,s,S,\xi,H\)
from §17.4. The six seeded cardinals in the strict reverse
crop do not depend on \(\xi\): a late exterior has seed zero,
even at the literal origin's clock. No late exterior uses
§17.5 directly. If there is one with all proper raw cubes
zero, \((Y-\xi)d\) gives the same four independent raw-zero
sixths from \(V_r\); two extras would leave an impossible
sixth-clean zero-seed row. A silent exterior and active
proper copy give the same masked \(Jf(t)\) obstruction for
nonzero pools. At zero pools the passive eigenline, if
present, is the spare axis; in the rank-three no-eigenline
case the raw-zero sixth space is \((Y-\xi)z\mathcal P_2\), with the same two moments from
the true fifths \((Y-\xi)z,Y(Y-\xi)z\). The typed 1260
test has no new seeded role. Both active with all pools
zero still give the two true fourth axes. It remains to
consider just one active exterior, or the mixed active
two-raw nonzero-pool case.

**One mask paid at both receivers.** Let \(L_r,L_s\) be the
degree-six scalar cardinals on \(0,S,r,s\). Their marked
inputs are the actual two seeded receiver indicators
through \(s\), including the current coordinates; dead
repeats contribute nothing. If a genuine sixth \(z\)
equals \(f(Y)g\) through \(s\) except at \(r,s\), where
\(z=0\), take \(\deg f\le6\) and put
\[
 f_*=f-f(r)L_r-f(s)L_s .
\]
Then \(z=f_*(Y)g\) through \(s\), so the true seventh
\(Nz-\Delta f_*\) reads \((Jf_*)(Y)g\) through that
prefix, including both actual diagonals. Its paid ratio
from §17.4 is the single linear exterior test
\[
       (s-\xi)Jf_*(s)-R(r-\xi)Jf_*(r)=0,
                          \qquad R=\rho_0s/r .                  \tag{26}
\]
No dead tap is treated as a scalar cardinal. This uses
actual sixth support and the seventh pool, not an
eighth-pure retap.

**One late exterior.** On the strict \(r\)-prefix
\((Y-\xi)d=D V_r(Y)g,\ D\ne0\). Fourths are cyclic:
when the raw \(\beta\)-tap is nonzero, use \(\beta(Y-\xi)\)
and the raw-eliminated \(\mathfrak w\) row. Dependence
would make \(\mathfrak w_x/\omega_x\) affine on \(S\),
contrary to the definite \(X(X-r)\) square. When the raw
\(\beta\)-tap is zero, use \(\beta,\beta Y\) on the proper
sites instead. The raw \(\mathfrak w\)-tap cannot also be
zero, because then the aligned fourth has rank at most
one, contrary to \(d,Yd\). Thus either raw tap solves the
extra coordinate, and fourths are \(d\mathcal P_1(Y)\).

Name the four seeded clocks in physical order \(u,v,w,x\).
Leading visibility puts \(u,v\) before the raw.
At seeded \(i\),
\(d_i=(u^3/6)V_r(i)(u-\xi)/(V_r(u)(i-\xi))\) in the
unit-seed comparison. Write \(E=\Delta X^3/d,\ Z=Nd/d\);
\(E(u)=3u/2,\ Z(u)=u/2\) and
\(E(v)=u+v+v^3(v-2u)/(12d_v)\). A raw before \(w\) needs
\(E(\xi)=u+v\) by its two positive moments \(0,d_j\).
But the difference is \((\xi-v)/(v-u)\) times the nonzero
\(v-u/2+v^3(v-2u)V_r(u)/(2u^3V_r(v))\).
At \(w\) the actual taps \(a_i\) are its moments one, two,
three on \(u,v,w\), including its diagonal. Its \(Nd\) read
requires the cubic
\[
 (v-\xi)(w-\xi)^2\left(\sum_i a_i d_i-Z(w)d_w\right)=0 .
\]
The stated factors clear it to degree at most three:
\(E(w)d_w\) is a fixed linear combination of \(d_w,d_w/d_v\),
so the \(w\)-tap numerators are affine over \(w-\xi\);
\(Z(v)\) is a fixed combination of \(1,d_v,1/d_v\).
Take \(Q\) the quadratic hull of proper intermediate
labels, padded to two distinct labels of \(S\). The true
\((Y-\xi)Q(Y)d/D\) matches \(f=QV_r\) as in (26).
Its linear equation and the actual cubic are incompatible
in all 4320 ordered roles.

**The mixed nonzero pools enter after the four seeds.**
The actual cyclicity forms and first-proper-raw tests of
§17.6 still apply. If a raw precedes the fourth seed, the
first such raw is the exterior. Two raws before the third
would give \(E=u+v\) at two distinct clocks, contrary to
\(E(u)=3u/2\). Keep \(t,U,M=A+BX,\mathcal C\) from
there, and write \(D_i=(i-\xi)d_i\) at proper seeds.
If exterior comes before the third proper, the true
\(E(\xi)=u+v\) yields the fixed ratio
\(D_v/D_u=-v^3(v-2u)/(2u^3(v-u/2))\).
When neither is paired this is linear in \(M\)
since \(D_i=M(i)/(\omega_iP_S'(i))\) at unpaired \(i\).
Whenever exterior comes before the fourth proper,
put \(L=\{u,v,w\}\), \(K=X\prod_{i\in L}(X-i)\).
The true cyclic \(\Delta K/d\) is zero at the raw and
equals \(-JK(i)/d_i\) at the seeds. Interpolating at
\(\xi\) and cancelling the proper clock differences
gives \(\sum_{i\in L} JK(i)/(P_L'(i)D_i)=0\).
For paired \(t=u,v\) before the third use also the fixed
ratio; the result is again linear in \(M\).
If \(t\notin L\) between third and fourth, it gives a
cleared quadratic in \(M\). All these forms are coprime
to \(\mathcal C\).

For the remaining between-third/fourth case \(t\in L\),
the hull equation determines its \(D_t\) from the two
unpaired values, with nonzero denominator. Hold \(M\)
fixed and use dummy exterior \(h\); then
\(d_i(h)=c_i(u-h)/(i-h)\), with fixed \(c_i\) from
\(d_u=u^3/6\). In the earlier seed rows of \(L\), the
ratios \(Q_i(h)=(i-h)\sum_j a_{ij}(h)c_j/c_i\) of the
genuine fifth \(N(Y-h)d\) are affine in the dummy:
the tap numerators are affine over \(i-h\), by the same
moment solve as above. At the first raw, its actual
positive taps divided by \(d_{\rm raw}\) are the solve
\(\alpha(h)\) for moments \(0,1,E_h(h)\), affine in \(h\).
The raw diagonal is masked. The fifth residual
\[
 (u-h)\sum_i\alpha_i(h)c_i-\sum_i L_i^{\,L}(h)Q_i(h)
\]
has degree at most three and vanishes formally at \(u,v,w\).
At \(u\) both terms vanish. At \(v\) or \(w\) the cleared
current seed numerator becomes \((u-h)\) times the
derivative of the seed taps with respect to its cubic,
having moments \(0,1,E_h(h)\); at \(v\) the third moment
is \(u+v\) and the missing \(w\)-tap is zero. Thus an
actual exterior would force the residual at dummy \(h=0\)
to vanish. Every such residue is a unit in the monic
\(\mathcal C(A,1)\) quotient, as are its denominators.
This leaves both raws after all four seeds.

**Two late mixed raws.** Exterior-first uses the identical
last-tap sextic in §17.6 after replacing \(xd_x\) by
\((x-\xi)d_x\); the current raw proper term is
\((t-\xi)N_{jj}d_j\), so nothing divides by a zero seeded
cube. For proper-first the true fifth
\((Y-\xi)(Y-t)d\) has scalar profile \(f_0\) of §17.6.
Multiply it by \(Q=Y-y\), choosing \(y\in S\) to erase the
one possible intermediate proper label not already
masked. Then \(f=Qf_0\) in (26), yielding \(l_0+l_1\xi=0\).
The proper-first primitive requires
\[
 D(\xi)=\sum_{x\in U}JL_x^{\,0,S}(t)f_0(x)
                 \prod_{y\in U\setminus\{x\}}(y-\xi)=0.
\]
Its cleared cubic \(D_0l_1^2-D_1l_0l_1+D_2l_0^2=0\)
is necessary even when \(l_1=0\), and is coprime to
\(\mathcal C\) in all 480 roles.

The [shared exact replay](dirk14-external-clock-replay.py)
mode `--exterior-two-receiver` uses one split-root bank
at \(100279\), with no sampling of the actual exterior.
Early mixed counts/products are
\([720,1440,120,120,2160]/[92741,78021,486,38723,6579]\);
the one-early bracket, sole mask and mixed mask give
\([360,4320,480]/[10876,28792,68155]\).
The affine and homogeneous checks lift to every actual
proper tuple by the monic split-root argument of §13.

Finally the number of later dead stages after \(b\) is
\(15-i_b\). For \(i_a\ge11\), \(i_b=14\) leaves at most
two intermediate physical rows and \(i_b=13\) at most
one, exactly the masks used above. At \(i_b=15\) there
are no later dead rows and §17.5 applies without the
exterior. For \(i_a\ge11\) only the adjacent \(11,12\) case
is left.

#### Adjacent first and second proper receivers at eleven and twelve

There are three late dead stages. Now \(\rho=F(s)/F(r)\)
by §17.4 and (26) holds with **no intermediate inputs**.
Write \(\ell(f)=Jf_*(s)-\rho Jf_*(r)\), where \(f\) is
the degree-four anchored interpolant of values on \(S\).
Write \(\ell_x=\ell(L_x^{\,0,S})\).
This is a paid row on every raw-zero true sixth prefix;
all four \(\ell_x\ne0\) by the exact check.

**The fifth injects into its three raw reads.** If \(z\)
is a raw-zero fifth prefix with scalar read \(f\), the
true \(Yz\) and \(Nz-\Delta f\) have raw-zero sixth
prefix profiles \(Xf,Jf\), respectively. The \(\beta\)
test and the three \(\ell\) tests give
\(\omega f=\ell f=\ell(Xf)=\ell(Jf)=0\).
Their \(4\times4\) determinant is nonzero, so the actual
strict fifth crop has rank at most three. The last
primitive equality uses causal prefix equality including
the current diagonals, not a closed transformed method.

**All cubic pools vanish.** Mask \(d\) at its \(k\)
distinct cubic-active raw clocks (a raw is active when
its actual cube is nonzero) and mark through \(Y^{3-k}\).
The raw-zero sixths force the \(\ell_x x^j\) moments
\(0\le j\le3-k\) of the unmasked proper profile \(f\)
to vanish. With no active exterior these square
Vandermonde moments give \(f=0\), impossible for nonzero
\(\Gamma/P_S'\) pools. Otherwise put \(q=k-1\).
If \(q=0\), \(f\) is a nonzero multiple of \(V_r\) and
\(\ell(V_r)\ne0\). If \(q=1\), \(f\) at the three unmasked
proper sites is \(M(x)/(\omega_xP_U'(x))\);
the two moments are independent linear forms on \(M\).
If \(q=2\), the single moment and the nonzero affine
\(M\) force both unmasked values to be nonzero. The five
actual cubic clocks give five independent \(d\mathcal P_4(Y)\)
sevenths; \(\Phi=\Delta H,Y\Phi\) give two more independent
modulo them, detected by the two active raw/seeded proper
pairs where \(\Phi=-JH(Y)g\). All seven vanish at \(r\),
contrary to \(f_7^-=7\) and \((\Delta X^6)_r/g_r=J^2H(r)\ne0\).

**Ranks and activity at zero pools.** Three distinct active
raw labels would make \(F_5\) on the crop equal \(d\mathcal P_2(Y)\),
by its injective raw read. With active exterior there would
be two fifth-clean proper seeded sites, one among the first
three, impossible by the short anchored hull. Otherwise the
three paired proper seeds \(u,v,w\) precede the only fifth-clean
proper seed \(x\). The marked \(K=X(X-u)(X-v)(X-w)\) makes
\(\Delta K\) vanish at any raw before \(x\), but not at its
seeded mate, contrary to cyclic fifths. Thus the raw copies
follow \(x\). Its true degree-four cardinal taps \(W_i\)
and \(Nd=NYd=0\) give \(d_i\propto1/(W_iP'_{\{u,v,w\}}(i))\).
At the first raw repeat \(t\), compare the genuine fifth
\(\Delta L_i^{\,0,S}\) on the pair to obtain its true normalized
raw tap as the seeded tap minus \(JL_i(t)\), divided by the
seeded cube. Comparing the genuine fifth \(N(Y-t)d\) then
cancels the seeded taps and kills the actual current diagonal
by \(t-t=0\). It requires the nonzero residual
\(\sum_{i=u,v,w}(i-t)JL_i(t)d_i=0\).

At most two clocks are now active. If the fourth and fifth
crops were equal, they would be clock-invariant. Causally
concentrate \(\beta\) on each proper fibre to give one
fifth-clean proper measurement of nonzero seed. Its first
measurement needs three distinct seeded dirty proper clocks
before it by the short hull (an exterior cannot acquire a
seed). Thus all three extras are proper and precede it.
Its true degree-four cardinal taps and \(Nd,NYd=0\) kill a
cubic supported at at most two such clocks, impossible.
Hence the fourth/fifth crop ranks are \(2,3\): the fourth
contains \(d,Yd\) for two active clocks, or \(d,Nd\) in the
one-active case by the leading second proper tap.

**Two active clocks.** Fourth is \(d\langle1,Y\rangle\).
The first two proper seeds \(u,v\) are both on active fibres
and have nonzero cubic: if the second cubic were zero, its
actual \(\Delta X^3=v^3(v-2u)/12\ne0\) could not be a
cyclic fourth. A first raw before the third proper seed
\(w\) either is silent and has zero strict row by its three
scalar moments, or must have the ratio \(\Delta X^3/d=u+v\)
from its two positive moments \(0,d_j\).
Neither \(3u/2\) at \(u\) nor
\(u+v+v^3(v-2u)/(12d_v)\) at \(v\) equals it.
The true \(w\)-cardinals on \(0,u,v,w\) and \(Nd(w)=0\)
fix \(d_v/d_u\). Put \(K=X(X-u)(X-v)(X-w)\) and
\(Z_t=N(Y-t)d\) for \(t=u,v\). Its nonzero \(w\)-read is
independent of \(t\), so \(\Delta K-cZ_t\) is fourth for
\(c=-JK(w)/Z_t(w)\), by the rank-three fifth.
If the first raw precedes \(x\), a silent raw again has
zero strict row, this time by its four scalar moments.
An active one at \(t\) has normalized positive taps
\(\alpha_i\) on \(u,v,w\) from \(0,1,(\Delta X^3/d)(t)\).
Its current diagonal is killed by \(Y-t\); comparing the
actual fourth \(\Delta K-cZ_t\) with the seeded \(t\)-read
requires
\[
 JK(t)/d_t+c\big(Z_t(t)/d_t-\sum_i(i-t)\alpha_i d_i\big)=0,
\]
an impossible exact residual. Thus at \(x\) the first
three scalar powers and \(Nd=0\) solve the four actual
positive taps, including the current diagonal. The
fourth read \(a_{xx}K(x)-JK(x)-cZ_u(x)\) is nonzero there,
although \(d_x=0\).

**One active clock.** With \(e=d/d_u\) concentrated on
clock \(u\), the fourth is \(\langle e,Z\rangle\),
\(Z=Ne\), with \(Z_v\ne0\). If it is clock-invariant its
other direction is local at \(v\). A first raw before
\(w\) is impossible: if silent its first three moments
kill every strict tap, and if active its true
\(\Delta X^3/d=u+v\) contradicts \(3u/2\) at \(u\).
Then the fourth-clean \(w\) has a nonzero degree-three
cardinal at \(u\), contrary to \(Nd(w)=0\).
If not clock-invariant, the fifth is
\(\langle e,Z,YZ\rangle\). Causally clear the later
cubic values on clock \(u\) so \(e\) is the actual head
axis, carrying all seeds. The [typed check of §16.10](#the-typed-fifth-residual-covers-the-small-kernels)
applies to the first three distinct seeded nonaxis
proper labels: its degree-two or marked-cubic test
kills preceding unseeded \(Z\)-inputs, and it separates
the dirty tap from any surviving seeded \(u\)-repeat.
The exterior remains unseeded and adds no scalar type.
It uses the same actual current diagonal and the
existing 1260-role residual, with no extra rooted
projection or full padded rank assumption.

All zero strict rows above have zero seed and contradict
full actual \(E_{11}^-\), regardless of their diagonal.
The same replay mode adds the adjacent \(\ell\), \(V_r\),
affine, fifth-rank, and repeat/weight products
\(30162,16990,74087,29427,37191,37236\) at \(100279\).
The final two-label checks give \(1440,720,720\) roles
with products \(69836,4954,28964\).
This excludes the adjacent \(11,12\) case.

#### Earlier consecutive receivers are also impossible

For \(i_a=9,10\) and \(i_b=i_a+1\), the actual retap in §17.4
fixes the only possible exterior before any arithmetic:
\[
 \xi=\frac{rs(F(s)-\rho_0F(r))}{rF(s)-\rho_0sF(r)}.
\]
Insert this exact value into the published forward
variable-exterior transfer of §17.3, with \(a=1-s,b=1-r\).
Its actual measured labels remain \(0,a,S\), where
\(S\) consists of four proper shared labels and
\(\lambda=1-\xi\). The exterior is a genuine measured
scalar donor, not an extra seed-zero position. All five
dead labels precede \(a\) by §17.1; the current seventh
is zero and the old forward receiver's degree-six
payment, including its original-gauge rooted square,
is unchanged.

At the split prime \(100279\), all 30 substituted retap
leaders and grid differences are nonzero. The 300 signed
two-mask determinants, 900 half factors, 5580 short hulls
and 24660 corresponding cardinal taps have nonzero
products \(93427,6463,39050,100190\). Thus physical nine
has zero cubic pools, and its original double/triple
branches use their same seven guards. At ten, nonzero
pools first require three distinct active labels; both
kernel tests (cross coefficients and balanced residual)
are paid in the same substituted fields. The remaining
zero-pool branches use the same Cramer, actual last
column, and typed comparisons, including the original
current diagonal and any seeded same-clock copy.

The same replay mode checks the full old stage-nine and
stage-ten banks with the substituted measurement set, and
the earlier typed and two-geometric loops without changing
their row formulas. For example their final typed products
are \(91590,91590,88913\), the two-geometric \(7200/51849\).
The guarded rational expressions after substitution use
only the ordered proper labels; the §13 split-root lift
checks all their actual roles. There is no sampled
exterior parameter or numerical interval assumption.
This excludes the two early adjacent placements; the
nonadjacent \(i_a=9,10\) cases are narrowed further below.

#### The second proper receiver is at most twelve

The earlier count \(15-i_b\) also holds when \(i_a=9,10\).
For \(i_b=14\) or \(13\), the preceding **strict-\(r\)**
cuts apply unchanged: these use the unshared reverse
receiver, actual seeded \(0,S\), and one or two later
dead rows, not the number of intervening rows before
\(s\). The no-late case at \(i_b=15\) is already excluded.
Only the one exterior at \(i_b=14\) or the mixed
active proper-first case at \(i_b=13\) can survive those
local cuts. Use their already paid polynomial constraints,
before comparing the two receivers:

* In the sole exterior case, the true third proper
  \(Nd\) residual above is the degree-three polynomial
  \(P_3(\xi)\).
* In the mixed case, the homogeneous resultant of the
  binary cubic \(\mathcal C(A,B)\) and proper-first
  \(D(\xi;A,B)\) is necessary at the actual \(\xi\).
  The latter is linear in \(A,B\) with coefficients of
  \(\xi\)-degree at most two, so the resultant has degree
  at most six. Use the three linear-form rows in its
  Sylvester matrix; no division by an actual \(M\) or
  assumption on its residue is used.

Now use the same forward variable-exterior bank of §17.3
at \(i_a=9,10\), with \(\lambda=1-\xi\) still a **measured**
forward label. For each ordered proper role, the selected
fully split prime has integral coefficients and unit
leader for the late parameter polynomial. Thus any actual
\(\xi\) is integral at an extension of the proper-root
place, and its residue belongs to an irreducible factor.
Check the forward guard denominators and values in every
such factor field, not just on prime-field roots. This
pays the original stage-nine/ten exclusions at the
actual exterior. The two receiver orders and word
orientations are kept separate.

The [exact intersection replay](dirk14-exterior-clock-intersection-replay.py)
takes the shared exterior runner path and a final
argument `sole` or `mixed`. It reuses the existing
late cubic, mixed profile, early guard and typed-row
arithmetic. The 720 sole cubics at \(5000321\) give 244
distinct pair-local residue factors; the 120 mixed sextics
at \(5001299\) give 336. All measured/cardinal, signed
Gram, half-factor, short hull and short-cardinal guards
survive. The stage-nine/ten/typed/two-geometric counts
are \(118584,191540,82960,58560\) and
\(163296,263760,114240,80640\), respectively.
All actual proper tuples are covered by the §13 split lift;
no ordering or interval premise on the exterior is added.

Thus the remaining placements are \((9,11),(9,12),(10,12)\),
among the finite first-eleven exceptions. No existence
or exclusion of the remaining placements is asserted.

### 17.8. The exterior mask is excluded

The cut below rules out any \(i_b\le12\) in this exact chart,
using the global actual sixth and seventh ranks. Together with
the \(i_b\ge13\) exclusions in §17.7 this exhausts the chart.

**The paid raw rank.** Use the actual reverse setup \(r,s,S,\xi,Y,N,g\) of §17.4:
the strict \(r\)-prefix has four proper **seeded** labels \(S\),
the literal origin of clock zero, and \(15-i_b\) genuinely seed-zero
raw sites. The receiver is sixth-clean, and its actual degree-five
cardinal taps on \(\{0\}\cup S\cup\{r\}\) are \(\omega_x\);
in particular \(\omega_r=N_{rr}\). On the **global** true spaces,
§1 gives \(\dim F_6^-=5,\dim F_7^-=7\).

Put \(H=X\prod_{x\in S}(X-x)\), \(q=JH\), \(I=Jq\).
The true sixth \(\Phi=\Delta H\) reads \(-q(Y)g\) strictly
before \(r\). The true seventh \(\Psi=\Delta((X-r)H)\)
reads \(-J((X-r)H)(Y)g\) strictly before \(r\), and
\(\Psi_r/g_r=I(r)\ne0\) by §17.4. Let
\(\mathcal K=F_7^-\cap\ker(\operatorname{read}_r)\);
it has dimension six and contains the **whole** \(F_6^-\),
including any later support. A strict seeded read is normalized
by its actual nonzero seed.

Suppose \(v\in F_6^-\) has zero reads on the raw sites before
\(r\). Its normalized four proper reads have an anchored
interpolant \(f\) on \(\{0\}\cup S\), of degree at most four.
The true \(v\) vanishes at the literal reverse origin, so
\(v=f(Y)g\) on the entire strict prefix, with no assumed
equality at \(r\). Thus \(Nv-\Delta f\) is a genuine seventh
with strict profile \(Jf(Y)g\). Its actual normalized \(r\)-read
is \(c=Jf(r)-\omega_r f(r)\): the true \(v_r=0\) removes exactly
the current diagonal term. Consequently \(I(r)(Nv-\Delta f)-c\Psi\)
is in \(\mathcal K\), raw-zero, with normalized proper reads
\[
       T_r f=I(r)Jf+[Jf(r)-\omega_r f(r)]J((X-r)H).
\]
This construction also pays the \(Xf\) reads from the actual \(Yv\)
in \(\mathcal K\). No arbitrary scalar vector has been lifted.

Apply the construction to the genuine sixth \(-\Phi\),
whose anchored interpolant is the interpolant of \(q|_S\)
and whose normalized proper reads are denoted simply by \(q\).
The image on \(S\) of the raw-zero kernel \(\mathcal K_0\)
contains \(W=\langle q,Xq,T_r q\rangle\). An exact split-root
check below shows \(\dim W=3\), and
\[
            f,Xf,T_rf\in W\quad\Longrightarrow\quad
                    f\in\mathbb R q                         \tag{*}
\]
as a vector of four proper reads (apply \(T_r\) to the anchored
interpolant). Suppose the image of \(\mathcal K_0\) on \(S\)
were only \(W\). Write \(a_0\) for the raw restriction rank of
\(\mathcal K\); then the kernel of the map \(\mathcal K_0\to W\)
has dimension \(6-a_0-3=3-a_0\). By (*), the raw-zero part
of the genuine **global** \(F_6^-\) has dimension at most
\(4-a_0\), and its raw image has dimension at most \(a_0\).
This contradicts \(\dim F_6^-=5\). Thus the proper seeded image of
\(\mathcal K_0\) has rank four, and \(a_0\le2\). In particular,
the \(a_0=3\) alternative cannot hide any vector beyond the crop:
its raw-zero kernel would be exactly the three genuine lifts
for \(W\), hence injective on the four seeds.

For the exact check, the signed \(3\times3\) minors of the four
rows \([q(x),xq(x),T_rq(x)]\) form an annihilator \(\ell\).
Their nonzero product over the 120 roles is 2183 (without
cofactor signs, whose total product is one). The three rows
\(\ell,\ell X,\ell T_r\) on the four anchored coordinates have
rank three: the four ordered minor products over the 30 roles
are \([20560,59973,12061,48126]\) at \(100279\). Since \(q\)
satisfies their three equations and is nonzero, this proves (*).
The [same exterior replay](dirk14-external-clock-replay.py) mode
`--exterior-reverse-rank` checks these 30 ordered proper roles.
Use the monic split-root lift of §13: no sampled exterior value or
reduction of \(\xi\) is needed.


**The forward late cut.** In forward notation let \(a,b\) be the
first two proper live clocks at \(i_a,i_b\).
Let \(J_b\) be the \(n=15-i_b\) dead positions strictly after
\(i_b\), and \(k=\operatorname{rank}(\mathcal K|_{J_b})\le2\).
The exact seam and the nonzero seventh at \(i_b\) give
\[
 \mathcal K^\perp
   =E_6^+\oplus\mathbb R e_{20}\oplus\mathbb R e_{i_b}.
\]
For \(v\in E_6^+\) supported at or after \(i_b\), pairing with
the raw-zero \(\mathcal K_0\) makes \(v\) zero at all four
proper live positions after \(i_b\). Conversely a \(J_b\)-supported
annihilator of \(\mathcal K\) lifts uniquely by the two axes to
such a \(v\). Its scalar model is a multiple of
\(X(X-a)P_{S_+}(X)\), where \(S_+\) is the four proper forward
clocks other than \(a,b\): it has zero reads at \(0,a,S_+\),
and forward live reads reveal the scalar model. Causality gives
\(Av(a)=0\), so \(Jp(a)=0\) on its model, impossible for a
nonzero such multiple: \(J(X(X-a)P_{S_+})(a)=-J^2(XP_{S_+})(a)\ne0\)
by the above \(I(r)\) guard on the reflected ordered proper tuple.
Consequently all the lifts are pure, supported on \(J_b\) alone:
\[
 \dim(F_6^+\cap\mathbb R^{J_b})=n-k,\qquad
 \dim(F_6^+|_{\le i_b})=5-n+k.
\]

**No plateau on the paid forward crop.** The same-clock quotient
argument in [the early word gains](DIRK-EARLY-GAINS.md#what-a-single-gain-would-imply)
applies to a true leading crop. If its \(F_j,F_{j+1}\) reads
are the same space \(W\), it is invariant under both advances.
Use a same-clock echelon basis of \(W\) pivoted at the earliest
rows. Subtract the pivot contributions and drop those rows:
the quotient map \(R\) is causal, \(RC=\widehat C R\) and
\(\ker R=W\). Zero insertion \(S\) has \(RS=I\). The quotient has the
lower-triangular primitive \(RAS\), and \(RA=(RAS)R\).
For \(j\ge3\) the quotient has all three primitive identities
through input \(X^2\) because \(\Delta 1,\Delta X,\Delta X^2\)
are in \(W\). If \(\beta W=0\) but \(\beta Cg\ne0\), then
\(RCg\ne0\); at the first nonzero clock with nonzero quotient
seed, the degree-one and degree-two identities force the
diagonal both \(c/2\) and \(c/3\). Thus this plateau is impossible.

On the crop through \(i_b\), the actual \(\beta=e_{i_a}^{\mathsf T}A\)
kills \(F_6^+\) by live seventh cleanliness, and
\(\beta C\mathbf 1=a^2/2\ne0\). The first two original nonzero
clocks \(u,v\) are distinct, at physical two and three. If the
cubic at \(v\) is nonzero, \(d^+,Cd^+\) already give rank two
in the fourth; otherwise \(A_{32}\ne0\) by the degree-one moment
and the cubic, so \(Ad^+\) gives the second direction.
Two strict advances therefore give cropped sixth rank at least
four. With \(k\le2\) the late rank identity excludes \(n\ge4\).
If \(i_b\le12\) we must have \(n=3,k=2\) and a nonzero
one-dimensional forward sixth supported on \(J_b\).

**The same line at grades six and seven.** The true reverse
cubic has some nonzero raw read in \(J_b\): otherwise the aligned
trace of §17.5, with the paid \(\mathfrak w d,\mathfrak w Yd\)
and \(\beta d,\beta Yd\), kills the entire proper cubic profile,
contrary to its first seeded proper read. If \(F_6^-\) had raw
rank one, that image would be the cubic line, at one clock by
\(Yd\). Clear the later active raw cubes by causal same-clock
subtraction, transporting the true word spaces and keeping
the raw seeds zero. At the earliest resulting sixth-clean raw,
scalar moments through five kill all prior seeded taps on
\(0,S\), and \(Nd\) kills the only possible earlier active
raw tap. Its own diagonal contributes neither seed nor cubic,
so it has no word read, contradicting full \(E_{11}^-\).
Therefore \(F_6^-\) has raw rank exactly two.

By \(E_7^+=(F_6^-)^\perp\) and the dead-support purity of §1,
the forward seventh supported on \(J_b\) also has dimension
\(3-2=1\). It is the same late line as the sixth. Both \(A,C\)
advance the sixth to seventh, preserve the cut by causality,
and the seventh vanishes on live rows. This nonzero line is
therefore invariant under both advances and is annihilated by
the output weights. It annihilates every reflected word on the
output-weight seed, contrary to full \(E_{11}^-\). This finishes the
\(i_b\le12\) exclusion with no new arithmetic.

The intermediate [zero-pool-only proof](https://github.com/dzhang314/RKResearch/blob/f3bfc62b877c1e86a14fb022c2bc1bcd979e3e99/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#178-the-remaining-reverse-cubic-pools-are-zero)
remains pinned.


## 18. Six shared proper labels without a dead zero

In real ordinary width-twenty DIRK14, assume twelve dead weights,
a live literal origin, and exactly six dead numerical labels,
all six proper Lobatto clocks. Neither endpoint has a dead copy.
This is not the [six-shared chart with a dead zero](DIRK14-SIX-SHARED-THREE-EXTRAS.md)
or a chart with an exterior label. **The first proper weighted
row is at least thirteen (§18.58).** At physical eight the only local
candidate has an earlier copy of \(a\) at physical seven,
both diagonals zero, and an ordinary local order-seven
tableau with \(D(1),D(2)\). Exact real examples realize
that local bank (§18.2), but do not extend: the true
later sixth/seventh shapes and two silent receivers
exclude it (§18.4). At physical nine the current clock needs an earlier
copy and the actual adjoint defect has zero scalar pools (§18.5).
The nonzero diagonal is impossible (§18.8), and the remaining
zero-diagonal cases fail in §18.9. If the first proper live row
is physical ten, it needs an earlier copy of its clock (§18.10);
§18.11 excludes three specified nonzero-pool cases, not the whole
physical-ten inventory. This does not resolve unrestricted width twenty.

The complete censuses for physical ten, eleven and twelve are
§§18.31, 18.56 and 18.58, respectively.

### 18.1. The actual current-clock repeat

The live scalar rule is pinned. Put \(S\) for its six
proper labels, \(D=S\setminus\{a\}\), \(P=P_S\),
\(P_D=\prod_D(X-x)\), and \(H=XP\). Since the live
row at \(a\) has true \(F_7^+\) zero there, its actual pooled
scalar taps on \(T=\{0\}\cup S\) are
\(\omega_x=JL_x(a)\) for the degree-six cardinals. All proper
weights are nonzero, so all six proper labels occur through
\(a\). Thus \(i_a\ge7\), and through physical eight there
can be only one repeat. The true
\(\mathfrak w=\beta A-\beta(aI-C)\) has scalar pools
\(\kappa/H'(x)\) by six moments and kills pures through five.
When the current \(a\) is unique, its diagonal is the
nonzero \(\omega_a\) and \(\kappa=\omega_a^2 H'(a)\).
At physical seven the singleton cubic cofactor and
unmasked definite \(x(x-a)\) Gram of §17.2 exclude it.
At eight a repeat \(\tau\in D\) is also impossible by
the same §17.2 masked determinant
\((5(\tau/a)^2-5\tau/a+1)/3600\) (all proper ratios reduce
to 1 over \(5\)) and the zero-cubic-pool aligned fourth
argument. No exterior-clock assumption is used in those
local tests.

Suppose instead \(a\) occurs at an earlier \(j<8\).
The actual diagonal \(\delta=A_{88}\) satisfies
\(\beta_j+\delta=\omega_a\), and
\(\mathfrak w_8=\delta^2\), not necessarily the whole pool.
The literal and current cubic reads vanish; the
four true \(\beta C^k d\) moments of \(d=\Delta X^2\)
give pools \(M(x)/P'(x)\) on \(S\), with \(M=A_0+A_1X\).

* If \(\kappa\ne0\), the true \(\mathfrak w(C-a)C^j d\)
  for \(j=0,1\) give
  \(\sum_D x^j M(x)/[\omega_x H'(x)P_D'(x)]=0\).
  The two-by-two determinant is nonzero in all six actual
  receiver roles. Then \(M=0\), and the first proper
  cube is the only axis, at the earlier \(a\).
  Its raw \(\beta,\mathfrak w\) taps are both zero.
  The full aligned fourth Gram on \(D\) of §17.2 kills
  all singleton fourth reads. At the first other
  proper \(v\) (physical three), \(Ad=0\) kills
  the sole nonzero-clock predecessor tap, forcing
  \(d_v=v^3/6\ne0\), impossible.
* If \(\kappa=0,\delta\ne0\), the only raw
  \(\mathfrak w\) reads are at the paired \(a\), with
  earlier read \(-\delta^2\). The earlier cube must
  vanish, so \(M(a)=0\). The actual rooted square
  \(\beta d^2=0\) would now give
  \(\sum_D1/(\omega_xP_D'(x)^2)=0\), excluded by the
  six exact square guards.

Hence \(\delta=\kappa=0\), and the actual row
\(\mathfrak w\) is zero. The true forward seventh
cleanliness and zero current diagonal give local ordinary
order seven on the first seven rows with output \(\beta\),
and \(\mathfrak w=0\) gives its \(D(1)\).
The last nonzero local weight at a clock \(c_i\ne a\)
would have reverse quadratic read
\((a-c_i)^2\beta_i/2\ne0\) by the actual last diagonal.
More generally a nonzero reverse quadratic anywhere
pairs against local \(E_4^+\), giving \(\dim E_4^+\le6\).
But \(d,Cd\) are independent (the affine cubic cofactor
has at most one root). The five scalar dimensions
intersect the fourth pures in at most the line
\[
                p_*(x)=x(35x^3-60ax^2+30a^2x-4a^3)
\]
by the literal origin and the three actual scalar
moments. The rank cap would force
\(p_*\in\operatorname{span}(d,Cd)=F_4\).
Thus the quadratic interpolating
\(R(x)=\omega_xP'(x)p_*(x)\) on \(S\) must be an affine
multiple of \(M\); its degree bound follows from those
same cofactor moments. The resulting homogeneous
equation \(R_2A_0^2-R_1A_0A_1+R_0A_1^2=0\) has
nonzero resultant with the actual square
\(\sum_S M(x)^2/[\omega_xP'(x)^2]=0\) in every role.
Therefore the actual local reverse quadratic is zero.
The last local row is at \(a\) with diagonal zero
by \(D(1),D(2)\) and the nonzero proper weights.
Also \(M(a)\ne0\) by the exact masked square, so the
same-clock cubic contrast at rows seven and eight is nonzero.

### 18.2. An exact isolated order-seven construction

This construction satisfies the local residual only;
it does not give a width-twenty tableau. Let \(a\)
be the second-largest proper node. Order the local clocks
as zero, the other five proper nodes in increasing
order, then \(a\), and use output \(\beta_x=\omega_x\).
The square form in \(A_0,A_1\) has determinant strictly
between \(-211000000000\) and \(-210000000000\) by rational
root intervals. Choose a real null line that does not
vanish at \(u=c_2\), and scale \(M\) so
\(d_u=M(u)/[\omega_uP'(u)]=u^3/6\). Set \(d(0)=0\)
and use the same cofactor on every proper node.
This is an exact prescription in the ordered real roots
and one quadratic root.

With first row zero and last diagonal zero, solve
\(A\mathbf1=c,\ Ac=c^2/2,\ Ac^2=c^3/3+d\)
rowwise on the first three available columns (on row
two the anchored \(d_u\) makes the third equality hold).
Now correct the last two rows on the first six columns
so \(\beta A=\beta(a-C)\) and
\(\beta CA=\beta(a^2-C^2)/2\). The two residual rows
kill \(1,c,c^2\) by quadrature and the \(d\)-moments,
and vanish in column seven. Distinct last clocks
and nonzero weights give a two-by-two solve that
preserves the three forward row moments.

A rank-one move on rows \(4,6,7\), columns \(1{:}4\),
sets \(\beta C^2 A c^3=a^7/28\). Choose its column to
kill \(\beta,\beta C\) and have \(\beta C^2\) read one;
choose its row to kill \(1,c,c^2\) and have \(c^3\)
read one. These are 3-node and 4-node cofactors.
This is the only remaining single-\(A\) moment
\(\beta C^j A c^k\), \(j+k\le5\): use \(D(2)\) when
\(j\le1\), and \(C(2)\) and the paid \(d\)-moments
when \(k\le2\). Another rank-one move, on the last
three rows and first five columns, sets
\(\beta C^2 A d=0\). Use the same weighted-column
conditions and the 5-node row cofactor killing
\(1,c,c^2,c^3\). Its read on \(d\) is nonzero:
\(\sum_{x\in U}M(x)/[\omega_xP'(x)xP_U'(x)]\)
for the four proper clocks \(U\) in its support
has no common projective root with \(\beta d^2=0\)
by the 30-role guard. Both moves preserve
triangularity and the last zero diagonal.

For ordinary order seven, expand each rooted stage profile
around its scalar polynomial. With exact \(C(2)\)
every pure insertion has grade at least three.
Two insertions can only give \(d^2\) at grade six.
For a single insertion, shift each outer
\(A\) preceded by at most one \(C\) through the
two \(D(2)\) rows. If an \(A\) remains, the grade
limit leaves only \(\beta C^2 A d\); otherwise
the corresponding one-\(A\) moment kills the insertion.
Together with \(\beta d^2=0\), this proves every rooted
condition through seven. The scalar hull \(XP_S\) has
nonzero integral to \(a\), since \(J(XP_S)(a)=-J^2Q(a)\)
for \(Q=X P_D\), checked below. Thus the order is exactly
seven. Appending its output as the eighth zero-diagonal
row gives full leading \(E_6\) rank eight (seven scalar
powers and the cubic contrast). The construction only shows
that the current local bank is not itself an obstruction.

### 18.3. A real global two-row cut

Use the actual \(P_0=1{:}19\) and
[the strict eighth-grade rank notation](DIRK14-STRICT-EIGHTH-RANK.md).
Then \(Z=M_5\oplus w\mathcal P_4(C)\oplus\mathbb R e_1
\subset\operatorname{Ann}F_8^{P_0}\).
The actual \(e_8,\beta\) annihilate
\(L=CA-AC-A^2\): \(e_8^{\mathsf T}L=0\) by local
\(D(1)\), and \(\beta L=0\) by both local adjoint
identities, which extend by support and triangularity.

They are independent modulo \(Z\). The true seventh
\(\Delta Q\), \(Q=X P_D\), has strict-prefix read
\(-JQ(C)\mathbf1\), since its sole old marked input
is at the last explicit row. Hence
\(\beta\Delta Q=-\sum_S\omega_xJQ(x)=-8J^2Q(a)/7\ne0\),
using the scalar rule after subtracting \((X-a)Q/7\).
Both \(Z\) and the live \(e_8\) kill this pure.
Also \(X\) times the degree-five monic Jacobi polynomial
for \(x(1-x)\,dx\) is killed by \(Z\) and has nonzero
\(e_8\) read. Thus the actual
\(\operatorname{Ann}(LE_6^{P_0})/Z\) has rank at least two:
\[
                         r_8-r_6+\nu_6\ge8 .
\]
This is a necessary global restriction, not a contradiction.

The [shared-helper exact replay](dirk14-six-proper-current-repeat-replay.py)
checks counts \([6,6,6,6,6,6,30]\) with products
\([33,104,397,570,1028,939,244]\) at \(1237\) and
\([21935,65546,98588,71068,38212,10991,56018]\) at \(100279\)
in proof order: cardinal, masked cubic determinant,
masked square, Jacobi factor/square resultant,
global Jacobi read, \(J^2Q(a)\), and local final cofactor.
These use the existing monic ordered-root split-place
lift; rational intervals only certify the local sign.


### 18.4. The actual later silent receivers eliminate physical eight

Retain the hypothetical repeat of §18.1, with the old seven
rows \(0,S\) once each. The old proper cubes are
\(d_x=M(x)/(\omega_x P'(x))\), with \(M=A_0+A_1X\), and
\(\mathcal Q(M)=\sum_S M(x)^2/(\omega_x P'(x)^2)=0\) by
the true rooted square at \(a\). Its two-by-two Gram
\(G\) is nonsingular. All six old \(d_x\ne0\): if
\(M(y)=0\), the same masked square of §18.1 on
\(S\setminus\{y\}\) would vanish, disallowed for every
ordered \(a,y\). Here “old” always means the measured
cube on the first occurrence in the first seven rows,
without assuming equality at any later copy.

The genuine \(d^2\) and \(d\mathcal P_3(C)\) are
independent already on the old rows: otherwise the
old values \(d_x\) would interpolate in degree three,
and their two cofactor moments give
\(G(A_0,A_1)^{\mathsf T}=0\).
Tight \(f_6^+=5\) therefore gives exactly those
five as the actual sixth basis. **Every cubic-zero
stage is sixth-clean**, including a dead stage.

The fifth is not \(d\mathcal P_2(C)\). In that case the
true clock advance, and independence through \(C^3d\)
on the old rows, force \(F_4=d\mathcal P_1(C)\).
Set \(z_i=M(i)/(\omega_iP'(i))\), and at the first
three actual proper rows \(u,v,w\) use
\(d_i=(u^3/6)z_i/z_u\). The affine ratios
\(E=(\Delta X^3)/d,\ Z=Ad/d\) have
\(E(u)=3u/2,\ Z(u)=u/2\). The true \(v\) taps
on \(u,v\) follow from moments one and two,
the \(w\) taps on \(u,v,w\) from moments one, two
and three (third right side \(w^4/4+E(w)d_w\)).
Both solves include their current diagonal.
The resulting \(Ad(w)-Z(w)d_w\), multiplied by
\(z_u^2z_v\), is a homogeneous cubic: the \(v\)
taps times \(z_u\) are linear, the ratios \(E(v)\)
and \(Z(v)\) have denominators \(z_v,z_uz_v\),
and the \(w\) taps times \(z_uz_v\) are quadratic.
Its resultant with \(\mathcal Q\) is nonzero
in all 360 roles. Thus the fifth is noncyclic
(and \(f_5=4\) by strict growth into the sixth).

A proper clock is *varying* if it has two distinct
nonzero cubes. There is at most one. In fact, for
\(f\in F_5\) write \(f=p(C)d+\alpha d^2\) and
\(Cf=q(C)d+\gamma d^2\) in the actual sixth basis.
At a varying \(x\), compare the two divided reads
to get \(\gamma=x\alpha\). Two such clocks force
\(\alpha=\gamma=0\), and \(q=Xp\) on six old nodes
forces \(\deg p\le2\), contradicting the noncyclic
fifth. If there is one varying clock, the seven
directions \(d\mathcal P_4,d^2,Cd^2\) are independent:
a relation on the old rows, after dividing by
\(d\), has shape \(p_4(x)+(A'+B'x)d_x=0\).
Its top cofactor gives
\((A',B')\cdot G(A_0,A_1)^{\mathsf T}=0\).
Since \(\mathcal Q=0\) and \(G\) is nonsingular,
\((A',B')\) is proportional to \((A_0,A_1)\).
A nontrivial global relation would therefore
force every nonzero cube at each proper clock
to equal its old cube (all \(M(x)\ne0\)), contrary
to variation. So under variation all seven true
seventh pures have factor \(d\): every cubic-zero
stage is then seventh-clean.

Take the first silent (cubic-zero) proper row
of clock \(x\ne a\), which exists by the next
proper live. Its only earlier proper silent clock
is \(a\). In the varying case choose a cubic
mask \(q_3\) with three proper roots containing
\(a,x\) and the sole varying clock, padding if
needed. The true seventh \(A(q_3(C)d)\) vanishes
there; the scalar degree-six rule at this
seventh-clean row then gives
\(\sum_S\omega_z(x)q_3(z)d_z=0\), where
\(\omega_z(x)=JL_z(x)\). Indeed every unmasked
available cube equals its old value. The
linear-versus-\(\mathcal Q\) resultant is nonzero
for all 120 masks with \(a\ne x\).
Hence **there is no variation: every actual cube
is zero or its old value at that clock**.

In the no-variation case, the actual seventh space already
contains six independent directions in
\(d\mathcal P_4(C)+d^2\mathcal P_1(C)\). Indeed, after dividing
the old reads by their nonzero cubes, the top divided
difference kills \(\mathcal P_4\) and reads the two entries of
\(G(A_0,A_1)^{\mathsf T}\) on \(d,Xd\); at least one is nonzero.
All these directions vanish at every silent row. Thus the
seventh trace on any set of silent rows has rank at most one.

Let \(b\) be the next proper live row. Stop there, or at the
first earlier row giving a third distinct proper silent clock.
The proper silent labels through the cut are then distinct
\(x_1,\ldots,x_n\), including \(a\), with \(n=2\) or \(3\).
If \(n=2\), use the two actual live rows \(a,b\) for the trace:
both have zero seventh read. If \(n=3\), take one silent row
at each label (at \(a\) use the live row).

Put \(H_*=X\prod_i(X-x_i)\). Among the \(n\)-dimensional
space \(H_*\mathcal P_{n-1}\), requiring the six old scalar
reads of \(p\) to lie in the old image of \(F_6^+\) imposes at
most one linear condition, since that image has rank five.
For each such \(p\), choose its actual sixth preimage \(v\).
It matches \(p(C)\) on the **whole physical prefix**: on an
active proper row its read is the old read at that clock
by no variation and the sixth basis, and on every silent
row both reads are zero. The literal origin is included
and the literal unit is later. The marked input therefore
matches even at current diagonals. Since \(\deg p\le 2n\le6\),
the genuine seventh \(Av-\Delta p\) reads \(Jp\) there.

The map \(q\mapsto ((J(H_*q))(x_i))_i\) on
\(\mathcal P_{n-1}\) is injective. If all its reads vanish,
sort the distinct real points \(0,x_1,\ldots,x_n\). The integral
of \(H_*q\) on each successive interval is zero, and \(H_*\)
has a strict fixed sign inside that interval. Every interval
therefore contains a root of a nonzero \(q\), impossible in
degree at most \(n-1\). Thus the compensated primitives give
at least \(n-1\) independent seventh reads on the chosen rows.
This contradicts the rank-zero live trace for \(n=2\) or the
rank-one bound for \(n=3\).

The [same replay](dirk14-six-proper-current-repeat-replay.py)
checks \([36,360,120]\) roles (old cubes, cyclic fifth, and
variation mask), with products \([991,817,1180]\) at \(1237\)
and \([80934,71825,30793]\) at \(100279\), using the same
monic split-role lift. The former first-silent and quartic
checks remain pinned in the
[earlier proof](https://github.com/dzhang314/RKResearch/blob/8121382a33a9b6c027d6c0af9a5a89098f2f86ff/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#184-the-actual-later-silent-receivers-eliminate-physical-eight)
and its
[five-group replay](https://github.com/dzhang314/RKResearch/blob/8121382a33a9b6c027d6c0af9a5a89098f2f86ff/ai-generated/research/dirk14-six-proper-current-repeat-replay.py).
This excludes only physical eight in this six-proper chart,
not physical nine or unrestricted DIRK14. The isolated local
witness of §18.2 remains valid.

### 18.5. A physical-nine receiver has zero adjoint pool

Under the exact six-proper mask above, let the first proper live row be
physical nine. Its clock \(a\) has an earlier copy and its true adjoint
defect has zero scalar pools. With zero actual diagonal the whole defect
row vanishes and the old doubled fibre has unequal cubic reads. These
are necessary conditions, not a physical-nine exclusion.

Let \(S\) be the six proper roots and \(D=S\setminus\{a\}\), \(P=P_S\), \(H=XP\). Write \(Jp(x)=\int_0^x p\), \(d=\Delta X^2=A C^2\mathbf1-C^3\mathbf1/3\), and
\[
 \beta=e_9^{\mathsf T}A,\qquad
 \mathfrak w=\beta A-\beta(aI-C),\qquad
 \omega_x=JL_x(a)
\]
with degree-six cardinals on \(0,S\). All proper \(\omega_x\) are nonzero. Write the seeded scalar pools of \(\mathfrak w\) as \(\kappa/H'(x)\). At the actual current coordinate \(\mathfrak w_9=\delta^2\), which is not automatically the entire \(a\)-pool. The live literal origin forces the genuine forward \(F_7\) to be dead, so the receiver pays actual scalar degrees \(0{:}6\), true word pures through six, and the genuine rooted grade-six \(d^2\). The actual \(\mathfrak w\) annihilates \(F_5\). Tight global \(f_6=5\) bounds every genuine prefix image. The first two original proper rows are physical two and three, at distinct clocks, with the first cubic \(c_2^3/6\ne0\).

**Unique current.**

Every proper label occurs through the receiver by its nonzero scalar pool. If \(a\) is unique, its diagonal is \(\omega_a\), so \(\kappa=\omega_a^2H'(a)\ne0\). Before it the literal zero and five proper clocks \(D\) have exactly two extra physical copies. The signed two-label mask and the [historical physical-nine proofs](https://github.com/dzhang314/RKResearch/blob/15a63fef1ad4c140f261b94ae91cd4ae31a80d6e/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#162-two-doubled-clocks-with-nonzero-cubic-reads) apply verbatim: seeded clocks, local grades, both genuine rows, proper ordered-root roles, the cubic square before any shear, and the leading two distinct proper seeds are identical. The proof of those three inventories does not use reflected nonzero pools, nor does it need the clock \(a\) to be unshared globally. Thus physical nine with unique current is impossible.

The only other distributions are a triple at \(a\), or a double at \(a\) and a double at some \(t\in D\). All literal/current pure reads vanish. The four true \(\beta C^j d=0\), \(j\le3\), give cubic pools \(M(x)/P'(x)\) at the six proper clocks, with \(M\) affine. With \(\kappa\ne0\), the current triple gives \(M=0\) by the two \(\mathfrak w(C-a)C^j d=0\), \(j=0,1\), on the five singleton labels. This is precisely the two-by-two current-repeat determinant already checked in §18.1, using no taps in the tripled fibre.

**Nonzero adjoint pool, zero cubic pools.**

In the split double case the actual \(\mathfrak w d,\mathfrak w Cd\) separate the two repeated fibres. If \(M=0\), both raw rows annihilate each active fibre's true cubic vector. The old \(a\)-coordinate, if cubic-active, is therefore ignored by both rows since the current cubic is zero. An active \(t\)-pair has proportional rows because both kill its nonzero two-vector and its \(\beta\)-pool is nonzero. If \(t\) is the sole active clock, the genuine rooted \(\beta d^2=0\) before any shear makes exactly the first \(t\) cube nonzero; two distinct nonzero cubes would force both \(\beta\)-taps zero, and equal nonzero cubes would contradict the nonzero pool \(\omega_t\). The first proper row is then that head and the clean \(t\)-copy is the measurement. If both clocks are active, causally concentrate \(t\)'s cubic and carry its nonzero measurement seed, as in historical §16.2.

If \(a\) is active and \(t\)'s two rows are proportional (including both-active), the actual aligned fourth Gram of §16.2 is available on \(D\), with both raw \(a\) reads ignored (the actual live current read is zero). The second distinct proper row must then be the \(t\)-head, with nonzero fourth read by the true length-two hull. If \(t\) is cubic-silent, its fourth trace is a line in the common kernel of both nonzero proportional rows. The causal fourth shear there gives one true fourth axis at the \(t\)-head after subtracting the \(a\)-cube. If \(t\) is cubic-active the axes come directly from \(d,Cd\). In either case the two true axes at \(a,t\) cost at most grade four and are ignored by both raw rows. The first three clean proper measurements use the actual hull of zero and their three distinct clocks, matching the two head inputs by these axes. The shared 60-role fifth determinant of §16.2 excludes them.

If \(a\) is active and \(t\) cubic-silent with independent raw rows, use historical §16.4, explicitly substituting the dirty head \(u=a\). Masking \(t\) ignores the two raw \(t\)-reads and the head is already ignored by both rows. The same fourth trace \(V_t=x(x-a)G_t\), fifth-rank cap and true fifth prefix \(\operatorname{span}(d,e,Ce)\) follow, with \(e=\Delta X^3\). The nonzero \(t\)-pair determinant gives precisely the invisible kernel \(\mathbb R d\). If \(v=t\) and its mate is before \(w\), its two equal fourth reads give the same prohibited aligned fourth as in the provider. There is no earlier clean copy at \(u\) (the actual current at that clock is the receiver), so the provider's other chronology is the only one left: the real degree-three row at \(w\) forces \(t\in\{v,w\}\), and the first fourth distinct clock \(y\) uses the provider's late-copy equation. Its actual scalar labels are \(0,a,v,w,y\); its unique \(a\)-tap is the true head tap \(\rho e_y\). The same denominator-cleared equation with \(u=a\) passes all 720 ordered roles, residual/trace products \(597,640\) at 1237. No formula in this chronology divides by \(u-a\) or uses a measurement at \(u\).

The remaining two cases (the current triple and the split double with sole activity at \(t\)) have a common proof. In the strict prefix there are five unit-seeded proper measurements on \(D\), one dirty third axis, and one off-measurement spare at \(a\). The dirty axis is at \(a\) in the triple, or at the first \(t\) in the split. Clear the other cubic, if necessary, by an actual causal same-clock shear at the triple \(a\); the spare seed can be arbitrary, including zero. In both cases the dirty axis is genuinely third, the old \(a\)-spare is erased by \(C-a\), and on \(D\) the measured rows remain \(\omega_x,\kappa/H'(x)\). A masked fourth thus has geometry
\[
 z_x=x(AQ_2(x)+BQ_3(x)),\qquad
 Q_2=5X^2-5aX+a^2,\quad Q_3=14X^3-21aX^2+9a^2X-a^3 .
\]
Indeed \(\mathfrak w(C-a)\) removes the top coefficient of \(z/x\), and \(\beta(C-a),\beta C(C-a)\) give its two orthogonalities for the genuine signed density \(s(s-a)\,ds\) to \(a\). The true real degree-four weighted quadrature comes from the degree-six scalar bank. Each nonzero fourth geometry direction has at least three supports, by those two \(\beta\) tests with all coefficients nonzero.

The fifth geometry \(W\) has dimension at most two. Otherwise it lies in the hyperplane with all-nonzero normal \(((x-a)\omega_x)_{x\in D}\). The genuine sixth has the invisible cubic direction, hence geometric rank at most four. A nonzero invariant subspace of distinct-coordinate multiplication by \(X\) contains a coordinate axis, forbidden by this hyperplane. Consequently \(\dim W=3,\dim(W+XW)=4\), and the sixth invisible kernel is precisely \(\mathbb R d\). The one-growth staircase gives nonzero \(\psi\) with \(\psi,X\psi,X^2\psi\in W\): each successive domain condition costs at most one dimension, and their dependence would make an invariant subspace. Lift these reads by actual fifths. The two clock-advance differences lie in the sixth invisible kernel, and that kernel is a clock eigenline on the prefix. Thus all three shifts of a single lift have true fifth-prefix lifts. Apply \(\mathfrak w\) to the first two \((C-a)\) differences of neighboring true fifth lifts, and \(\beta(C-a)\) to all three shifts. They make the interpolant of \(\psi/x\) degree at most two and orthogonal to degrees \(0,1,2\) for \(s(s-a)\,ds\), contradicting the definite integral of its square. These are true fifth shifts, not payment of an arbitrary higher-grade test.

Therefore fourth geometry is at most a line: if it were the displayed two-dimensional shape, its shifts through fifth would contain four independent columns from \(Q_2,Q_3,XQ_2,XQ_3\) on five distinct labels. It is nonzero: if all fourth measurements were clean, at the first one the true \(Ad=0\) kills the one dirty tap; the remaining possible seeded labels are only \(0,a,\) current, whose degree-three hull gives a nonzero actual short integral. Thus for a true fourth geometry generator \(z\), fifth geometry is exactly \(\langle z,Cz\rangle\).

If the fifth invisible kernel is just \(d\), the actual fourth/fifth prefixes are \(\langle d,Z\rangle,\langle d,Z,CZ\rangle\), \(Z=Ad/d_u\). At the actual second proper \(v\), \(Z\ne0\) by the true degree-two cardinal, so it is not proportional to \(d\); this remains true if \(v\) is the off-measurement spare. All hypotheses of the typed 1260-role transfer at the end of §16.10 now hold: the first two physical proper seeds are genuine and distinct, the only dirty input is \(u\), actual repeated nonaxis seeds include possible \(u=a\), and a zero-seed spare contributes neither scalar input nor an erased dirty tap. The typed argument requires only these two small actual pure flags and the real distinct seeded short clocks, not the former inventory.

If the fifth invisible kernel is two-dimensional, the two actual hidden axes both have fifth lifts. Sixth geometry is exactly \(z\mathcal P_2\), by tight \(f_6=5\) and at least three supports. Put \(q=X(AQ_2+BQ_3)\). Lift the scalar marks \(q(C)g\), \(Cq(C)g\) on the **strict** prefix by their fifth geometry lifts and compensate both hidden coordinates using those genuine fifth axes. Literal zero matches automatically; no equality with the receiver's current marked input is needed. Their true primitive corrections provide \(Jq,J(Xq)\) in sixth geometry. On any four measured clocks \(B_0\subset D\), the corresponding determinants with \(z,Xz,X^2z\) must vanish. In homogeneous \((A,B)\) these are the two quartics
\[
 \sum_{x\in B_0}\frac{J(X^j q)(x)}{P'_{B_0}(x)}
                    \prod_{y\in B_0\setminus\{x\}}q(y),\qquad j=0,1 .
\]
These determinant equations do not divide by any \(q(x)\). Their homogeneous Sylvester determinants are nonzero in all 30 roles (product 1007 at 1237).

**Nonzero adjoint and cubic pools.**

Only the split double remains. Write \(B_0=S\setminus\{a,t\}\), \(U_x=\omega_xH'(x)\). The paid \(\mathfrak w(C-a)(C-t)d=0\) gives
\[
 L_0M_0+L_1M_1=0,\qquad L_j=\sum_{x\in B_0}\frac{x^j}{U_xP'_{B_0}(x)} .
\]
Fix \(M=L_1-L_0 X\) and a nonzero physical scale \(\eta\). The true \(\mathfrak w C^j d\) moments \(j\le2\) give pools \(\kappa\eta R_2/P'\), where \(R_2\) has degree at most two and interpolates \(M(x)/U_x\) on \(B_0\). The 30-role products for \(L_0\), all \(M(x)\), the lead of \(R_2\), and \(\operatorname{Res}(M,R_2)\) are \([404,712,915,615]\), all nonzero. In particular the true \(\mathfrak w C^3d\ne0\), so \(C^3d\) has no fifth prefix lift. Also the actual \(t\)-cubes differ: equality would align the two pools on \(d\) at \(t\); then the two tests masking just \(a\) would give the nonzero two-by-two determinant of §18.1 against \(M\).

If an additional fifth prefix \(z\) exists outside \(d\mathcal P_2\), it lies outside \(d\mathcal P_3\), since \(C^3d\) has no fifth lift. Thus \(F_6\) on the prefix is spanned by \(d\mathcal P_3,z\), and \((C-\nu)z=q_3(C)d\). The true \(\beta\) and \(\mathfrak w\) pools of \(z\) have numerators of degrees at most three and four, respectively. Multiplying by \(X-\nu\) gives the polynomial identities with right sides \(\eta M q_3,\kappa\eta R_2 q_3\) (both sides have degree at most five and agree on all six labels). The coprimality forces \(q_3(\nu)=0\). Subtract the resulting quadratic multiple of \(d\) to obtain a nonzero actual fifth eigenvector. Only \(t\) can support it: the literal/current coordinates are pure-zero, each singleton has nonzero \(\beta\), and the single old \(a\)-coordinate has nonzero \(\beta\) because \(M(a)\ne0\). Both raw rows then kill this eigenvector on the two \(t\)-coordinates, hence align there, again restoring the impossible two-by-two mask. The actual fifth is therefore \(d\mathcal P_2\) on the prefix, and fourth is \(d\mathcal P_1\) by clock advancement on six active labels.

Put \(D_x=M(x)/(\omega_xP'(x))\) on \(B_0\); the true singleton cubes are \(\eta D_x\). The quadratic mask above means that \(D_x/x\) interpolates by a quadratic \(q_2\) on those four labels. For \(p=X(X-a)(X-t)q_2\) we have the true fifth input \(\eta p(C)\mathbf1=(C-a)(C-t)d\) on all nine coordinates, including origin/current and both repeated blocks. Consequently \(Jp(C)\mathbf1\) is a true sixth prefix by advancing and subtracting \(\Delta p\). In particular \(Jp(a)=0\). The exact \(j_t=Jp(t)\ne0\) makes this scalar column independent of \(d\mathcal P_3\) on the actual unequal pair. The genuine **rooted** square \(d^2\in F_6\) now gives, after dividing by the common scale squared,
\[
 (d_i/\eta)^2=q_3(c_i)(d_i/\eta)+\theta Jp(c_i)
\]
for a possibly different cubic \(q_3\). Interpolate \(Q,R\) of degree at most three on \(B_0\) from \(D_x,Jp(x)/D_x\); then \(q_3=Q-\theta R\). The old \(a\)-cube divided by \(\eta\) is \(Q(a)-\theta R(a)\) (its cube is nonzero and \(Jp(a)=0\)). The two distinct \(t\)-cubes divided by \(\eta\) are roots of \(T^2-(Q(t)-\theta R(t))T-\theta j_t\). For the first such cube \(T\),
\[
 D_0(T)=R(t)T-j_t\ne0,\qquad
 \theta=\frac{Q(t)T-T^2}{D_0(T)} .
\]
The no-zero denominator follows from \(j_t\ne0\) and \(Q(t)R(t)-j_t\ne0\). The exact products of \(j_t,R(t),R(a),Q(t)R(t)-j_t\) are \([739,905,987,1116]\). Thus one may take unscaled cube numerators
\[
 h_a=Q(a)D_0-R(a)(Q(t)T-T^2),\quad
 h_t=TD_0,\quad h_x=D_xD_0\quad(x\in B_0).
\]
Their degrees are respectively \(2,2,1\), with exact leading guards. No raw moment tap was divided at either repeated label.

The first four distinct proper sites in the strict prefix have no earlier physical repeat before the fourth. In fact the only possible such repeat is the second \(t\), and unequal cubes give a seeded fifth-clean site of clock \(t\) no later than that copy: take the earlier one if its cube is already zero, or use a causal same-clock shear of the later row. The carried seed is nonzero because the two original cubes are unequal. If the second copy preceded the fourth distinct clock, that clean site would have at most three distinct proper clocks and literal zero available, contradicting the nonzero integral of its degree-at-most-four short hull. The same hull excludes cubic zero at any of the first three distinct proper sites even without any shear. The primitive equations below are on the original rows.

Call the first four distinct proper labels \(u,v,w,x\). Their actual cubic values are \((u^3/6)h_i/h_u\). Compute the \(v\)-row taps on \(u,v\) from true moments of degrees one and two, and calibrate the affine ratios \(\Delta X^3/d,Ad/d\) at \(u,v\). The \(w\)-row uses moments one through three with this affine fourth, yielding the first real \(Ad\) residual. Calibrate the quadratic ratios \(\Delta X^4/d,ACd/d\) at \(u,v,w\). The \(x\)-row uses moments one through four with those actual ratios; its \(Ad,ACd\) residuals are the other two equations. Every current diagonal is included and \(d_x\) is never divided.

The replay clears the rows \(v,w,x\) by \(h_u,h_uh_v,h_uh_vh_w\), respectively, before the stipulated cubic factors in each residual. This gives a homogeneous degree-three first residual in the four \(h\)'s and degree-four last two. In the explicit formula graph (see the replay), the three residuals are divisible by \(D_0\) if \(a\in\{u,v,w\}\), by \(D_0^2\) if \(a=x\), and by \(D_0^3\) otherwise, **over the original coefficient field**: assign weight zero to \(h_a\), one to other \(h\)'s, and propagate minimum weight under addition and sum under multiplication. The individual lower bounds are respectively \((1,2,2),(3,2,2),(3,4,4)\). This uses no modular factor removal. After these divisions the three polynomials have gcd one at 1237 in all \([5400,1800,3600]\) ordered roles. To justify the lift even at infinity, the replay first guards that some raw residual attains the degree bound from the degrees \(2,2,1\) and the displayed formula graph (max at sums, sum at products). As \(D_0\) has unit leading coefficient, that quotient can therefore be made monic over the local ordered-root coefficient ring. Any characteristic-zero common solution would be integral over that ring, contradicting the coprime reduction (equivalently use the finite-free quotient of the selected monic polynomial). The leading-product/selector receipts after division are \([[307,1137],[75,64],[774,385]]\). This excludes the last \(\kappa\ne0\) case.

**Zero adjoint pool.**

Suppose \(\kappa=\delta=0\). Before the receiver there are six proper labels and exactly one old doubled clock. If the two old cubic reads on it agree, every old proper cubic is \(M(x)/(\omega_xP'(x))\). The true square is the binary form \(\mathcal Q=\sum_S M(x)^2/(\omega_xP'(x)^2)=0\), and \(M\ne0\) by the leading row. The exact 36 square restrictions imply no old clock is cubic-silent, and the nonsingular square matrix makes \(d^2\) independent of the four old \(d\mathcal P_3\) columns. These give the same genuine global sixth basis as §18.4. The noncyclic-fifth test there transfers by pooling the identical old cubes at any earlier repeated clock; allow \(a\) in the first three distinct labels. All 720 actual ratio tests have product 103 at 1237, with the same positive-degree moment solves and current diagonals. The rest of §18.4 now applies to these six old reference cubes, including its unchanged variation masks and compensated primitive argument at the actual later silence rows.

Thus the old doubled fibre needs unequal cubes if \(\delta=0\). Zero scalar \(\mathfrak w\)-pools and \(\mathfrak w_9=0\) now leave only the two old opposite raw coefficients on that doubled fibre; \(\mathfrak w d=0\) forces them both zero.

If \(\delta\ne0\), no closure is asserted. In the split double, zero pools give \(\mathfrak w_{\text{old }a}=-\delta^2\). The actual \(\mathfrak w(C-a)d=0\) isolates the \(t\)-block, so \(\mathfrak w d=0\) makes \(d_{\text{old }a}=0\); in particular \(M(a)=0\). If the \(t\)-raw row is nonzero, its opposite taps force equal cubics there and the true square reduces to the nonzero five-clock masked square of §18.1 unless \(M=0\), which would make the entire cubic zero. Hence it is zero and the old \(a\) is true fifth-clean. In the triple, the two old \(a\)-coefficients of \(\mathfrak w\) sum to \(-\delta^2\ne0\) and their combination kills all true fifths. Either the earlier \(a\) is already fifth-clean, or carrying that combination to the later \(a\)-coordinate yields a genuinely seeded fifth-clean site there. These are necessary local constraints, not fold claims.

Run the [shared replay](dirk14-six-proper-current-repeat-replay.py) with
`--physical-nine` for these supplemental checks; its historical default
is unchanged. All checks use §13's monic ordered-root finite-free lift,
guarding 429, proper differences, integration denominators and every
divided scalar unit.

### 18.6. Physical nine after the zero adjoint pool

**Scope.** Use the exact six-proper, real ordinary width-20 order-14 DIRK
mask of tracked §18.5 and put its first proper live row at physical nine.
With the same \(\beta,\mathfrak w,a,S,D,P,H,d,\omega\), we now have two
necessary alternatives:
* If the current diagonal \(\delta=0\), the two old doubled cubes
  differ. Either the affine cofactor \(M\) is nonzero and both raw
  \(\beta\)-taps on that pair are nonzero, or \(M=0\) and the sole
  nonzero early cube is at that pair's ignored raw tap.
* If \(\delta\ne0\), the two extras are both at the current clock \(a\),
  their actual cubes are distinct and nonzero, and \(M\) is nonzero at
  all six proper labels. The genuine global fifth and fourth flags are
  \(d\mathcal P_2(C)\) and \(d\mathcal P_1(C)\), respectively.

This neither excludes stage nine nor broadens the mask. All references to rooted \(d^2\)
mean the true pre-shear rooted square, unless its transported column is
specified.

**A zero diagonal with nonzero cubic pools cannot have a zero tap.**

Use \(\kappa=\delta=0\), so \(\mathfrak w=0\) and the old doubled clock
\(t\) has unequal cubes by §18.5. First assume \(M\ne0\) and suppose one of
its two \(\beta\)-taps vanishes. The other, on an actual reference site at \(t\), is
\(\omega_t\); each other clock has a singleton reference site.
The six reference cubes are \(M(x)/(\omega_xP'(x))\), and the true old
square is exactly the \(\mathcal Q=0\) of §18.4. The 36 masked-square
and nonsingular-Gram checks give six nonzero reference cubes and the
true global sixth basis \(d\mathcal P_3+\mathbb R d^2\). The only step
to recheck is noncyclicity at the first three distinct proper rows.

If fifths are cyclic, unequal \(t\)-cubes allow a seeded fifth-clean
site no later than the later copy, by causal same-clock subtraction
(or the earlier site is already clean). Its short hull forbids a
physical repeat before the first four distinct proper sites. If the
zero-tap \(t\) does not occur before the fourth distinct clock, the
original first-three residual against \(\mathcal Q\), with the
720-role allowance of §18.5, is unchanged. Otherwise assign its
scaled cube a free \(T\), put \(M=1+mX\), and solve the three true
cyclic row equations of §18.5 on the first four distinct proper
clocks. The same clearings use their first three nonzero cubes,
including the actual diagonals, and do not divide by a fourth cube.

At the split prime 1237 the coefficient of \(m^2\) in \(\mathcal Q\)
and its half-discriminant are units (product 971). The chart \(M=1+mX\)
therefore covers all actual solutions and \(m\) is integral at a place
above 1237. Test in the prime field or its quadratic extension at
both actual residue roots; \(\omega_xP'(x)\) and every selected model
cube are units. The three cleared residuals have gcd one in all
\([4320,4320,4320]\) roles (position of the unmeasured clock among the
first three, leading products \([746,746,746]\)). The same formal
degree bound as §18.5, with the variable cube numerator linear
and the others constant, attains a unit leader in every role.
Thus no valid common root is lost at infinity or in reduction.
There is no factor removal. Now all of §18.4 after the first-three
test applies to the six actual reference sites; the earlier ignored
site, if any, is simply an actual contrast or silence for those
same global arguments. This excludes a vanishing tap when \(M\ne0\).

When \(M=0\), all singleton cubes vanish. The two paid
\(\beta d,\beta d^2\) and nonzero scalar pool force exactly one
nonzero old cube on the pair and its raw \(\beta\)-tap zero:
two distinct nonzero cubes would kill both taps, while equal
nonzero cubes would contradict the scalar pool. The leading
cubic excludes both zero. This single-axis alternative is left
open; in particular the preceding six-reference square argument
does not apply to it.

**Shared test at an old fifth-clean copy of the current clock.**

For \(\delta\ne0\), §18.5 supplies an old seeded fifth-clean copy
\(s\) at \(a\); normalize its seed to one if it was obtained by a
causal shear. Put \(r=9\), \(\beta_s=e_s A\) in these coordinates.
For all applications below the actual adjoint row is
\(\mathfrak w=\delta^2(e_r-e_s)\) (row coordinates). If
\(\beta_s=\widetilde\beta:=\beta-\delta(e_r-e_s)\), then
\[
 \beta_s A-\beta_s(aI-C)=
 \mathfrak w-\delta(e_r-e_s)A=0 .
\]
Here \(e_i A\) means the true oriented row, and the two clock
coordinates agree. If its diagonal is \(\omega_a\ne0\), this is
impossible: its last column on the left reads \(\omega_a^2\).

Suppose \(s\) really has sixth-clean scalar reads, and its actual
donors, after ignoring any dirty axis which \(A_s d=0\) removes,
have clocks \(0,a\) and a subset \(L\subset D\). There must be at least
four proper donors \(L\), by the exact short hull through degree five.
If \(|L|=4\), its actual scalar pools are the six-node cardinal
integrals \(JL^{0,a,L}_x(a)\); if \(|L|=5\), they are
\(\omega_x+\chi/H'(x)\). All statements concern numerical pools, not
individual taps. In the following applications actual \(A_s\) kills an
input with proper donor values \((x-t)G(x)\), where
\(G(x)=1/(\omega_xP_D'(x))\). For four donors the sum using their
six-node cardinals is nonzero: products \(748,438\) on 120/30 roles
according as \(t\) is or is not available. For five, the base sum
\(\sum_D (x-t)/P_D'=0\), and the coefficient of \(\chi\) is nonzero
(product 404 on 30 roles). Hence its scalar pools are precisely
\(\omega\). If the two coincident proper donors at \(t\) are both
available with unequal cubes, \(A_s d=0\) then determines their
individual taps by the same cubic balance as \(\beta d=0\).
In an axis-only case both rows already ignore the dirty tap. This
is the shared exact scalar obstruction; the proof below checks
literal chronology, including any still-unavailable mate.

**Split \(a,t\) double: \(\delta\ne0\) is impossible.**

Now \(s\) is the single genuine old \(a\) row, \(d_s=0\),
\(\mathfrak w=\delta^2(e_r-e_s)\) by §18.5, and \(M(a)=0\).
If \(M\ne0\), write it as a nonzero multiple of \(X-a\);
on the four singleton clocks the actual cubes are thus proportional
to \(G\). The two \(t\)-cubes differ, since otherwise the true square
would give the nonzero masked square on \(D\). If \(s\) were sixth-clean,
\(A_s(C-t)d\) would supply the masked input for the shared scalar test.
On all five available labels it gives scalar pools \(\omega\).
If the second \(t\)-copy is after \(s\), its missing tap and
\(A_s d=\beta d=0\) force the second raw \(\beta\)-tap zero (cubes
unequal), and the remaining \(t\)-cube is proportional to \(G(t)\).
The same five-clock square again fails. If both copies are before
\(s\), the actual cubic balance fixes the two raw taps as above,
so \(\beta_s=\widetilde\beta\), impossible.

Thus \(s\) is not sixth-clean. The true \(d\mathcal P_3\) has rank four
on the five active proper clocks. If the true \(d^2\) were independent,
those five directions would fill \(F_6\), making the genuine silent
\(s\) sixth-clean. Therefore \(d^2=q_3(C)d\) globally, and the unequal
\(t\)-pair has one cube zero. All nonzero cubes satisfy the same cubic
\(q_3\) at their clock; after the common scale, it interpolates \(G\)
on four singleton clocks. The nonclean \(s\) detects the extra
one-dimensional \(F_6/(d\mathcal P_3)\). Every \(f\in F_5\) and \(Cf\)
has zero read there by fifth-cleanness, so both lie in \(d\mathcal P_3\).
Comparison on five distinct active clocks gives \(F_5=d\mathcal P_2\)
and \(F_4=d\mathcal P_1\). Neither the silent old \(a\) nor the silent
\(t\)-copy can occur among the first three distinct proper reads:
their actual short degree-at-most-four hulls would contradict their
real fifth-cleanness. No repeat can precede those first three.
Calibrate the scale by \(d_u=u^3/6\) and solve their actual first
two/three positive moments as in §18.4. The \(Ad(w)\) residual is a
nonzero constant for every one of 1800 roles at \(100279\) (product
23120; active \(t\)-value guard 55867). This excludes \(M\ne0\).

For \(M=0\) in the split case there is a single dirty true third axis
at the first proper \(t\), with zero \(\beta,\mathfrak w\) taps, by the
actual square and the nonzero scalar pool. The later \(t\)-row is its
clean measurement. The same reasoning works whenever \(M=0\) in
the triple case after dirty \(a\)-concentration: \(D\) then consists
entirely of singleton measurements, the remaining off-measurement
coordinates are the dirty head and the fifth-clean old \(s\), and both
raw rows ignore the dirty head. In either case the fourth/fifth
geometry belongs to \(G\mathcal P_1,G\mathcal P_2\) by the true
\(\beta\) moments; a fifth with zero geometry is in \(\mathbb R d\)
because \(s\) is fifth-clean. If fifth geometry has rank at most two,
fourth geometry is a line: it is nonzero by the actual \(Ad\) at the
second original proper row and the kernel \(d\), and a full
\(G\mathcal P_1\) would shift to rank three. The resulting true
\(\langle d,Ad\rangle,\langle d,Ad,CAd\rangle\) small prefixes are
excluded by the existing 1260-role typed transfer of §16.10. Thus
fifth geometry is \(G\mathcal P_2\). The true fifths and their clock
advances have rank four on geometry, and with \(d\) they fill the
strict sixth prefix. They all vanish at \(s\), so \(s\) is sixth-clean.

Now \(A_s d=0\) removes the dirty physical tap, and an actual fifth
lift of geometry \((X-t)G\) supplies the shared test (choose any
\(t\in D\) in the triple; it is only a scalar mask here). Literal zero
and \(s\) have zero pure reads. With five available geometric
labels, the raw row \(\beta_s=\widetilde\beta\) follows from the
matched scalar pools, with dirty tap zero. Hence this remaining split
case is impossible as well.

**Current triple: only two nonzero early cubes and no cofactor root remain.**

For \(M=0\) the first actual proper cube occurs on the first old \(a\).
Equal nonzero cubes are impossible by the same \(\mathfrak w\)-test used below. For distinct cubes, normalize the genuine fifth-clean combination
of the two old \(a\)'s to a unit seed and keep the actual head. The
combination uses coefficients \(\alpha,\gamma\) summing to one with
\(\alpha d_1+\gamma d_2=0\). Its read on the **transported actual**
rooted square is \(\alpha d_1^2+\gamma d_2^2=-d_1d_2\).
The \(M=0\) argument above forces that site sixth-clean, so both
old cubes cannot be nonzero. If only one is nonzero it is the first
head and the clean \(s\) is the real other row (no shear is needed);
the final shared scalar obstruction applies. Thus \(M=0\) is excluded.

If two old \(a\)-cubes equal the same nonzero value, the genuine \(\mathfrak w d=0\) contradicts their raw \(\mathfrak w\)-sum \(-\delta^2\), independently of \(M\).
Now let \(M\ne0\) and one of the two old cubes be zero. Then \(M(a)\ne0\)
by the five-clock masked square (otherwise the raw tap at the sole
nonzero \(a\)-cube is zero). The actual \(\mathfrak w d=0\) makes the
real zero-cube \(a\)-site \(s\) fifth-clean. If it were sixth-clean,
mask \(a\) in the two true \(A_s(C-a)C^j d\), \(j=0,1\).
On four available proper singleton labels their actual six-node
cardinals give an invertible two-by-two on \(M\) (30 roles, product
147 at 1237). On five, with exact degree-five scalar moments, the
base \(\omega\)-sums vanish and the original two-by-two current
mask of §18.1 forces the scalar cofactor \(\chi=0\). The genuine
\(A_s d\) then fixes the earlier active \(a\)-tap equal to \(\beta\)'s;
if the active \(a\)-site were still later, \(M(a)\ne0\) would be
impossible already. Hence \(\beta_s=\widetilde\beta\), and its
adjoint defect is zero. Here its actual diagonal is
\(\omega_a-\beta_j\), with \(j\) the earlier active \(a\)-site,
not automatically \(\omega_a\). Thus zero adjoint defect forces
\(\beta_j=\omega_a\). This exceptional case gives the standard six
reference cubes and the exact binary square \(\mathcal Q=0\), because
the other two \(a\)-cubes are zero. The 36 square/Gram and 720
first-three checks of §18.4–5 apply: under a putative cyclic fifth
the sole extra old silent \(a\)-row could not enter before the first
three distinct proper labels by fifth-cleanness, so those real
inputs are the six-reference calibration. The remainder of §18.4
then excludes the tableau. Hence \(s\) cannot be sixth-clean.
Exactly as in the split nonzero case, this forces \(d^2=q_3(C)d\)
globally and the genuine fifth and fourth to be cyclic.

If all five singleton cubes are nonzero, interpolation of their
cofactor values by \(q_3\) gives one nonzero linear condition on
\(M\) and fixes its projective direction; evaluate the interpolated
cubic also at the active \(a\). If one singleton \(y\) is cubic-zero,
\(M\) is proportional to \(X-y\), and interpolate \(q_3\) on the four
other singletons only (no division at \(y\)). The first three actual
proper labels are distinct and carry nonzero cubes by the same
short hull including any earlier actual repeat. The true three-row
\(Ad\) tests as above are nonzero on 720 roles in the former case
(product 1116 at 1237, cofactor/active-product guards 635/637),
and 1800 roles in the latter (product 1093, active \(a\)-guard 1094).
Thus an old zero cube is impossible.

When both old \(a\)-cubes are nonzero and unequal, the true seeded
\(s\)-combination detects the actual rooted square by \(-d_1d_2\),
so tight \(F_6\) is filled by \(d\mathcal P_3,d^2\), without treating
the transported square as a coordinatewise square. That actual linear functional annihilates
\(F_5\) and \(CF_5\) because it has a single clock.
As above this gives the genuine global cyclic fourth/fifth, with at
least five distinct active clocks. The original physical old
\(a\)-repeat cannot occur before the fourth distinct proper label
because the genuinely seeded fifth-clean \(s\) would be premature.
If \(M(y)=0\) at any proper \(y\in S\), its direction is \(X-y\).
Normalize the first \(a\)-cube as a free \(T\), with all singleton
values fixed up to the shared scale. The case \(y=a\) is included;
otherwise a zero singleton cannot be among the first three (its
actual fifth-clean read is impossible there), but can be the
fourth. Apply the exact published \(v,w,x\) residual solver with
that one linear cube numerator and the remaining constant
numerators. All three residuals have gcd one at 1237, with degrees
and unit leading checked, in groups
\([1440,1440,1440,1080,2160]\) / \([749,749,749,1131,103]\) according
to where \(a\) lies among the first four (or absent). No denominator
requires a fourth cube. This leaves only the no-root affine
parameter and the old varying \(a\)-pair.

The [shared replay](dirk14-six-proper-current-repeat-replay.py) mode
`--physical-nine-zero` reuses the preceding polynomial row clears.
All additional
constant tests are at monic split proper-root places; reduction
of the selected monic quotient justifies every gcd step. Nothing
here claims a feasible tableau in the remaining alternatives.

### 18.7. Cubic donor columns and the silent-axis exclusion

**Scope.** Stay in the real ordinary width-20 DIRK14, twelve-dead,
live-literal-origin mask with exactly the six proper Lobatto numerical
dead labels and no dead endpoint. For a putative first proper live
row at physical nine, this packet gives two additions to the previously
audited basic zero-adjoint result:
* If its actual diagonal is nonzero, the second proper live row is no
  earlier than physical thirteen. This uses the prior conclusion that
  the current clock is tripled, with two distinct nonzero old cubes,
  a root-free affine cofactor on the six proper labels, and globally
  cyclic fourth/fifth spaces.
* If its actual diagonal is zero, the zero cubic pool with one ignored
  old cube is impossible. Hence the cubic cofactor is nonzero and both
  actual output taps on the sole old doubled clock are nonzero.

Neither conclusion closes physical nine or a different mask. No
contrast countdown or reverse two-receiver hypothesis is used.

**The degree-five donor plane.**

Write \(S\) for the six proper clocks, \(P=P_S\), \(d=\Delta^+X^2\);
use \(A,C,b\) for the actual forward tableau. For each \(y\in S\)
and each actual forward live clock \(x\), form the actual donor column
\[
        T_y(x)=\sum_{i:c_i=y} A_{i(x),i}d_i ,
\]
where \(i(x)\) is the unique live row at \(x\). This is cubic-weighted,
not the scalar sum of the taps and not a selected representative from
a repeated block.

Take an actual reflected primitive \(\Delta^-p=A^{\mathsf T}p(I-C)b
-(Jp)(I-C)b\), where \(b\) on the right is the column of output weights.
Since \(d_i b_i=0\) at every physical coordinate, pairing it with
\(C^j d\) is exactly
\[
 \sum_{y\in S}y^j\sum_{x\ {\rm live}}b_{i(x)}T_y(x)p(1-x).
\]
For \(\deg p\le4\), the paid grade bound
\(3+j+(\deg p+1)\le13\) allows all \(j\le5\).
The unequal six labels isolate every inner sum. Thus the scalar
interpolant of \(T_y\) on the eight Lobatto nodes is orthogonal to
degrees \(0{:}4\), by the actual degree-thirteen quadrature.
It vanishes at the literal origin. Let \(L_k\) be the shifted Legendre
polynomial \(P_k(2x-1)\) and \(\ell(x)=xL_7(x)\). The interpolant is in
\(\operatorname{span}(L_5,L_6,L_7)\); on Lobatto nodes,
\[
 L_6=(2x-1)L_7,\qquad
 6L_5=(13(2x-1)^2-7)L_7 .
\]
The first identity is the usual derivative relation (valid at both
endpoints too) and the second is the three-term recurrence.
Consequently \(T_y(x)=\ell(x)(A_y+B_y x)\) pointwise.
The interpolants of \(\ell\) and \(x\ell\) have \(L_5\)-coefficients
\(0,3/26\), respectively.

Now use a degree-five \(p\) with \(p(1-x)=L_5(x)\). The same true
pairing pays \(j\le4\), so the five moments of the \(L_5\)-coefficients
across \(S\) vanish. The one-dimensional cofactor line gives
\(P'(y)B_y=\gamma\) independent of \(y\). At the first proper receiver
\(a\), the four genuine cubic moments of \(\beta=e_9^{\mathsf T}A\)
give \(T_y(a)=M(y)/P'(y)\), \(M\) affine. Therefore on all nonzero
live clocks,
\[
      \frac{P'(y)T_y(x)}{\ell(x)}
            =\frac{M(y)}{\ell(a)}+\gamma(x-a).
\]
All pairings are on true full spaces; no equality of individual
repeated-stage taps, or of ordinary and reflected rooted order,
is used.

**Nonzero diagonal: two untouched clocks fail.**

In the already restricted nonzero-diagonal triple, the old strict
prefix contains one physical proper site at every \(y\ne a\),
with the nonzero cubic \(d_y=M(y)/(\omega_y(a)P'(y))\).
Here \(\omega_y(x)=JL_y^{0,S}(x)\) denotes the actual scalar pool
at every proper live row, since the genuine forward \(F_7\) is
dead. Suppose the second proper live \(b\) is at physical at most
twelve. There are only zero, one, or two dead rows between its
row and physical nine. Choose two distinct proper live clocks
\(y,z\) strictly later than \(b\) which have no copy among those
middle rows; at least two exist among four. No new physical
site of clock \(y\) or \(z\) is available at the \(b\)-row.
Hence \(T_y(b)=\omega_y(b)d_y\) and similarly for \(z\),
with their original singleton cubes. The donor plane gives
\[
 K_y M(y)=K_z M(z),\qquad
 K_y=\frac{\omega_y(b)}{\ell(b)\omega_y(a)}
                       -\frac1{\ell(a)}.
\]
This determines the projective \(M\) by a genuine full-tableau
pairing; no assumption about variation of the middle cubes is
needed, and \(y,z\) may have any later dead copies.

The exact 180 ordered \(a,b\) and unordered \(y,z\) roles at
split prime \(100279\) guard all six reads of the fixed affine
\(M=(yK_y-zK_z)+(K_z-K_y)X\), product 41083.
The initial physical \(a\)-cube is now the only unknown scaled
cube \(T\). Use the same actual cyclic row solver as §18.5:
the first three seeded proper cubes are nonzero by their true
short hulls, and no physical repeat precedes the fourth distinct
one (the seeded fifth-clean causal copy of the unequal \(a\)-pair
would be too early). Use \(h_a=T\) for the first \(a\)-cube and
the fixed normalized cofactor values for all other labels.
If \(a\) is not among the first three distinct proper rows, the
first nonzero \(Ad(w)\) residual alone suffices. In the other
three ingress cases the prior three true cyclic residuals have
gcd one; an attained expression degree bound gives a unit
leader on every split role and thus a monic finite-free lift.
No denominator factors are removed. The four receipt groups
are \([10800,10800,10800,10800]\) with products
\([45844,45844,45844,76165]\). This contradicts \(i_b\le12\),
not asynchronous placements beyond twelve.

**Zero diagonal: the ignored-cubic alternative is impossible.**

Assume the remaining \(M=0,\delta=0\) case, with true old adjoint
row \(\mathfrak w=0\). The only nonzero old cubic is the first
proper head at \(t\), ignored by \(\beta\), and the other six
proper old coordinates are the six measured labels \(S\) with
their nonzero \(\omega\)-taps. At the second actual proper
\(v\ne t\), the true \(Ad\) read is nonzero: the degree-two
cardinal on \(0,t,v\) has nonzero \(t\)-tap since \(d_v=0\).
On measured proper labels \(Z=Ad\) has at least four nonzero
reads by the three true \(\beta C^j Z=0,\ j=0,1,2\);
the only dirty head is ignored, and the three masked
Vandermonde moments are nondegenerate on any ≤3 supports.

Use geometry to mean just these six old measured reads. The
invisible kernel on the actual strict prefix is at most the
line \(d\) (literal zero is pure-zero and only the ignored
head is left). If fifth geometry had rank ≤2, the fourth
geometry would be a line: \(Z\ne0\), and rank two would make
the two images equal and clock-invariant, forbidden by the
true \(\beta\) hyperplane with all coefficients nonzero.
Then the true fourth/fifth strict prefixes would be
\(\langle d,Z\rangle,\langle d,Z,CZ\rangle\), and the
historical typed 1260 check of §16.10 applies exactly as in
§18.5–6 (first two original distinct seeds, one dirty head,
all remaining original proper scalar inputs including any
clean copy at the same clock). Hence fifth geometry has
rank three. The true \(F_5\) is at most four-dimensional,
so the two invisible true fifths \(d,Cd\) must be dependent
globally. Thus \(d\) is supported on one numerical clock.


The genuine sixth geometry has rank exactly four: the fifth
image and its shift give at least four by noninvariance,
and \(d\) is a genuine invisible sixth. Its global invisible
kernel for these old measurements is exactly \(\mathbb R d\),
a clock eigenline. The one-growth argument of §18.5 gives
\(W_5=z\mathcal P_2\) and \(W_6=z\mathcal P_3\) on these six
measurements, with the first three shifts of a single lift
genuinely fifth on the strict prefix. The true \(\beta\)
tests give four moments, hence
\[
          z_x=\frac{B_0+B_1x}{\omega_x(a)P'(x)}.
\]
This is a geometry numerator, distinct from the zero cubic
pool cofactor.

For \(k=0,1,2\) let \(p_k\) be the anchored degree-at-most-six
interpolant of \(x^kz_x\) on \(0,S\), and \(F_k=[X^6]p_k\).
Every combination \(p=\sum q_kp_k\) with \(F\cdot q=0\)
matches a genuine fifth prefix by compensating the sole
dirty head with \(d\); the current scalar need not match.
It follows from its actual primitive correction that \(Jp\)
on the six measurements belongs to \(z\mathcal P_3\).
If all \(z_x\ne0\), the top two divided differences give
two linear rows in \(q\) that must vanish on \(\ker F\).
Clear \(\prod_x(B_0+B_1x)\); their coefficients are
\[
 G_{j,k}=\sum_{x\in S} x^j\omega_x(a)Jp_k(x)
                   \prod_{y\ne x}(B_0+B_1y),\qquad j=0,1.
\]
All minors of \(F,G_0,G_1\) taken between \(F\) and a \(G_j\)
must vanish. The actual scalar degree-six rule gives
\(Jp_k(a)=\sum_x x^k(B_0+B_1 x)/P'(x)=0\) identically.
Thus the \(G_j\), and the degree-seven minors, have the
**exact** factor \(B_0+B_1a\): the summand indexed by \(a\)
is identically zero, and every other term contains that factor.
The homogeneous leading guard excludes \(B_0=0\); on
\(B_0=1\), after the exact factor division the residues
are coprime in all six roles (leading guard product 290 at 1237; a unit
leader supplies the finite-free lift). Hence all nonzero \(z_x\) is impossible.

Otherwise the affine nonzero numerator has one root \(y\) among
the six proper labels. The genuine corrected primitives all
have zero \(y\)-read, so \(Jp_k(y)\) must be proportional to
the row \(F\) (or zero). The two-coordinate minor of these
two rows is nonzero in all 30 roles \(y\ne a\), product 539 at 1237. Thus the only
possible zero is \(y=a\), and after a common scale
\(z_x=1/(\omega_x(a)P_D'(x))\) on \(D=S\setminus\{a\}\).

The actual old measured row \(s\) at \(a\) is now **sixth-clean**
since the entire sixth geometry vanishes there. It may be the
clean copy of \(t=a\), or the only old \(a\) if \(t\ne a\).
The genuine \(A_s d=0\) removes the sole dirty tap, and an
actual fifth lift of \((X-t)z\) on measured labels is paid at
\(s\). The exact old-\(a\) scalar tests of §18.6 apply unchanged:
with four clean measured proper labels the cardinal residual
is nonzero, and with five its cofactor forces scalar pools
\(\omega(a)\). Fewer than four contradict the short hull.
The ignored tap is zero in both rows and every measured
coordinate is now available through \(s\), so its true row
\(\beta_s\) equals \(\beta\) (current \(\delta=0\)), and its own
diagonal is \(\omega_a(a)\ne0\). Thus its adjoint defect would
be both \(\mathfrak w=0\) and nonzero on its last column.
This excludes the ignored-cubic alternative.

The [shared replay](dirk14-six-proper-current-repeat-replay.py) mode
`--physical-nine-donor` uses the same actual cyclic row solver and
retains the prior checks. All proper-root, denominator and
leading guards use the ordinary split finite-free lift.

### 18.8. A late commutator excludes the nonzero diagonal

**Scope.** This is the real ordinary order-14 DIRK at width twenty,
with twelve zero output weights, live literal origin, and exactly
the six proper Lobatto dead-clock labels, as in tracked §18. The
first proper live row is physical nine at \(a\). Its actual
diagonal is assumed **nonzero**. This excludes that branch only;
it does not exclude physical nine with zero diagonal.

Find a genuine fifth supported strictly after
physical nine. Its commutator has grade seven and must vanish:
the whole seventh pure space is already detected on the early
prefix. The first actual cubic contrast after that prefix then
gives a scalar quadratic test, independent of the placement of
the next live row.

**A late fifth and its sixth primitive.**

Use the true forward \(A,C\), the scalar polynomial model on
\(E_j\), and the pure \(F_j\), with \(Jp(X)=\int_0^X p(t)\,dt\).
Let \(S\) be the six proper nodes, \(D=S\setminus\{a\}\),
\(P(X)=\prod_{x\in S}(X-x)\), and \(B=\{0\}\cup S\).
Let \(\omega_x(a)=JL_x^B(a)\), the pooled true scalar tap at
physical nine. By the independently audited §18.5–6, the early
\(a\)-fibre has two old nonzero unequal cubic reads and the
zero cubic at its live row nine. Every \(x\in D\) occurs
once in the strict prefix, with nonzero cubic
\[
 d_x=\frac{M(x)}{\omega_x(a)P'(x)}
\]
for the same affine \(M(X)=m_0+m_1X\), nonzero at every proper
node. All uses of \(d^2\) below mean the true rooted square,
with no change of coordinates.

The five true sixth directions \(d\mathcal P_3(C),d^2\)
are independent on the early prefix: compare the two divided
nonzero \(a\)-reads in any relation to kill the square coefficient,
then use the six distinct proper labels. Thus they form the
whole true \(F_6\) by tightness.

For \(j=0,1\), let \(q_j=(X-a)X^j\), and let \(p_j\) be the
degree-at-most-six interpolant on \(B\) with zero reads at
\(0,a\) and reads \(q_j(x)d_x\) at \(x\in D\). Put
\[
 F_j^*=[X^6]p_j,\qquad p=F_1^*p_0-F_0^*p_1,\qquad
 q=F_1^*q_0-F_0^*q_1 .
\]
In particular \(F_1^*=\sum_{x\in D}(x-a)d_x/P'(x)\).
The actual \(V=p(C)\mathbf 1-q(C)d\) is in \(E_5\):
\(\deg p\le5,\ \deg q\le2\). It vanishes on **every** physical
row through nine, including the entire \(a\)-fibre because
\(p(a)=q(a)=0\).

By causality \(AV\) also vanishes through nine. It is a genuine
\(E_6\) column with scalar model \(Jp\). In the actual sixth
basis write \(AV=(Jp)(C)\mathbf1+d\,r(C)+\eta d^2\)
with \(r\in\mathcal P_3\). At row nine, \(d=0\) gives \(Jp(a)=0\).
The two old nonzero unequal \(a\)-reads then give
\(r(a)=\eta=0\) after division by their guarded cubes.
On \(D\), \(r(x)=-Jp(x)/d_x\). The top divided difference of
a cubic on the six proper nodes gives
\[
                \sum_{x\in D}\frac{Jp(x)}{d_x P'(x)}=0.       \tag{1}
\]
This is a true compensated sixth primitive, not a set of
unpaid degree-seven scalar quadrature conditions.

Define the homogeneous polynomials
\[
 G_j=\sum_{x\in D}\omega_x(a)Jp_j(x)
                       \prod_{z\in D\setminus\{x\}}M(z),
 \qquad R=F_1^*G_0-F_0^*G_1 .
\]
Then (1) says \(R(m_0,m_1)=0\). Each \(p_j\) is linear in
\(m_0,m_1\), so \(G_j\) has degree five and \(R\) degree six.
The small split-place check below shows \(R\) has no common
projective root with \(F_1^*\) in any of the six \(a\)-roles.
In particular, \(F_1^*\ne0\). The polynomial \(q\) is then nonzero
at at least four of the five labels in \(D\). Their old cubes
are nonzero, so \(V\) is nonzero at their live rows, where the
actual cubic vanishes.

**Grade-seven injection and the first later contrast.**

The seven paid true directions \(d\mathcal P_4(C),d^2\mathcal
P_1(C)\) are now independent already through row nine. Indeed
a vanishing combination with coefficients \(u_4(X),v_1(X)\)
first gives \(u_4(a)=v_1(a)=0\) at the two old \(a\)-cubes.
Write \(v_1(X)=\mu(X-a)\). On \(D\) the divided reads are
\(u_4(x)=-\mu(x-a)d_x\). Taking the top cofactor on the
six proper labels gives \(\mu F_1^*=0\), so \(\mu=0\), and
then \(u_4\) vanishes at all six labels. Tight \(f_7=7\)
makes the early prefix injective on the whole true \(F_7\).

The true lower triangular commutator
\[
                 L=CA-AC-A^2
\]
takes \(E_5\) into \(F_7\), by the two word advances and
\([X,J]=J^2\) on scalar polynomials. Since \(V\) is zero
through nine, the same is true of \(LV\), and the just-proved
injectivity gives \(LV=0\) globally.

There is a first actual row \(s>9\), before the terminal,
with clock \(y\in D\) and \(d_s\ne d_y\). In fact the **next
proper live** has such a clock, distinct from \(a\), with
zero actual cubic and nonzero old cube. At every earlier
physical row, either the old cube at its \(D\)-label still
matches, or the clock is \(a\) or the literal zero. The latter
two clocks have zero \(p,q\) reads; there are no other
available clocks before \(s\). Thus \(V\) vanishes in the
whole strict past of \(s\), including any later copies at
\(a\). If \(V_s=0\), then \((AV)_s=0\) by causality. If
\(V_s\ne0\), the diagonal of \(L\) is \(-A_{ss}^2\), so
\(LV=0\) gives \(A_{ss}=0\) and again \((AV)_s=0\).
No first-occurrence or nonzero tap assumption about \(s\) is
made. Using the true sixth primitive above,
\[
       0=(AV)_s=Jp(y)\left(1-\frac{d_s}{d_y}\right),
       \qquad H_y:=F_1^*Jp_0(y)-F_0^*Jp_1(y)=0 .
\]
The received \(H_y\) is homogeneous quadratic. The exact
check finds no common projective root of \(R,H_y\) at any
of the thirty actual \((a,y)\) roles. This is the contradiction.

**Exact arithmetic and transfer.**

Run the [shared replay](dirk14-six-proper-current-repeat-replay.py)
with `--physical-nine-late-commutator`. The new section reuses the
tracked exterior split-node/cardinal helper; old modes are unchanged.
Degrees and all denominators come from fixed proper Lobatto
roots, \(P'(x)\), guarded scalar \(\omega_x(a)\), and integration
through degree seven. For both split primes the six proper
roots are distinct, unequal to \(0,1\), and the defining
leading coefficient 429 is a unit. The coefficient ring
in the monic ordered-root algebra therefore admits split
reduction at either stated prime, with every relevant
denominator a unit at every role.

Use the chart \(M=1+mX\). First, \(F_1^*(0,1)\) is a
unit, ruling out infinity for the zero of \(F_1^*\).
Its affine root is integral at the split place, and the
exact value of \(R\) there is a unit. Next the coefficient
of \(m^2\) in \(H_y(1,m)\) is a unit, ruling out the
infinite projective point for \(H_y\). Its monic quadratic
quotient is finite free. For \(R\) reduced to \(u+v m\) in
that quotient, whose original quadratic coefficients are
\((h_0,h_1,h_2)\), its norm times the leading unit is
\(u^2h_2-uvh_1+v^2h_0\). A unit residue for this quantity
proves no actual common root; no degree of \(R\) needs to
survive reduction, and no factor is removed. Equivalently
this can be checked at any place over the split prime in
the algebraic field of the chosen proper roots, since all
ordered roles are checked. The products report
\((F_1^*(0,1),R \text{ at }F_1^*=0,[m^2]H_y,
\text{cleared norm})\):
\[
 \begin{array}{c|c|c}
 p&\text{roles}&\text{products}\\ \hline
 1237&(6,30)&(635,587,174,26)\\
 100279&(6,30)&(91946,43716,71902,73157).
 \end{array}
\]
This supersedes the lower bound on the second live position in
§18.7 for the nonzero-diagonal branch. The zero diagonal is
treated separately in §18.9.

### 18.9. The first proper live row is at least ten

In this exact six-proper mask, physical nine is impossible.
The local order-seven construction at physical eight and the
unrestricted width-twenty question are unchanged.

Here is the exhausted census. Nonzero proper scalar taps at the
first proper live require all six labels, giving at least seven;
§18.1 excludes seven and §18.4 excludes eight. At nine, §18.5
excludes the unique current and nonzero adjoint-pool alternatives.
The nonzero diagonal is excluded by §18.8, using the true
current triple of §18.6. With zero diagonal, §18.5 gives
\(\mathfrak w=0\), with six distinct proper labels and exactly
one old doubled clock \(t\) on the eight strict rows. Its two
old cubes differ, so either two or one are nonzero. The
\(M=0\) moments would force a sole ignored old cube, excluded
by §18.7 (the leading cube is nonzero). At \(M\ne0\) §18.6
rules out a zero raw tap; the two old taps sum to \(\omega_t(a)\)
even when \(t=a\). Thus the following three cases exhaust
physical nine: two nonzero old cubes; one nonzero and independent
rooted square; one nonzero and dependent square.

**Scalar tests at an old sixth-clean site.** Use notation of
§18.8, with \(d_x=M(x)/[\omega_x(a)P'(x)]\) at an old singleton
\(x\ne t\); at \(t\) this quotient denotes the \(\beta\)-mean,
not either physical cube. The actual row at a sixth-clean old
site of clock \(y\) has degree-five scalar pools
\(\omega_x(y)+\rho/(XP)'(x)\), padding unavailable labels by
zero. Its two paid masked cubic tests are \(A_s C^j(C-t)d=0\),
\(j=0,1\).

At a silent singleton \(y\ne t\), \(M\) is proportional to
\(X-y\); the two equations in \(1,\rho\) have the coefficients
\(\sum_{x\notin\{t,y\}}x^j(x-t)d_x
[\omega_x(y),1/(xP'(x))]\).
For \(y\ne a\) their determinant is nonzero in every role.
For \(y=a\) the constant terms vanish and the first cofactor
is nonzero. Thus its pools equal \(\beta\)'s; their true cubic
tests give equality of the two raw \(t\)-taps, as the cubes
differ. The rows are equal. But the old row has a nonzero
own diagonal and so cannot obey \(\beta A=\beta(a-C)\) on
its last column.

At a sixth-clean silent old \(t=a\), the same masked equations
on all five singleton labels are the nonsingular §18.1
two-mask Gram, so again the pools equal \(\beta\)'s. Comparing
the actual \(d\) read fixes the tap on the active old \(a\),
then the pool fixes the silent tap, giving the same contradiction
with \(D(1)\).

At a sixth-clean silent old \(t\ne a\), let \(p_j\) interpolate
the five values \((x-t)x^j d_x\) on \(S\setminus\{t\}\), and
zero at \(0,t\), with \(\deg p_j\le6\), \(j=0,1\).
Put \(F_j^*=[X^6]p_j\), \(p=F_1^*p_0-F_0^*p_1\), and \(W_*=Jp(t)\).
The two masked equations give \(Jp_j(t)+\rho F_j^*=0\), hence
\(W_*=0\). In that monic quadratic quotient \(F_0^*\) and
all five singleton pool numerators
\(B_x=F_0^*\omega_x(t)-Jp_0(t)/(xP'(x))\) are units (100279).
All five singleton donors must therefore precede the silent
site. Put \(Z=\sum_{x\ne t}B_xd_x,\ \tau=M(t)/P'(t)\),
\(Q=\sum_{x\ne t}\omega_x(a)d_x^2\). The active mate has
cube \(-Q/\tau\) by the genuine \(\beta d^2=0\).
If the silent site precedes the mate, its actual \(Ad=0\)
gives \(Z=0\). Otherwise literal zero, those five singleton
donors and both \(t\)-copies force the silent site to be
physical eight. Column eight of \(D(1)\) with \(\beta_9=0\)
and \(\beta_8\ne0\) gives \(A_{88}=a-t\), so actual \(Ad=0\)
gives \(\tau Z-Q[B_t-(a-t)F_0^*]=0\). Both norms are units.

**The sixth basis and the noncyclic fifth.** Two nonzero
old cubes, being unequal, make \(d\mathcal P_3,d^2\) an
independent actual sixth basis by comparing divided \(t\)
reads. The same basis holds by definition in the one-active
independent-square case. In either case every cubic-zero
stage is sixth-clean. The three tests above exclude old
silent singletons and one-active independent square. If both
cubes are nonzero and \(t=a\), §18.8 applies using the
five nonzero singleton cubes and the two old nonzero unequal
\(a\)-cubes: no calculation there needs \(M(a)\ne0\) or
the value of the current diagonal.

For a noncyclic fifth in the remaining two-active split,
\(F_6\cap d\mathcal P_4=d\mathcal P_3\) by the old unequal
nonzero reads. Thus a fifth outside \(d\mathcal P_2\)
has a square component, and advancing it gives
\((C-\lambda)d^2=dR_4(C)\). Comparing the old \(t\)-reads
forces \(\lambda=t,R_4(t)=0\); subtracting the resulting
cubic multiple gives \(h=d^2-d[R_4/(X-t)](C)\), supported
only at \(t\). Comparing the degree-four polynomial
component modulo this independent \(h\) in the clock advance
shows \(F_5=d\mathcal P_2+\mathbb R h\). A top cofactor on
\(S\) gives \(\sigma_t=\sum_{x\ne t}(x-t)d_x/P'(x)=0\).

In the remaining one-active dependent-square case,
\(d^2=dQ_3(C)\). If the fifth is noncyclic and contained in
\(d\mathcal P_3\), it equals that space; then the sixth is
\(d\mathcal P_4\) by clock advance, making the old silent
mate sixth-clean, already impossible. Otherwise take a true
fifth \(z\) outside \(d\mathcal P_3\). Its old silent read
cannot vanish, since \(F_6=d\mathcal P_3+\mathbb Rz\).
In \((C-\lambda)z=dR_3(C)\) the silent read forces
\(\lambda=t\), then the active mate gives \(R_3(t)=0\).
Hence \(h=z-d[R_3/(X-t)](C)\) is a true fifth supported
at \(t\), subtracting only a paid \(d\mathcal P_2\) column.
The sixth is \(d\mathcal P_3+\mathbb R h\). Any silent
singleton would be sixth-clean and was excluded above.
On the other singleton cubes \(Q_3(x)=d_x\), so again
\(\sigma_t=0\).

In both noncyclic cases \(\sigma_t=0\) fixes projective
\(M\). Use the §18.8 fifth polynomial \(p\) made from
\(q_j=(X-a)X^j\), with the \(\beta\)-mean cube at \(t\)
when \(t\ne a\). The discrepancy at the two old \(t\)
sites of \(p(C)\mathbf1-q(C)d\) is a \(\beta\)-mean-zero
two-vector, so can be removed by a true fifth multiple of
\(h\); both taps are nonzero and \(\beta h=0\).
For \(t=a\) those reads are already zero.
The resulting \(V\) and \(AV\) vanish through nine. In
\(AV=Jp(C)\mathbf1+d r_3(C)+\eta h\), the old and current
\(a\)-reads give \(r_3(a)=Jp(a)=0\) (if \(t=a\) the
old silent read first kills \(\eta\)). The \(t\)-mean
and singleton reads give \(r_3(x)=-Jp(x)/d_x\), using
the mean at \(t\). Thus its top cofactor
\(\sum_{x\ne a}Jp(x)/(d_xP'(x))=0\) is the fixed-model
unit at \(\sigma_t=0\): the thirty split roles below,
or the \(F_1^*=0\) guard of §18.8 when \(t=a\).

**A common first-three test.** In the cyclic fifth
\(F_5=d\mathcal P_2,\ F_4=d\mathcal P_1\).
As in §18.5 the unequal old cubes produce a fifth-clean
\(t\)-site no later than the repeat, with nonzero carried
seed (or an already silent old site). The short hull
forbids a repeat or silent row within the first three
proper rows \(u,v,w\). Their actual positive taps at
\(v\) and \(w\) use the one/two and one/two/three
moments, respectively, including the current diagonals.
Calibrate \(\Delta X^3/d,Ad/d\) at \(u,v\), solve the
actual \(w\)-row and require its \(Ad\) to have the
calibrated value. This is the same cleared degree-three
residual \(F_0\) used in §§18.4–5, with the normalized
old cube numerators \(h_x\) and actual scale
\(u^3/(6h_u)\).

For dependent square, with no singleton zero one has
\(\sigma_t=0\) as above; with a singleton zero \(y\)
one has \(M=X-y\) and omits \(y\) from the first three.
The model \(h_x=d_x\) off \(t\) and \(h_t=-Q/\tau\) is
now fixed projectively. All nonzero denominators, active
cubes and \(F_0\) are guarded in the two 4320/10800-role
groups, excluding this cyclic case.

**Cyclic split with two nonzero old cubes.** Use the
strict-prefix \(p_j,F_j^*,p,q,W_*\) with mark \(X-t\)
defined at the silent-row test above. Here \(W_*\)
need not vanish. The true \(V=p(C)\mathbf1-q(C)d\)
vanishes before nine, and \(AV\) through nine since
\(\beta_9=0\). Write \(\sigma=\sigma_t\),
\(D_0=\sum_{x\ne t}d_x/P'(x)\), \(\Pi=P'(t)\),
\(D=S\setminus\{a,t\}\), \(B_m=\prod_D M(x)\), and
\[
 U_j=\sum_{x\in D}(x-t)^j\omega_x(a)Jp(x)
                      \prod_{z\in D\setminus\{x\}}M(z),
 \qquad U=U_1 .
\]
In \(AV=Jp+d r_3+\eta d^2\), the two old \(t\)-reads
give \(\eta=W_*/\pi_*,r_3(t)=-\eta s_*\) for the
old sum/product \(s_*,\pi_*\). The cofactors for \(1,X-t\)
give
\[
 U\pi_*=-W_*\sigma B_m,\qquad Us_*=\Pi(\sigma U_0-D_0U).
\]
Indeed the equations before division are
\(\pi_*U+W_*\sigma B_m=0\),
\(\pi_*U_0+W_*(D_0+s_*/\Pi)B_m=0\), so the unit \(U\)
at \(\sigma=0\), the gcd of \(W_*,U_0,U\), all singleton
cubes and \(\pi_*\ne0\) justify the divisions.

Now \(d\mathcal P_4+d^2\mathcal P_1\) is independent
through nine: comparing the two old \(t\)-reads makes
the square multiplier proportional to \(X-t\), and the
top cofactor then kills it by \(\sigma\ne0\). Thus it is
the entire seventh. The sixth through nine has rank
nine (seven scalar powers and the two independent
\(d,Cd\) contrasts at \(a,t\)). Row ten cannot repeat
an old (clock,cube) pair: then \(E_6,E_7\) on its actual
leading crop both have rank nine by the seventh shape,
an invariant plateau inconsistent with full \(E_{11}\).
Its clock \(y\) is proper.

Take three sixth marks \(V_i=p_i(C)\mathbf1-r_i(C)d-\eta_i d^2\)
zero through nine, as follows. Put \(r_0=(X-a)(X-t),r_1=Xr_0\),
\(\eta_0=\eta_1=0,\eta_2=U\). The affine \(r_2\) has
values \(-Ud_a,-Us_*\) at \(a,t\). Interpolate \(p_i\) on
\(0,S\) with zero at zero, value \(d_x r_i(x)+\eta_i d_x^2\)
at \(x\ne t\), and \(-\eta_i\pi_*\) at \(t\). This fits
all actual rows, including the early contrasts. Write
\(J_i=Jp_i,\ D_*=W_*\sigma B_m\), and
\[
 T_i=\sum_{x\in D}\omega_x(a)J_i(x)
                   \prod_{z\in D\setminus\{x\}}M(z),\qquad
 \Lambda_i(y)=-J_i(t)U-(y-t)(W_*T_i-J_i(t)U_0).
\]
For the genuine \(AV_i=J_i+dR_{i,4}+d^2 L_i\) with affine
\(L_i\), the old \(t\)-reads give \(L_i(t)=J_i(t)/\pi_*\)
and \(R_{i,4}(t)=-s_*L_i(t)\). Taking the top cofactor
of \(R_{i,4}\) gives \(D_*L_i(y)=\Lambda_i(y)\).

If \(y\) is \(t\) or \(a\), \(V_0,V_1\) vanish at ten,
so their actual advances vanish there. At that clock
each quadratic \(AV_i\) has three distinct roots (two
old cubes, then a new one). At \(t\) this forces the
two linear reads \(J_i(t)=0\), with nonzero determinant;
at \(a\) it forces \(\Lambda_i(a)=0\), with the two
degree-six homogeneous numerators coprime.

If \(y\in D\), let \(z=d_{10}\ne d_y\). Every earlier
\(V_i\)-input is zero, so the actual \(AV_i\) row is
\(A_{10,10}(V_i)_{10}\). Divide the genuine contrast
\(d_y-z\) to obtain
\[
 J_i(y)=d_y A_{10,10}(r_i(y)+\eta_i d_y)
       +\frac{d_y z}{D_*}\Lambda_i(y)+d_y A_{10,10}z\eta_i .
\]
Write \(v_i=r_i(y)+\eta_i d_y\), \(j_i=J_i(y)\), and put
\(c_0=v_0\Lambda_1-v_1\Lambda_0,\ c_1=j_0\Lambda_1-j_1\Lambda_0,\
c_2=v_0j_1-v_1j_0,\ c_3=\det[v,\Lambda,j]\).
Cofactors of the three columns \(v,\Lambda,(0,0,U)^{\mathsf T}\)
give the degree-twenty gate \(G=D_*U c_1c_2-d_y c_0 c_3=0\);
this cancels \(U\ne0\), not a potentially zero determinant.

**Exact normalization.** The factors below are proved over
the coefficient field before reduction. If \(\sigma=0\),
the five off-\(t\) cubes interpolate to a cubic \(Q_3\)
with \(Q_3(t)=-\Pi D_0\). Then \(U\pi_*=0\),
\(Us_*=UQ_3(t)\); \(r_2+UQ_3\) is a combination of
\(r_0,r_1\) (vanishes at \(a,t\)). So is \(p_2\), and
the third entries of \(v,\Lambda,j\) give \(c_3=0\).
Also \(D_*=0\), yielding the factor \(\sigma\).

At \(M(x)=0\), \(x\in D\), one has \(U=(x-t)U_0\),
\(U\pi_*=0\), \(Us_*=U s^\dagger\), with
\(s^\dagger=\Pi[\sigma-(x-t)D_0]/(x-t)\).
The off-\(x,t\) cubes together with \(s^\dagger\)
at \(t\) interpolate to a cubic \(Q_3\): their top
cofactor is
\(\sum_{z\ne x,t}(z-x)d_z/P'(z)+(t-x)s^\dagger/\Pi=0\).
Then \(r_2+UQ_3\) and \(p_2\) are again the same
combination of the first two. If \(x\ne y\), this
also holds for \(v,\Lambda,j\); \(c_3=D_*=0\) proves
the \(M(x)\) factor.

At \(x=y\) set \(\epsilon=M(y)\), \(B'=B_m/\epsilon\),
\(k=(y-t)W_*\omega_y(a)B'\). Isolate the \(y\)-summands:
\(\Lambda=-k j+\epsilon\Psi\), with \(\Psi\) linear
in the \(p_i\) for fixed \(M\). Thus
\(c_0=-k c_2+\epsilon c'_0\), \(c_1=\epsilon c'_1\),
\(c_3=\epsilon c'_3\), with \(c'_1=j_0\Psi_1-j_1\Psi_0\),
\(c'_3=\det[v,\Psi,j]\). Both \(D_*\) and \(d_y\)
have a factor \(\epsilon\). At \(\epsilon=0\) the third
entry of \(v\) differs from the above combination by
\(-UQ_3(y)\), so \(c'_3=UQ_3(y)c'_1\). The remaining
coefficient of \(G/\epsilon^2\) is
\[
  W_*B'Uc'_1c_2\{\sigma+(y-t)Q_3(y)/P'(y)\}=0,
\]
the bracket being the top cofactor of \((X-t)Q_3\).
Hence the multiplicity at \(y\) is at least three.
The distinct linear factors give \(\widetilde G
=G/[\sigma B_m M(y)^2]\) of degree thirteen. All
removed factors are nonzero at actual candidates.

At the split prime 100279, the leading coefficient is
a unit and the monic degree-thirteen quotient guards
\(U,\sigma,W_*,B_m,M(a)\). Adjoin an old \(t\)-cube
\(z_*\) by the monic quadratic \(z_*^2-s_*z_*+\pi_*=0\);
the cofactors above supply its coefficients. The true
first-three residual \(F_0\) now uses \(h_x=d_x\) off \(t\)
and \(h_t=z_*\). Its quadratic norm is coprime to
\(\widetilde G\) in all 14400 actual ordered roles, hence
is a unit in the finite-free algebra. Thus no actual
common root exists, eliminating the last branch.

Run the [shared replay](dirk14-six-proper-current-repeat-replay.py)
with `--physical-nine-closure`. Old modes retain their exact
bytes. The elementary mask counts are \(30,120,30\) and
the fixed-model and same-clock counts are thirty each. The
silent-row norm products at 100279 are
\([60642,25606,46427,90521]\), and the dependent-profile
denominator and residual products are
\([72149,24632]\), \([37736,7661]\). In the normalized
row-ten test the leading product is 99612 and the four
coprime groups are \([2400,2400,2400,7200]\) with
last-constant products \([69481,69481,69481,73090]\).
The monic proper-root split-place lift is as in §13.

### 18.10. A physical-ten receiver also needs an earlier copy

Keep the exact mask of §18. Suppose the first proper live row is
physical ten, at \(a\), and \(a\) is unique **through that row**.
It need not be unshared globally. In fact a dead copy of \(a\),
required by the mask, would then occur later and cannot contribute
to any of the following causal receiver tests.

The actual \(\beta=e_{10}^{\mathsf T}A\) integrates degree-six scalar
marks and kills genuine pures through grade six, since \(F_7^+\)
is dead. All six proper cardinal weights \(\omega_x\) on \(0,S\)
are nonzero. Thus the strict prefix is literal zero, the five
proper labels \(\Lambda=S\setminus\{a\}\), and exactly three
extra physical rows on those same labels, all with forward seed
one. The actual current diagonal is \(\omega_a\); the adjoint
row \(\mathfrak w=\beta A-\beta(aI-C)\) kills \(F_5^+\) and has
scalar pools \(\kappa/H'(x)\), where \(H=X(X-a)P_\Lambda\)
and \(\kappa=\omega_a^2H'(a)\ne0\) by the actual last column.
Both literal and current pure reads vanish. The paid cubic
moments give the five pools \(\Gamma/P_\Lambda'(x)\).

If \(\Gamma\ne0\), temporarily use the first-seed normalization of
§16.6. It carries both actual rows and genuine word flags, and
leaves just three zero-seed raw extras. The weighted clock mask
and the three-active grade-seven kernel of §16.1 then require
at least three and exclude exactly three raw cubic-active labels,
respectively. Only the actual pure-zero current and the strict
prefix enter these tests; they use neither a global unshared
clock nor the four-active check. Hence \(\Gamma=0\).

Now use the **original** unit-seeded prefix. The first proper
cube is nonzero and the first two proper stages are distinct by
§16.5. A nonzero cubic at any one of the five labels requires a
repeat there, since every singleton tap is nonzero and its pool
is zero. There are thus one, two, or three active labels. The
corresponding three-extra proofs of §§16.10, 16.9 and 16.7
apply to this exact forward bank: the same five proper
measurements, three actual extras, paid scalar/adjoint rows,
genuine sixth rank bound five and pure-zero current. No new
roles or arithmetic are needed; use the existing [Lobatto
replay](dirk14-twelve-dead-four-label-lobatto-replay.py) and
its unchanged [typed bank](dirk14-twelve-dead-leading-triple-replay.py).

Therefore the first proper live row, **if it is physical ten**,
repeats an earlier \(a\)-stage. This gives no restriction on its
actual diagonal in that repeated-current case.

### 18.11. Repeated physical ten: the compensated first-prefix test

Keep §18.10 but now suppose the actual live row ten repeats \(a\).
The eight dead rows before it contain all six proper clocks. Their
strict multiplicities, besides single copies, are \(a^3,t^3,a^2t^2\)
or \(t^2u^2\), with \(t,u\ne a\) distinct when both occur. We exclude
\(a^3\) if \(M\ne0\), and \(t^3,a^2t^2\) if \(\kappa M\ne0\).
Here \(M/P'\) is the actual \(\beta\)-cubic cofactor and \(\kappa/H'\)
the actual scalar \(\mathfrak w\)-cofactor of §18.5, with \(P=P_S\),
\(H=XP\). These are physical clock pools; the current adjoint read
\(A_{10,10}^2\) need not be the whole \(a\)-pool.

In both arguments, match \(q(C)d\) on **all ten actual rows** by a
scalar polynomial \(p\). Then \(V=p(C)\mathbf1-q(C)d\) and \(AV\)
are zero through ten, so the genuine pure \(z=AV-(Jp)(C)\mathbf1\)
has early reads \(-Jp(c_i)\). Its grade is at most one more than
\(\max(\deg p,3+\deg q)\). In particular \(Jp(a)=0\) for each
probe below, by the actual live seventh cleanliness. We use
the original physical coordinates and the true rooted \(d\odot d\).

**Only the current clock repeats, \(M\ne0\).** The singleton
\(x\in D=S\setminus\{a\}\) has \(d_x=M(x)/(\omega_x P'(x))\).
Some old \(a\)-cube is nonzero: otherwise \(M(a)=0\), and the
actual square test \(\beta(d\odot d)=0\) is the forbidden
masked square of §18.1 on \(D\). With \(q_j=(X-a)X^j\),
\(j=0,1\), use the degree-six interpolants \(p_j\) of §18.8,
zero at \(0,a\) and equal to \(q_j(x)d_x\) on \(D\). The
resulting two \(z_j\) are genuine sevenths with the scalar
prefix reads above.

The five columns \(d\mathcal P_4(C)\) are independent on the
prefix, since \(M\) gives at least five active clocks. If
\(z_j=dQ_4(C)\) there, the active \(a\)-cube gives \(Q_4(a)=0\).
The top cofactor on \(S\) gives \(G_j(M)=0\), for the component
quintic \(G_j\) of §18.8. If \(M\) has a root \(y\in D\), the
physical zero cube there gives \(Jp_j(y)=0\) instead; the
division-free \(G_j\) then vanishes because only its \(y\)-term
can survive. The two component quintics have no common
projective root. Thus six independent sevenths have prefix
reads affine in the physical \(d_i\) on the \(a\)-fibre.

On that fibre the affine read space, unrestricted on the six
singleton rows, has dimension eight and is already supplied
by the seven scalar cardinals plus \(d\) in \(E_6^+\). If
there are at least three \(a\)-cube values, \(d\odot d\) supplies
the remaining seventh direction outside the affine space.
Both \(E_6^+\) and \(E_7^+\) then restrict to the same
nine-dimensional space of quadratic reads at \(a\). With
only two values, if a true sixth has a nonaffine read, its
addition likewise fills the remaining direction and both
restrictions have rank nine and coincide. Either equality
makes that deficient causal crop invariant under \(A,C\),
contrary to full \(E_{11}^+\).

Otherwise the sixth reads are all affine at \(a\). The nonzero
physical row space \(W\), supported on \(a\) and killing
\(\mathbf1,d\), annihilates \(E_6^+\). For \(v\in W\), the true
\(\ell=vA\) thus kills \(E_5^+\), and its scalar pools are
\(\rho/H'\), by causality and the six scalar tests. Its
\(\ell(C-a)C^j d=0\), \(j=0,1\), give the same nonsingular
two-by-two mask of §18.1 against \(\rho M\). Hence \(\rho=0\).
All singleton taps of \(\ell\) vanish, and it still kills
\(\mathbf1,d\). Thus \(W\) is invariant under actual right
multiplication by \(A,C\) and kills all forward words,
again impossible.

**One other repeat, \(\kappa M\ne0\).** In either \(t^3\) or
\(a^2t^2\), put \(B=S\setminus\{a,t\}\) and
\(q=(X-a)(X-t)\). The scalar degree-six fit \(p\) is zero at
\(0,a,t\), and has \(p(x)=q(x)d_x\) at the four singletons
\(B\). The actual fifth test \(\mathfrak w q(C)d=0\) makes
\([X^6]p=0\). This is precisely the signed mask of §18.5:
it fixes \(M\) up to scale with no proper root and gives the
existing guards \(Jp(t),R(a)\ne0\), where \(R\in\mathcal P_3\)
interpolates \(Jp(x)/d_x\) on \(B\). The old \(t\)-cubes
cannot all agree, for otherwise the two tests masking only
\(a\) restore the nonsingular §18.1 system against \(M\).

Now the common probe \(z\) is a true sixth. In a prefix relation
\(dQ_4(C)+(\alpha+\gamma C)z=0\), two different \(t\)-reads
give \(Q_4(t)=0\), then \(\alpha+\gamma t=0\) by \(Jp(t)\ne0\).
An active old \(a\)-cube gives \(Q_4(a)=0\) since \(Jp(a)=0\).
The degree-four top cofactor at the six labels therefore
gives
\[
 0=\gamma\sum_{x\in B}\frac{(x-t)Jp(x)}{d_xP'(x)}
   =-\gamma R(a)/P_B(a).
\]
So \(d\mathcal P_4,z,Cz\) already fill the true seventh.
At each early clock every pure seventh read is affine in the
physical cube; the genuine rooted square permits at most
two distinct cube values there. The two repeated clocks
\(a,t\) both have exactly two. There are then nine distinct
early \((c_i,d_i)\) states, with a repeated state in the
physical triple. Scalar degree-six cardinals plus \(d\)
times an affine polynomial already give every function of
these states in \(E_6^+\). The whole \(E_7^+\) still reads
only these states, contradicting full \(E_{11}^+\) by the
same causal rank-nine plateau.

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
with \(\texttt{--physical-ten-repeated-current}\). The sole-\(a\)
six-role check reuses the literal \(G_0,G_1\) of the late-commutator
mode. Their degree-five leaders and Sylvester determinant have
products \([153,663,346]\) and \([12409,34177,19711]\) at
1237 and 100279, respectively. The leaders rule out infinity;
the split-place lift is as in §13. The one-other-repeat proof
uses only the unchanged §18.1/§18.5 guards (in particular the
existing \(Jp(t),R(a)\) products \(739,987\)), with no new roles.

The sole-\(a\) zero cubic cofactor, the one-other-repeat zero-pool
branches, and the \(t^2u^2\) inventory are not treated by this test.

### 18.12. Two off-current doubles at physical ten

Keep §18.11 with strict multiplicities \(t^2u^2\) and \(M\ne0\).
There is one old \(a\)-row and the live current \(a\)-row.
We exclude (i) a zero old \(a\)-cube, and (ii) \(\kappa\ne0\)
with both off-current pairs unequal and actual current diagonal
\(\delta=A_{10,10}=0\). In particular \(\kappa=0,\delta\ne0\)
falls under (i): the old raw \(a\)-tap of \(\mathfrak w\) is
\(-\delta^2\) by its zero pool, and the paid
\(\mathfrak w(C-t)(C-u)d=0\) isolates that old cube.

**Paid state plateau.** On a leading crop, prescribe a degree in \(d_i\)
at each fixed clock \(c_i\). If the actual \(E_g^+\) spans all these
fibrewise polynomial reads and the actual \(F_{g+1}^+\) lies there,
the \(E_g^+,E_{g+1}^+\) restrictions coincide: the scalar reads are
already included. Causal \(A,C\) preserve this space, contradicting
full \(E_{11}^+\) if it is proper. In particular, with seven clock
labels and at most two varying clocks of two levels each, a true
fifth scalar fit of degree six with nonzero leader pays the seven
cardinals, and \(d,Cd\) pay the remaining state contrasts. A
state-constant sixth then gives a plateau if a state repeats.

**Silent current fibre, beyond the off-doubles inventory.** On the
§18.1 crop through physical ten or eleven, suppose \(M\ne0\), every
\(a\)-cube is zero, and at most two labels vary. Then \(M=\eta(X-a)\)
with \(\eta\ne0\). At a constant \(x\in D=S\setminus\{a\}\) the common
cube is \(\eta K(x)\), \(K(x)=(x-a)/[\omega_xP'(x)]\). If none varies,
the true \(\beta(d\odot d)=0\) is the forbidden §18.1 masked square.

For the varied set \(T\), take \(q_j=X^j\prod_{t\in T}(X-t)\),
\(0\le j<|T|\), and the degree-six fit \(p_j\) of \(q_j(C)d\).
The fit has zeros at \(0,a,T\) and matches all actual inputs, including
the current diagonal. The compensated seventh
\(z_j=A(p_j(C)\mathbf1-q_j(C)d)-(Jp_j)(C)\mathbf1\) reads \(-Jp_j\).
In a relation with \(d\mathcal P_4\), each varying fibre first kills
the quartic multiplier at its label, then tests the \(z_j\)
coefficients by \(Jp_j(t)\). The unchanged one-/two-label matrix
below is nonsingular. With the five active labels in \(D\), this
gives \(5+|T|\) independent fibre-affine sevenths.

For two varying clocks these fill \(F_7^+\). The true \(d\odot d\)
must then be fibre-affine too, forcing two levels at each clock.
The seven scalar cardinals and \(d,Cd\) already fill those rank-nine
reads at six. For one varying clock \(t\) with at least three
levels, \(d\odot d\) completes the seventh instead. The seven
cardinals, \(d\), and \(d\odot d\) already fill its rank-nine space
of reads quadratic at \(t\) and constant elsewhere, even with
four levels at \(t\). Both give proper plateaus without needing
a repeated state. With just two levels at \(t\), the sixth fills
the rank-eight state space and the six independent state-constant
sevenths leave at most one direction outside it. If the sixth also
has that direction, the two restrictions coincide in rank nine.
Otherwise the same scalar guard gives the nonzero leader of the
true fifth fit of \((C-t)d\), so the paid state plateau applies.

This uses only the masked square of §18.1 and the 30/60 one-/two-label
guards below, for all \(\kappa,\delta\). It does
not cover an active old \(a\)-cube or three varying labels. Section
[18.32](#1832-a-unique-physical-eleven-current-needs-zero-cubic-pools)
separately uses the [§16.1 signed-mask replay](#161-nonzero-reflected-cubic-pools-force-equality)
for the unique current; neither that proof nor the replay changes.

**Both off-current contrasts with \(\kappa\ne0,\delta=0\).**
Put \(q=(X-t)(X-u)\), \(B=S\setminus\{t,u\}\) (includes \(a\)).
At \(\delta=0\) all four strict singleton cubes are
\(d_x=M(x)/(\omega_xP'(x))\). Fit \(p\in\mathcal P_6\) to
\(q(C)d\) on the **strict** prefix; \(p\) has value \(q(x)d_x\)
on \(B\), zero at \(0,t,u\). The potentially nonzero current
mismatch \(p(a)\) is invisible to \(\mathfrak w_{10}=\delta^2=0\).
The genuine \(\mathfrak w q(C)d=0\) makes \([X^6]p=0\):
\(M\) is a nonzero multiple of \(L_1-L_0X\) with
\[
 L_j=\sum_{x\in B}x^j/[\omega_x H'(x)P_B'(x)] .
\]
Here the exact \(L_0,M(a)\) guards earn an active old \(a\)-cube,
so there are three actual contrasts.

The true \(V=p(C)\mathbf1-q(C)d\in E_5^+\) is zero strictly
before ten and its advance has current read \(\delta V_{10}=0\).
The actual \(z=AV-(Jp)(C)\mathbf1\in F_6^+\) then pays all
five scalar-prefix sevenths
\[
\begin{array}{c|ccccc}
\text{column}&(C-a)q(C)d&C(C-a)q(C)d&z&Cz&Az+\Delta^+(Jp)\\
\text{read}&(X-a)p&X(X-a)p&-Jp&-XJp&-J^2p .
\end{array}
\]
In the first two the clock mask removes the current mismatch.
For the last use \(\deg Jp\le6\) and actual zero prefix of
\(z+(Jp)(C)\mathbf1\). These five reads are independent on
\(D\) by the exact determinant. Yet \(d\mathcal P_2\) already
gives three independent physical contrasts in the seventh,
so its scalar-prefix part has rank at most four. This is the
contradiction.

Use the unchanged shared helper with the new
[off-doubles replay mode](dirk14-six-proper-current-repeat-replay.py)
\(\texttt{--physical-ten-off-doubles}\). The first argument's
30/60 roles have products \([333,404,1013]\) at 1237 and
\([73153,8017,88659]\) at 100279 (one primitive, scalar guard,
and two-primitive determinant). The second argument's sixty
roles give \(L_0,M(a)\), and the five-read determinant products
\([405,968,1060]\), \([100201,5671,76729]\).
All are on the usual monic split-place lift of §13.
The genuinely three-contrast \(\delta\ne0\) case, all \(M=0\)
cases, and any other unlisted branch remain open here.

### 18.13. The reflected fifth and a free fourth cube

**Live-origin rank saturation.** In the six-proper mask of §18,
\(f_5^-=4\) forces at most five forward cubic labels, just as
in the dead-origin argument of §15.37. Only the endpoint
localization changes. For true \(v\in F_7^-\), multiply by the
degree-six hull \(Q(Y)\) of the proper reflected clocks,
\(Y=I-C\). This is a genuine grade-thirteen reverse pure and its
coordinate sum is zero. The literal reflected-origin read is
already zero; the only surviving possible read is the literal
forward origin at reflected unit, where \(Q(1)\ne0\). Thus it
vanishes. Degree-five cardinals then give zero **total** pool on
each proper fibre at grade at most twelve. With these physical
support and pool facts, the §15.37 block saturation and the
actual three-silent compensation apply without change.

In particular, in the three-contrast \(t^2u^2\) stage-ten case
with active old \(a\) and \(M\ne0\), a rank-four reflected
fifth requires a globally silent proper singleton at a root of
\(M\), other than \(a,t,u\). When \(M(a)=0\) this is impossible.
This does not exclude a rank-three reflected fifth.

**The true three-contrast prefix.** Keep the physical-ten
\(t^2u^2\) inventory of §18.12, with active old \(a\), unequal
cubes in each of the two other pairs, and \(\kappa M\ne0\).
The actual \(E_5^+\) crop is
\(\mathcal P_5(C)\mathbf1+d\mathcal P_2(C)\): these nine columns
are independent by the three physical contrasts and lie in the
nonzero \(\mathfrak w\)-kernel. Subtracting a genuine cubic
multiple from a fifth prefix therefore leaves scalar reads
\(p\in\mathcal P_5\), with \(p(0)=p(a)=0\). If nonzero, its true
sixth advances give \(p,Xp,Jp\) as scalar reads. Their space has
rank at most two: \(d\mathcal P_3\) has rank four and its scalar
part has rank at most one by the three contrasts.
Thus \(Jp=(\alpha+\gamma X)p\) as polynomials of degree at most
six on seven clocks. The first nonzero power at zero forces
\(\alpha=0\); comparison of coefficients makes \(p\) a monomial,
impossible at \(a\ne0\). The fifth crop is \(d\mathcal P_2\);
by actual clock advance its fourth crop is \(d\mathcal P_1\).

**One actual fourth comparison.** In all applications below the
first three proper clocks \(r,s,w\) avoid \(t,u\), hence are
physical rows two to four, and are active: a fifth-clean site
among these rows would have a zero marked input but a nonzero
proper primitive of the length-at-most-four hull through it.
Write their actual cubes as \(\eta h_z\), and \(c=d_r=r^3/6\),
so \(\eta=c/h_r\). The next proper row \(x\) is physical five,
at a new label. Use \(H_*=d_x/\eta\) for its actual cube.

Use the true leading moment solves of §18.5. With
\(m_z(j)=z^{j+1}/(j+1)\), scale the second row's positive-clock
taps by \(h_r\), and the third row's by \(h_rh_s\). Their right
sides are, respectively,
\[
 \bigl(h_rm_s(1),h_rm_s(2)+ch_s\bigr),\qquad
 \bigl(h_rh_sm_w(1),h_rh_sm_w(2)+ch_sh_w,
                    h_rh_sm_w(3)+c E_w^*h_w\bigr).
\]
Here \(E_z^*,Z_z^*\) interpolate the true affine
\(\Delta X^3/d,Ad/d\) ratios with scales \(h_s,h_rh_s\).
The actual leading \(Ad\) comparison gives \(R_0=0\):
if the third scaled taps are \(U_z\), then
\(R_0=\sum_z U_z h_z-Z_w^*h_w\). This is homogeneous cubic
in the three cube numerators. If just one numerator is a
parameter, the second taps and the third taps are affine
in it, the scaled \(Z_w^*\) at most quadratic, and \(R_0\)
is at most quadratic.

For the true fourth solve, interpolate the quadratic
\(\Delta X^4/d,ACd/d\) ratios from the same leading rows,
scaled by \(h_sh_w,h_rh_sh_w\) as in §18.5. Call these
\(F_x^*,Y_x^*\). The fourth taps \(K_z\), scaled by
\(h_rh_sh_w\), solve the actual four positive moments with
right sides
\[
 h_rh_sh_w m_x(1),\quad h_rh_sh_w m_x(2)+ch_sh_wH_*,\quad
 h_rh_sh_w m_x(3)+cE_x^*h_wH_*,\quad
 h_rh_sh_w m_x(4)+cF_x^*H_* .
\]
The true \(Ad,ACd\) equations are
\[
 R_1=\sum_zK_z h_z-Z_x^*h_wH_*=0,\qquad
 R_2=\sum_z zK_z h_z-Y_x^*H_*=0,\qquad h_x=H_* .
\]
All current diagonals are included and \(H_*\) is not divided.
Both equations are homogeneous degree four in the numerators.
Only the current term contributes \(H_*^2\), so writing
\(R_1=A_2H_*^2+A_1H_*+A_0,\ R_2-xR_1=L H_*+K\) gives the
necessary residual
\[
                    A_2K^2-A_1LK+A_0L^2=0 .
\]
This is \(L^2 R_1\) with \(LH_*=-K\); if \(L=0\), the
actual linear equation forces \(K=0\) instead. No division
or removal of a singular case is involved.

**Three guarded applications.** Put \(B=S\setminus\{a,t,u\}\).

* If \(M(a)\ne0\) and the first three proper clocks are exactly
  \(B\), normalize \(M/M(a)=1+m(X-a)\). Those three actual cube
  numerators are \([1+m(z-a)]/[\omega_zP'(z)]\). The fourth clock
  can be \(a,t,u\), with \(H_*\) completely free. The true \(R_0\)
  is cubic in \(m\); its degree-three leader is the nonzero
  all-\(B\) constant profile from \(M=X-a\), checked directly.
* If \(M(a)=0\) and the first three avoid \(t,u\), the active
  old \(a\)-cube forces its raw \(\beta\)-tap zero and the
  actual diagonal is \(\omega_a\). Put \(M=\eta(X-a)\),
  \(h_a=d_{\rm old\,a}/\eta=T\) and
  \(h_z=(z-a)/[\omega_zP'(z)]\) on \(B\). With \(a\) absent from
  the first three the old constant \(R_0\) check already
  contradicts them. Otherwise \(R_0\) is quadratic in \(T\).
  The fourth may be the remaining singleton or \(t,u\), all
  with free \(H_*\). There is no early square distinction.
* If \(f_5^-=4\) and the first three avoid \(t,u\), the saturation
  above gives a globally silent singleton \(y\in B\), and
  \(M=\eta(X-y)\). Its actual zero cube excludes it from the
  first three by the same marked fifth-clean test. Thus these
  rows are \(a,B\setminus\{y\}\); \(h_a=T\) and
  \(h_z=(z-y)/[\omega_zP'(z)]\) at the other two. The leading
  \(R_0(T)\) is quadratic. At fourth clock \(y\) use the true
  two equations with \(H_*=0\); at \(t,u\) use the free-cube
  residual.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-ten-fourth-cube}\) checks these three
applications at the good split prime 100279. Respectively the
three fourth-label counts are \([360,360,360]\),
\([1080,1080,1080]\), and \([1080,1080,1080]\). The first
two terminal gcd products are \([81278,66817,13735]\) and
\([65870,94708,33141]\), with cubic/quadratic leader products
\(75609,17281\). The rank-four consumer's terminal products,
split also by the leading position of \(a\), are
\((6868,6868,6868),(8201,8201,8201),(7092,7092,7092)\).
The checked leaders give the monic split lifts of §13;
all displayed gcds are units. These exclusions do not cover
early \(t,u\), zero pools, or the general rank-three case with
\(M(a)\ne0\) and \(a\) among the first three.

The [earlier ignored-tap square-cofactor proof](https://github.com/dzhang314/RKResearch/blob/d6410cf/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#L11986)
is pinned with its exact \(\texttt{--physical-ten-ignored-old-a}\)
mode unchanged; the second application above supersedes its
square-independence guard.

### 18.14. The first three proper clocks include an off-current double

In the genuine three-contrast \(t^2u^2\) inventory of §18.13
with \(\kappa M\ne0\), at least one of the first three proper clocks
is \(t\) or \(u\). The same section already handles \(M(a)=0\)
and the case where all three belong to \(B=S\setminus\{a,t,u\}\).
For the rest, they are \(a\) and two elements of \(B\), distinct
and active. At physical five the fourth proper clock \(x\) is
necessarily new, the unused singleton or \(t,u\). Put
\(\eta=M(a)\), \(M(X)=\eta[1+m(X-a)]\), \(d_0=d/\eta\),
\(T=(d_0)_{\rm old\,a}\) and \(h_z=(1+(z-a)m)/[\omega_zP'(z)]\)
on \(B\). The raw old-\(a\) relation gives
\(\delta=\omega_a-1/[P'(a)T]\), \(T\ne0\).

**Fourth singleton.** Insert the actual affine \(h_x\) in both
fourth comparisons \(R_1,R_2\) of §18.13. These and \(R_0\) have
\(T\)-degree at most two: the scaled second, third and fourth
taps are respectively linear, square-free bilinear and
square-free trilinear, and the remaining scaled \(Ad,ACd\)
terms have each exponent at most two. The two \(T\)-Sylvesters
\(\operatorname{Res}_T(R_0,R_j)\), \(j=1,2\), have degree at most
ten in \(m\) (total degrees \(3,4\), total \(T\)-index four).
For either leading singleton \(z\), put \(h_z=T=0\). Then
two of the three leading numerators are zero, so all scaled
third/fourth taps and the other residual terms vanish. Thus
both Sylvesters contain both linear factors \(1+(z-a)m\)
before reduction. They are nonzero at actual candidates, and
the two degree-eight quotients are coprime by the check below.

**An additional actual cut for fourth \(t,u\).** In this case leave
the fourth cube free and use the same \(W=A_2K^2-A_1LK+A_0 L^2\)
from §18.13. Its total degree is at most ten in \(m,T\), and its
\(T\)-degree is at most six. Set \(Q=(X-t)(X-u)\); interpolate the
strict input \(Q(C)d_0\) by \(p\in\mathcal P_6\), with \(p(a)=Q(a)T\).
The true \(V=p(C)\mathbf1-Q(C)d_0\) has zero strict reads, but
actual current read \(p(a)\). The actual \(\beta Q(C)d_0=0\)
and exact scalar row give \(Jp(a)=\delta p(a)\). Consequently
\(AV-(Jp)(C)\mathbf1+\delta Q(C)d_0\) has the scalar prefix
reads \((\delta-J)p\), including current.

Write \(D=S\setminus\{a\}\). The scalar prefix \(f\) of
\((C-a)Q(C)d_0\in F_6^+\) has reads
\(f_z=(z-a)Q(z)h_z\) on \(B\) and zero elsewhere.
For scalar reads zero at \(0,a\), let \(J\) act on the
degree-six fit on \(0,S\). By actual clock and primitive
advance, the scalar prefixes
\[
                K_7=[f,\ Xf,\ Jf,\ T(\delta-J)p]\quad\text{on }D
\]
are genuine sevenths. The \(Jf\) column is the true advance
minus the discrepancy of the fit, not the primitive of an
untruncated product. Let \(\ell\) be the signed maximal-minor
row of \(K_7\). If nonzero, its four scalar directions plus
the three physical contrasts from \(d\mathcal P_2\) give
prefix rank seven, so the full \(F_7^+\) restricts injectively.
The true sixth then has prefix rank five and its scalar
subspace has rank two, by the same contrast map. Such
scalar sixth reads \(h\) satisfy \(\omega h=0\) by the actual
current row, and \(h,Xh,Jh\) all lie in the scalar seventh
space. Thus \([\omega;\ell;\ell X;\ell J]\) has rank at most
three, also if \(\ell=0\). No square independence is needed.

This matrix kills \(f\) formally: the \(\omega\)-row is the top
cofactor of \((X-a)Q(X)[1+m(X-a)]\) of degree four, and the
other rows use \(K_7\). Hence its signed maximal minors are
proportional to \(f\), or zero. Because the linear \(f_z\) on
distinct \(B\) clocks are coprime, divide a fixed deletion
minor exactly by its \(f_z\), obtaining \(G\). Another
nonzero singleton \(f\)-read gives the same signed quotient,
so \(G=0\) at actual points even when the fixed \(f_z=0\).
The first three columns of \(K_7\) are linear and the last
quadratic in \(m,T\), since it equals
\((\omega_aT-1/P'(a))p-TJp\). Thus \(G\) has total degree at
most fourteen and \(T\)-degree at most six.

**Exact removal of the normalization factors.** At a leading
singleton root \(m=m_z\) of \(h_z\), setting \(T=0\) kills
the three first-four residuals for every fourth cube by the
two-zero argument above. Each coefficient of the free-fourth
elimination therefore vanishes, so \(W\in(T,m-m_z)^3\).
Also \(f,Xf,p|_D\) are now supported on the two surviving
singletons, hence \(p|_D\) is in the span of \(f,Xf\).
The last column of \(K_7\) there is \(-p/P'(a)\); every
\(\ell\)-entry vanishes. Its three determinant rows and
the alternative division by a nonzero singleton show
\(G\in(T,m-m_z)^3\). The tested \(\partial_T R_0(0,m_z)\ne0\)
gives a formal root \(T(m)\in(m-m_z)\mathbb K[[m-m_z]]\)
by coefficient recursion in the actual clock field.
Factor out its monic linear term: resultant multiplicativity
puts \([1+(z-a)m]^3\) in both \(\operatorname{Res}_T(R_0,W)\)
and \(\operatorname{Res}_T(R_0,G)\) before reduction.
The degree bounds in \(m\) are \(26,34\) before the
two removals and \(20,28\) after. Their exact degree
and coprime reduction contradict an actual \(m\).

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode `--physical-ten-early-away`. At split \(100279\), the fixed
fourth has \([360,360,360]\) roles by the position of \(a\),
each with two leaders and resultant product
\([49470,9491,86296]\). The doubled fourth has \([720,720,720]\)
roles, each with derivative, leader and gcd-constant products
\([65937,65937,23130,27019,80261]\). All divisions and the
proved removals lift in the ordered-root algebra as in §13.
The first-three cases containing \(t\) or \(u\), zero pools
and other strict multiplicities remain separate.

### 18.15. The three-contrast cubic cofactor has no singleton root

Keep the genuine \(t^2u^2\) three-contrast inventory of §18.13,
with \(\kappa M\ne0\). Then \(M\) cannot vanish at a singleton
\(y\in B=S\setminus\{a,t,u\}\), even when \(t\) or \(u\)
occurs among the first three proper clocks.

Suppose \(M(y)=0\), put \(E=B\setminus\{y\}\), \(W=\{t,u,y\}\),
and normalize \(d_0=d/M(a)\), \(T=(d_0)_{\rm old\,a}\).
Here \(M(a)\ne0\) and \(T\ne0\). The actual strict singleton
cubes are \(h_z=(z-y)/[(a-y)\omega_zP'(z)]\).
For \(Q=(X-t)(X-u)\) the scalar profiles of §18.14 apply
independently of the leading order: \(f_z=(z-a)Q(z)h_z\)
is supported on the two coordinates \(E\), and the strict fit
\(p=p_B+TQ(a)L_a\), where \(p_B\) is supported on \(E\).
Use the degree-six cardinal \(L_a\) on \(0,S\), and \(J\)
of degree-six fits, with the actual current compensation
of §18.14. On \(W\) the scalar seventh bank projects to
\(c=(Jf)|_W\) and \(-T[u+TQ(a)JL_a]|_W\), where
\(u=(Jp_B)|_W\). The tested determinant \([c,u,JL_a]\)
on \(W\) is nonzero, so these are independent for every
actual \(T\ne0\). Since \(f,Xf\) span \(E\), the scalar
sevenths have rank four and the three contrasts give
injective restriction of all \(F_7^+\) through ten.

Up to a nonzero scalar the signed minor row is
\(\ell=c\times(u+TQ(a)JL_a)\) on \(W\), zero on \(E\).
The four rows \([\omega;\ell;\ell X;\ell J]\)
kill the two true scalar sixth profiles, so have rank
at most three. Since all \(c\)-components are nonzero,
\(\ell\) cannot have support one; on support two
\(\{j,k\}\subset W\) it is proportional to \((c_k,-c_j)\).
Then \(\ell,\ell X\) are independent there and the
tested cross determinant of \(\omega,\ell J\) on the
complementary \(w\in W\) and one \(z\in E\) would give
rank four. Thus all three components are nonzero.

Let \(U_2\) interpolate the two actual \(d_0\)-cube sums on
\(a,t,u\). The **rooted sixth**
\(s=d_0\odot d_0-d_0U_2(C)\) is scalar through ten,
zero at \(0,a,y\), and reads minus the two cube products
at \(t,u\). Its true tests \(\ell s=\ell Xs=0\) now kill
both products. The remaining two \(s\)-reads are
proportional to \(f\) by \(\omega s=0\). This equality
of actual sixths lifts from the prefix by injective
\(F_7^+\), giving \(d_0\odot d_0=d_0R_3(C)\) globally.
Here \(R_3(a)=T\), \(R_3(z)=h_z\) on \(E\), and every
nonzero normalized cube equals \(R_3\) at its clock.

The first four physical proper rows are distinct:
an unequal repeat before the fourth distinct clock
would read the same nonzero primitive from the
degree-at-most-four actual hull of its available
clocks on both copies. This contradicts \(d\mathcal P_2\)
for that genuine fifth. The first three cubes are
nonzero by the same short hull. A zero fourth would
be genuinely fifth-clean. Its exact degree-four
cardinal row and \(Ad=ACd=0\) imply the checked third
row contradiction in §15.10 (840 roles, 90187).
This transfers on the same actual cyclic ratios and
local rows, as in §15.23. Thus all four are active
and \(y\) is absent. Their true model is
\[
 R_3(X)=I_2(X)+V(X-a)\prod_{z\in E}(X-z),
\]
where \(I_2\) interpolates the three known values
\(T,h_z\) and \(V\) is free.

Take \(G(T)\) as the deletion minor of
\([\omega;\ell;\ell X;\ell J]\) omitting one \(E\)
coordinate. It is a paid cubic gate with unit leader.
The signed minors are proportional to \(f\) formally
as in §18.14, so either \(E\) deletion gives the same
monic polynomial. The two \(E\)-choices for the
cross test also give equivalent nonvanishing since
\(\omega,\ell J\) annihilate the same nonzero \(f|_E\).
In the true first-three and fourth comparisons use
only \(R_0(T,V)=R_1(T,V)=0\). If the first three avoid
\(t,u\) use §18.13 or §18.14. Otherwise let \(k=1,2\)
count those clocks in the first three. The \(V\)-degree
of \(R_0\) is at most \(k+1\): \(V\) affects only the two
off-current cube numerators, each exponent is at most
two, and the total degree is at most three. Its
leading \(V\)-coefficient is affine in \(T\) for
\(k=1\), constant for \(k=2\).

Over the localized ordered-root algebra first make
\(G\) monic. In its actual cubic quotient the leading
\(V\)-coefficient of \(R_0\) is a unit, as checked by
the affine root evaluation or nonzero constant. Make
\(R_0\) monic there. The resulting algebra has rank
\(3(k+1)=6\) or \(9\). Multiplication by the genuine
fourth \(Ad\) residual \(R_1\) has unit determinant,
so a simultaneous actual \(T,V\) cannot send \(R_1\)
to zero. No separability of these two monic
polynomials, or division by a fourth cube, is assumed.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode `--physical-ten-singleton-root-norm` at \(100279\)
checks 180 scalar roles, with the three \(c\)-components,
\([c,u,JL_a]\), three two-support cross minors and
cubic leader products
\([4473,87669,97057,78391,78868,13955,66883,72620]\).
The \([6480,3240]\) leading-three roles give unit
\(R_0\)-leader products \([31256,95362]\); the two
choices of fourth clock yield \([12960,6480]\) unit
norms with products \([99117,740]\). The proved
polynomial degrees precede reduction, and the checked
units lift in the monic ordered-root algebra of §13.

In this exact inventory \(f_5^-=4\) is therefore
impossible: §18.13's saturation demands a globally
silent label, which cannot be \(a,t,u\); the actual
singleton cofactor puts its root on \(B\).
If \(M(a)=0\), all the other five labels would be
active as well as \(a\), already violating saturation.
Otherwise §18.13/§18.14 cover the early-away
rank-four alternatives and the present argument
covers the cases with early \(t,u\). Other affine
cofactors without a singleton root and other strict
inventories are not closed here.

### 18.16. The old \(a\)-tap is nonzero in the three-contrast chart

Keep the genuine three-contrast \(t^2u^2\) inventory of §18.13:
old \(a\) active, both off-current pairs unequal, and \(\kappa M\ne0\).
If its raw old-\(a\) tap is zero, then \(M(a)=0\). Write
\(M=\eta(X-a)\), \(d_0=d/\eta\), \(T=(d_0)_{\rm old\,a}\ne0\).
The true current diagonal is \(\delta=\omega_a\).
The three singleton numerators are
\(h_z=(z-a)/[\omega_zP'(z)]\) on \(B=S\setminus\{a,t,u\}\).
We exclude this case, not \(M\equiv0\) or \(\kappa=0\).

The strict first four physical proper clocks are distinct by
the short-hull argument of §18.15: before the fourth distinct
clock the same nonzero fifth discrepancy on an unequal
off-current repeat contradicts the true cyclic fifth.
The first three are cubic-active. If neither \(t,u\) appears
in those three, the \(M(a)=0\) line of §18.13 applies.

The true scalar seventh bank of §18.14 works with this
constant diagonal and no independent square:
\([f,Xf,Jf,(\delta-J)p]\), for the strict \(p\)-fit of
\(Q(C)d_0\), \(Q=(X-t)(X-u)\), and the scalar \(f\)-fit
of \((C-a)Q(C)d_0\). The true compensated fourth column
has zero current mismatch. Its signed minor row
\(\ell\) makes \([\omega;\ell;\ell X;\ell J]\) rank at
most three by the same genuine scalar sixth argument.
Take its minor \(G(T)\) omitting a fixed \(B\)-coordinate.
This is the old ignored-\(a\) cubic, up to sign:
if \(p_1\) fits \(XQ(C)d_0\), then \(f=p_1-ap\)
as degree-six fits, so
\((\delta-J)p_1-a(\delta-J)p=\delta f-Jf\).
The existing guard proves the constant and cubic leader
units, with products \(71998,45693\) at 100279.
In all following quotients \(G(T)\) is monic.

**Exactly one early off-current cube.** If there is only
one off-current clock among the four and old \(a\) is
absent, the four are that clock and all of \(B\).
Its free cube \(V\) is among the first three; fix the
actual fourth to its singleton value. The true
\(R_0,R_1,R_2\) in §18.13 have degree at most two in \(V\);
a guarded quadratic leader and gcd one exclude them.

Otherwise the other early clocks are either old \(a\)
and two singletons, or the fourth is the other
off-current clock. The true \(R_0\) for the only
early free cube \(V\) is quadratic, with leading
coefficient affine in \(T\). Its multiplication norm
is a unit in the cubic \(T\)-quotient. Make \(R_0\)
monic there, giving a rank-six quotient. When the
fourth is the old \(a\) or a singleton it is fixed
and the true \(R_1\) is a unit. When the fourth is
the other off-current clock, its cube is free and
the same division-free fourth residual
\(A_2K^2-A_1LK+A_0L^2\) is a unit. No division by
\(L\) is needed.

**Both early off-current cubes.** Let \(V,W\) be the two
true (nonzero) \(t,u\) cubes among the first three. The
fourth and the remaining leading cube are fixed by
\(B\) or \(T\). In \(V,W\) the cleared \(R_0,R_1,R_2\)
have total degree at most three: their taps are
square-free in the marked numerators, the fourth
cube is fixed in these two variables, and the
remaining model terms contain at most three early
factors. The separate exponents are at most two.
Hence \(V^2W,VW^2\) are their only cubic monomials.
The signed minors of their two coefficient rows
give a genuine quadratic combination. Its \(W^2\)
coefficient is a unit in the \(T\)-quotient, so write
the normalized equation \(W^2+Q_1(V)W+Q_0(V)=0\).
Reduce \(R_i\) to \(A_i(V)+W B_i(V)\) modulo this
quadratic; the degrees of \(A_i,B_i\) are at most
three and two. The two necessary residuals
\[
  A_0B_1-A_1B_0,\qquad A_0^2-Q_1 A_0B_0+Q_0B_0^2
\]
vanish, also when \(B_0=0\). Both are exactly
divisible by \(V\): at \(V=W=0\) two leading
numerators vanish, all three cleared residuals
vanish, hence \(Q_0(0)=A_i(0)=0\). This is an
identity before the residue calculation and \(V\)
is nonzero at an actual point. The first quotient
is quartic with unit leader in the cubic \(T\)
algebra. Normalize it there; multiplication by
the second quotient is a unit in the rank-twelve
algebra. Thus the true read is impossible.

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
option `--physical-ten-ignored-a-closure`. At split 100279
the fixed-fourth cases have \([720,720,720]\) roles with
leader/gcd products \([40801,92282],[40801,92282],
[40801,38096]\). The rank-six checks give
\([4320,2160,4320]\) roles (fixed singleton, fixed old
\(a\), free fourth) and unit leader/residual products
\([44569,73942],[22266,63641],[34432,20848]\).
The rank-twelve counts are \([1080,1080,2160]\) (old \(a\)
among first three, fourth, later), with three unit
products \([29121,66494,26926],[26532,57108,74557],
[70854,62859,87667]\). All quotient units lift in the
monic ordered-root algebra by §13. The old ignored-\(a\)
replay remains unchanged.

### 18.17. Six reflected cubic clocks are necessary

Keep the three-contrast physical-ten \(t^2u^2\) case of §18.13:
the old \(a\)-cube is active, both off-current pairs have unequal
actual cubes, and \(\kappa M\ne0\). By §§18.15–18.16,
\(M(a)\ne0\) and \(M\) has no root at the three other strict
singletons \(B=S\setminus\{a,t,u\}\). The actual reflected
cubic \(v=\Delta^-X^2\) must be active on **all six** proper
labels. This is a restriction on this exact chart, not its
exclusion or an unrestricted stage bound.

<a id="receiver-free-five-cubic-minimum"></a>

**At least five clocks.** The rank-four cut of §18.15 gives
\(f_5^-\le3\). The zero-, one- and two-cubic-label arguments
of §15.41 use only the true rank-three fifth budget and the
pinned seven nonzero seed clocks and literal zero: zero fails at the first nonzero
seeded clock; one fails by the typed §16.10 comparison;
two genuine fourth axes fit the first two seeded nondirty
hulls and give four independent fifths. No old receiver
hypothesis is used in these local arguments.

For three or four cubic labels, causally concentrate each
cube to its first nonzero read at that clock. This invertible
same-clock shear carries the seed, primitive and full opposite
word flag. It preserves the earliest nonzero seed on each
clock: if that seed follows the cubic head, the head seed
is zero. Original physical 19 and 18 are nonzero seeds on
distinct reflected proper clocks, which are also different
from the literal reflected origin. Their seeds are unchanged.

The true fourth and fifth are \(v\mathcal P_1(Y)\) and
\(v\mathcal P_2(Y)\), by the genuine powers and no plateau.
For the first nonzero seeded nondirty clock, its fifth
cleanliness needs at least three preceding distinct seeded
dirty axes, by the actual degree-four short hull. Exactly
three preceding axes fail the §15.10 first-clean check.
If four precede it, at most the third or fourth can have
zero seed, since 19 and 18 cannot be prematurely clean.
The §15.23 four-axis checks apply: every other interspersed
site before the first seeded clean read has zero seed, zero
cube and zero actual fourth/fifth reads. It supplies no
marked input. The possible seed-zero dirty axis is retained,
and its actual tap is canceled only in the typed
\(N(Y-\xi)v\) test. The existing proper/unit repeat and
distinct roles include these inventories. This transports
only the word flag; now return to original coordinates.

**Five clocks give a true single-clock sixth.** By the
§18.13 endpoint hull, all reverse sevenths have zero total
pool at each proper block and no endpoint read. For \(z\in
F_6^-\) the six dead pools \(\langle z,d_x\rangle\), with
\(d_x\) the forward cube on the dead fibre \(x\), lie on
the constant cofactor line by the five tests of cost
\(6+3+4\). They cannot vanish identically on \(F_6^-\).
Otherwise its clock-block images inject into the local
dead \(d_x^\perp\) by the zero total pools. These spaces
have total dimension six, and contain \(F_6^-+YF_6^-\)
of dimension at least six. Thus they are all paid in
\(F_7^-\), making each forward sixth locally a multiple of
\(d_x\). The rooted square forces all nonzero cubes to
agree on their clock. The §15.37 three-silent seventh
compensation applies: the first three distinct proper
silent clocks exist by the weighted proper rows, no unit
precedes their cut, and the degree-six hull gives at
least two independent silent seventh reads. There is room
for at most one, since the forward sixth and its clock
advance already span at least six with zero silent reads.

Take \(z\) with nonzero cofactor. With exactly five
reverse cubic labels, \(v\mathcal P_4(Y)\) pays their five
individual clock components. They have nonzero dead
restrictions by zero total pools and unique weighted mates.
Their common orthogonal on the dead coordinates is a
direct sum of dimension seven containing all six \(d_x\)'s.
The further true tests \(z,Yz\) are independent on these
six lines. Exactly one block summand has dimension two;
its surviving line gives an actual sixth \(e_\theta\) at
that clock. Therefore
\[
                  F_6^+=d\mathcal P_3(C)+\mathbb R e_\theta .
\]

Use the strict fit \(p\), scalar prefix \(f\), and
\(Q=(X-t)(X-u)\) of §18.14, with \(d_0=d/M(a)\) and
\(T=(d_0)_{\rm old\,a}\). If \(e_\theta\) were invisible
through ten, \(Ae_\theta\) would also be invisible by
causality and independent of it by full \(E_{11}^-\).
The whole seventh prefix would then equal the five
directions \(d\mathcal P_4\), whose scalar profiles vanish
on \(t,u\) by the physical contrasts. But the genuine
scalar seventh \(Jf\) cannot vanish at both: the two
reads have a nonsingular coefficient matrix in the
affine \(M\). Thus \(e_\theta\) is visible. The actual
\(\beta e_\theta=0\), the singleton taps and nonzero raw
old-\(a\) tap force \(\theta=t\) or \(u\).

Let \(\psi\) be the other off-current repeat. The actual
difference of \(e_\theta\)'s two early reads is nonzero,
else their common read would be killed by \(\beta\) and
\(\omega_\theta\ne0\). Normalize its contrast by the
\(d_0\)-contrast and subtract the genuine quadratic
multiple \(d_0(C-a)(C-\psi)/[(\theta-a)(\theta-\psi)]\).
Up to one common scale this is a true scalar sixth
through ten, zero at \(0,a\), with reads
\[
 H_x=(x-a)(x-\psi)\frac{1+m(x-a)}{\omega_x P'(x)},
 \qquad M(X)/M(a)=1+m(X-a).
\]
At \(\theta\) the formula follows from the actual
\(\beta\)-balance and the degree-three top cofactor in
the \(M\)-pools. The independently paid sixth
\((C-a)Q(C)d_0\) has prefix reads \(f=(X-\theta)H\).
Thus \(H,XH\) are sixth profiles and
\(H,XH,X^2H,JH,J(XH)\) are true scalar sevenths (using
degree-six fits for the two compensated primitives).

**One finite-free cut.** The last five columns have
zero determinant on \(D=S\setminus\{a\}\), since the
seventh also has three independent physical contrasts.
This gives a quintic \(G(m)\) with unit leader. In its
monic quotient \(JH(\psi)\) is a unit, so
\(K=[H,XH,X^2H,JH]\) has rank four, the first three
columns being independent already on \(B\).
Its signed minor row \(\ell\) kills the actual
\(T(\delta-J)p\) of §18.14. Using
\(p=p_B+TQ(a)L_a\), this is quadratic in \(T\) with
leader \(-Q(a)\ell\,JL_a\), a unit modulo \(G\).
Normalize both equations to give a rank-ten algebra.

The true rooted square is in
\(d_0\mathcal P_3+\mathbb R e_\theta\).
Outside \(\theta\) each active cube is the value of the
cubic interpolating \(T\) and the three singleton values.
The first four proper clocks are distinct and active by
§18.15. If neither off-current label is in the leading
three, §18.14 already excludes it. If \(\theta\) is
absent there, the actual leading \(R_0\) of §18.13 is
a unit in the rank-ten algebra. Otherwise the free
leading cube \(V\) at \(\theta\) makes \(R_0\) quadratic:
its degree bound and affine leader in \(m,T\) follow from
the same degree-three, individual-exponent-two formula.
This leader is a unit. After monic normalization the
rank-twenty quotient makes the true fourth \(Ad\)
residual \(R_1\) a unit, a contradiction.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
option \(\texttt{--physical-ten-reflected-five}\) checks
the strict visible-axis determinant in 60 roles (product
88659 at 100279). Its 120 scalar-bank roles give the
quintic leader/constant, \(JH(\psi)\) norm,
quadratic leader/constant norms and two normalized
off-current \(M\)-value norms
\([87987,49515,94583,772,23895,23693,40115]\).
The 4320 fixed leading roles have \(R_0\) norm product
89834. The new quadratic leaders have \([2400,2400,2400]\)
roles and products \([69957,69957,69957]\); the fourth
norms have \([7200,7200,7200]\) roles and products
\([83563,83563,83563]\). The pre-reduction degrees and
unit norms lift as in §13. This removes exactly five
reflected cubic labels in the stated case.

### 18.18. The surviving rooted square is independent

Keep the exact three-contrast physical-ten chart of §18.17.
Both cubic flags detect all six proper labels: for the forward
flag this is already true on the strict prefix. The dependent
rooted-square branch is impossible; the independent branch remains.

**The actual two-dimensional clock blocks.**

Write \(d_x,v_x\) for the restrictions of the cubes to the
physical dead fibre \(x\). The individual mixed pools
\(\langle v_x,d_x\rangle=0\) by grade \(3+3+5\), and \(v_x\ne0\)
because the reverse total pool is zero and there is a unique
weighted mate. Since \(d_x\ne0\), each fibre has at least two
dead rows, so all six are exactly doubled. In particular the
four later dead rows are one at each of \(a\) and the three
strict singletons \(B\).

Put \(D_0=\bigoplus_x\mathbb R d_x\) (the local directions
are algebraic, not separately asserted pure). The genuine
\(F_5^+\) is entirely dead, and the grade \(5+3+5\) pairings
give \(F_5^+\subset D_0\). The nonzero grade-six mixed
cofactor of §18.17 is independent of the count of reverse
cube labels: if it vanished, \(F_6^-+YF_6^-\) would saturate
all the local \(d_x^\perp\), giving the silent-seventh
contradiction there. Choose \(z\) with nonzero cofactor.
The tests \(z,Yz\) on \(D_0\) are independent. Thus
\(F_6^+\cap D_0=d\mathcal P_3(C)\) by the four actual
powers. Clock advance of a true fifth into this intersection
shows the global \(F_5^+=d\mathcal P_2(C)\), since a polynomial
of degree at most four on the six active labels is uniquely
determined. Likewise \(F_4^+=d\mathcal P_1(C)\).

The rooted square \(d^{\odot2}\) is a true sixth. Its six
mixed pools against \(v\) lie on the constant cofactor line
by grade \(6+3+4\). If zero, this square lies in \(D_0\), hence
equals \(dR(C)\) with \(\deg R\le3\). Suppose this holds.
Normalize \(d_0=d/M(a)\) and rename the cubic multiplier
accordingly. Write \(M(X)/M(a)=1+m(X-a)\),
\(T=(d_0)_{\rm old\,a}\). Every nonzero normalized cube is
the value of the unique cubic \(R\) with
\[
 R(a)=T,\qquad R(x)=\frac{1+m(x-a)}{\omega_xP'(x)}
                    \quad(x\in B).
\]
The first four proper physical clocks \(r,s,w,x\) are
distinct and active by the actual §§18.13/18.15 short-hull
and first-clean fourth test. If the first three avoid
\(t,u\), §18.14 already excludes. Otherwise their cubic
values are actual \(R\)-values, including a leading copy
at an off-current repeat.

**One projective first-four cut.**

Temporarily homogenize the model \(R\) in \((1,m,T)\).
The three true leading cube values \((q_r,q_s,q_w)\)
are independent linear coordinates on that coefficient
space, by the checked \(3\)-by-\(3\) determinant. Thus the
fourth value is a fixed linear form
\(H=\ell_r q_r+\ell_s q_s+\ell_w q_w\). If the other two
leading roles and \(x\) are the three singletons \(B\),
the corresponding \(\ell\) is exactly zero: those three
model forms are on the two-dimensional affine-\(M\) plane.
The exact guards verify every other coefficient is nonzero,
and no two of these typed zeros occur. These are numerical
roles, not new physical placements.

Keep the shared true \(F=R_0, G_j=R_j\ (j=1,2)\) of §18.13
with the actual fourth \(H\). They are homogeneous of degrees
\(3,4,4\) in the projective early cubes. Normalize \(q_r=1\)
and call the next two coordinates \(U,V\); both are nonzero
at actual candidates. \(F\) has \(V\)-degree at most two.
Each \(G_j\) has \(V\)-degree at most three, or two if
\(\ell_w=0\): at fixed \(q_r,q_s\), the scaled third taps
and \(F_w^*\) are affine in \(q_w\), the scaled \(ACd\)
comparison at the third is quadratic, and the fourth
taps are affine in \(q_w\) after removing terms with
\(H\), which multiply only affine-in-\(q_w\) factors.
These degree bounds do not divide by a cube or diagonal.

Put \(b_*=3\) (or \(2\) if \(\ell_w=0\)) and take the two
padded \((2,b_*)\) resultants in \(V\), denoted \(D_j(U)\).
Their degree is at most \(8+b_*\) before the following
exact removals. Indeed at infinity, setting \(q_s=1\)
and \(q_r=\epsilon\),
\[
  D_j(1/\epsilon)=\epsilon^{-8-b_*}
          \operatorname{Res}_V(F(\epsilon,1,V),G_j(\epsilon,1,V)).
\]
Here the homogeneous degrees contribute \(3b_*+8\)
and the change of the \(V\)-variable contributes \(2b_*\).

There is a simple \(V=0\) root of \(F\) at each of
\((q_r,q_s)=(1,0),(0,1)\); the two derivatives are checked
independently of the cubic model. At each of these formal
points \(G_j=0\) as well: with two leading cubes zero, the
scaled third/fourth terms in §18.13 have their indicated
zero factors. If the fourth form also vanishes at the
point (respectively \(\ell_r=0,\ell_s=0\)), \(G_j\) lies
in the square of the local two-variable ideal. In detail,
the product \(q_rq_sq_w\) then has order two, and every
other fourth scalar right-hand-side term includes \(H\)
times a factor of positive local order; the same holds
for the two subtraction terms. At either point the
scaled third taps and \(F_w^*,Y_w^*\) have positive local
order, so this statement includes the last scalar moment
and the sixth \(ACd\) comparison. Factor the corresponding
formal simple root of \(F\) in \(V\). Resultant multiplicativity
then gives at least one order, or two when \(H\) vanishes,
from evaluating \(G_j\) at this root. The zero-point factor
is \(U\), or \(U^2\) if \(\ell_r=0\); the infinity order
lowers the degree to ten, or to nine if \(\ell_s=0\) or
\(\ell_w=0\). The formulas are over the actual clock
field before modular reduction. Only nonzero physical
\(U\) is removed.

The two quotients have precisely the proved degrees and
are coprime by the split-place checks. Hence no true
first-four profile exists. This excludes \(d^{\odot2}\in
d\mathcal P_3(C)\).

**Exact replay.** In the [shared replay](dirk14-six-proper-current-repeat-replay.py),
use \(\texttt{--physical-ten-both-six-dependent-square}\). At \(100279\), the 120 leading clock roles give
simple-root derivative products \([85674,85674]\).
The scalar \(\omega P'\) product is 52439 and the 5760
leading model determinants give 41236. The four categories
(no zero, \(\ell_r=0,\ell_s=0,\ell_w=0\)) give counts
\([15120,720,720,720]\) and quotient leader/leader/resultant
products
\[
 [[94596,87544,96377],[50648,16826,79940],
   [20675,36665,79940],[18789,41036,17070]].
\]
All divisors in interpolation use only the guarded scalar
weights, nonzero node differences and these model
determinants; quotient degrees follow before reduction.
The checked units therefore lift in the split ordered-root
algebra of §13.

**What remains.** The actual mixed-square cofactor is
nonzero on every proper block. For its two dead cubes
\(d_1,d_2\), the local linear product is zero, and the
mixed-square pool is \(v_{\rm weighted}d_1d_2\), by the
zero total reverse pool. Thus both dead cubes are nonzero
and unequal, both reverse dead cubes are nonzero, and the
unique proper weighted mate also has nonzero reverse
cube. In particular the remaining chart has
\[
 F_6^+=d\mathcal P_3+\mathbb R d^{\odot2},\qquad
 F_7^+=d\mathcal P_4+d^{\odot2}\mathcal P_1.
\]
The latter sum is independent modulo \(D_0\) by the
nonzero mixed-square cofactor and its clock multiple.
Neither this independent-square branch nor any other
stage-ten inventory is excluded here.

### 18.19. The second proper receiver needs an actual retap

Keep the genuine both-six three-contrast physical-ten chart
of §§18.17–18.18, with \(M(a)\ne0\) and no root on the
singletons \(B=S\setminus\{a,t,u\}\). Write \(i(y)\) for the
unique weighted row at clock \(y\) and \(b\) for the second
proper weighted clock. In particular \(i(b)\ne11\).

More generally, the actual row at \(i(b)\) must tap a later
\(B\)-copy, or tap the later \(a\)-copy which itself taps an
earlier later \(B\)-copy. Thus \(i(b)\ge12\), and at \(i(b)=12\)
the sole intermediate stage is a \(B\)-copy with a nonzero
tap from the second receiver. No other placement or stage
bound is asserted. This uses both cubic flags, not the
independent-square restriction.

**The live cubic grid.**

The elementary argument works whenever the live-origin
six-proper geometry and seams hold, the true reflected fifth
is \(v\mathcal P_2(Y)\), and each actual dead cubic component
\(d_x\) is orthogonal to \(v\). They hold here by §§18.15–18.18.
On the doubled late fibres \(a,B\), the old forward cube is nonzero; the later
reverse cube must be nonzero by local orthogonality and
the nonzero dead restriction.

Put \(P=\prod_{x\in S}(X-x)\) and \(g=J(XP)\). The clock input
\(XP(C)\mathbf1\) is on the literal terminal alone, and its
column of \(A\) is zero by the tight border. Thus \(g(C)\mathbf1\)
is a true eighth up to sign. Over the proper nodes and the
terminal, \(g(y)\ne0\): if \(L\) is the shifted seventh Legendre
polynomial, \(P=L'/\operatorname{lc}(L')\) and
\((x(1-x)L')'=-56L\); hence \(g(y)=yL(y)/\operatorname{lc}(L')\)
there. At the literal origin \(g(0)=0\). Every true eighth
similarly has zero origin read and six zero weighted scalar
moments, so its weighted image is on the line of \(g\). Only
the eight actual weighted labels, with their nonzero weights,
are used in this rank statement.

For each weighted receiver \(y\), the six actual cubic inputs
\((A d_x)_{i(y)}\) have four zero moments in \(x\) by the genuine
\(d,Cd,C^2d,C^3d\) inputs and seventh cleanliness. Thus they are
\((A_y+B_y x)/P'(x)\); \(B_y=(AC^4d)_{i(y)}\), a true eighth,
equals \(\mu g(y)\). For each \(x\), the five moments in the
weighted variable \(y\) of \((A d_x)_{i(y)}\) vanish too:
\(A^{\mathsf T}C^j b\) has the reverse scalar model plus a true
fifth (or lower) for \(0\le j\le4\). The former is zero at
all dead sites, and the latter is locally along \(v\), hence
orthogonal to \(d_x\). The literal origin read is zero.
On the seven nonzero seeded labels these five moments have
kernel \(\langle g,yg\rangle\). Consequently \(A_y\) has
this form and, with actual constants independent of the labels,
\[
             (A d_x)_{i(y)}
               = \frac{g(y)(\alpha+\gamma y+\mu x)}{P'(x)} .
\]
This is a law for the correctly summed **cubic** input, not an
identification of the two physical scalar taps. It applies
also to \(d_0=d/M(a)\) by rescaling its constants.

**The projected actual receiver difference.**

Suppose neither direct nor two-step \(B\)-tap in the statement
is present. All true forward sevenths vanish at the weighted
rows of this live-origin mask. In particular the actual pooled
scalar row at a proper \(y\) is
\(\omega_{yx}=J L_x(y)\) with \(L_x\) the degree-six cardinal
on \(0,S\). Let
\[
 \lambda=\frac{e_{i(b)}^{\mathsf T}A}{g(b)}
              -\frac{e_{i(a)}^{\mathsf T}A}{g(a)},\qquad
 E_x=\frac{\omega_{bx}}{g(b)}-\frac{\omega_{ax}}{g(a)},\quad
 K_x=E_x/\omega_{ax}.
\]
The cubic grid gives \(\lambda d_{0,x}=D/P'(x)\) for one
constant \(D\), because its \(x\)-coefficient cancels.
For \(x\in B\) other than \(b\), the weighted mate is still
future and the later raw tap is zero by assumption. The old
singleton is the only input, so
\[
               K_x[1+m(x-a)]=D,\qquad
               M(X)/M(a)=1+m(X-a).
\]
If \(b=t\) or \(u\) this applies to all three \(B\) labels;
the three-row determinant \([K_x,(x-a)K_x,1]\) is a checked
unit (the replay uses the common rescale \(g(a)\)). If \(b\in
B\), the two other \(B\) labels fix \(m,D\); their linear
leader and \(D\) are checked units. No actual old or late
tap is replaced by a pool at \(a\) or \(b\).

In the latter case each term in \(\lambda F_7^+\) is a
normalized true eighth weighted read, so the difference is
zero by the live line. Subtract each numerical clock pool
of \(\lambda\) at its unique weighted mate; the subtracted
row also kills \(F_7^+\), and the result kills all scalar
columns by construction. The true seam gives a reflected
sixth. Divide it by \(D\), calling the column \(q\);
on the dead coordinates its mixed cofactor against \(d_0\)
is \(1/P'\). Denote its actual weighted proper reads by
\(q_x\). At every \(x\in B\) the late raw read is zero, and
the old cube and zero total pool give \(q_x=-\omega_{ax}/
[1+m(x-a)]\). The weighted mates of \(t,u\) are future,
so \(q_t=-E_t/D,\ q_u=-E_u/D\). The true \(q_a\) is kept
unknown and is never divided.

At the four later raws the restriction of \(v\mathcal P_3(Y)\)
is onto, by distinct labels and nonzero actual reverse cubes.
If \(s\), the late \(a\)-copy, has a nonzero \(q\)-read, clear
that single raw by the genuine degree-six multiple of \(v\)
that is cardinal at \(s\) and vanishes at the three \(B\)
clocks. This gives a raw-zero sixth \(q_0\); if there was no
raw read take \(q_0=q\). Its mixed cofactor is unchanged,
and \(q_0\) agrees with \(q\) at the weighted \(B\) sites.
The raw-zero true seventh is exactly the span of
\(q_0,Yq_0,vP_{\rm raw}(Y)\), where \(P_{\rm raw}\) is the
degree-four reflected hull of the four actual late raws.
Indeed its dimension is three (seventh rank seven minus four
raw reads), the two mixed cofactors are independent, and
the last column is a nonzero pure in their cofactor kernel.
Its weighted \(B\) traces are therefore affine times \(q_x\).

Let \(f\) be the degree-six fit of the **seed-normalized**
weighted \(q\)-reads through the actual reflected current
row \(i(a)\). The literal reflected origin has zero pure
read and is included. The match \(q=f(Y)b\) on that physical
crop can fail only at \(s\): all four dead seeds are zero
and the other three raw reads are zero. Thus the true
seventh \(Nq-\Delta^-f\), \(N=A^{\mathsf T}\), has on
the crop the reads of \(Jf(Y)b\) plus the genuine single
column \(N e_s q_s\), if present. If it is present, \(s\)
is strictly before \(i(b)\) in forward order. Hence the
column contributes no weighted \(B\)-read (all their
weighted sites are at or after \(i(b)\)). It contributes
no raw \(B\)-read by the stated absence of an actual
two-step tap. Any remaining diagonal read at \(s\) is
cleared by the same genuine cardinal, without changing the
weighted \(B\) trace. We have earned the affine condition
on the actual \(Jf\) reads, without assuming a zero
diagonal or omitting the current fit.

**A three-read contradiction without dividing by \(q_a\).**

On proper labels the weighted reflected cardinal matrix
is exactly \(\mathsf J_{xz}=\omega_{zx}\): take the reverse
degree-six cardinal for \(z\) on the literal origin and
the six proper seeded labels. The actual reflected seventh
has zero total clock pool. The only possible further seed
is at literal forward zero and its forward row of \(A\)
is zero. Therefore
\(b_x J L_{1-z}^{-}(1-x)=b_z\omega_{zx}\), as asserted
after seed normalization. No rooted reflected product
or ordinary reflected order is assumed.

The true \(Jf\) affine condition on \(B\) is
\[
 0=\sum_{x\in B}
      \frac{\sum_{z\in S}\omega_{zx}q_z}{q_x P_B'(x)} .
\]
The \(q_a\) term cancels **over the actual clock field**:
\(\omega_{ax}/q_x=-[1+m(x-a)]\) is affine. The remaining
sum is a checked unit in every ordered numerical role.
It is independent of the unknown actual diagonal at either
receiver.

**Exact replay.** Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
option \(\texttt{--physical-ten-cubic-grid-retap}\). The core \(g,\omega\) unit product is
16869 at \(100279\). For \(b=t,u\) the 120 products give
77163. For \(b\in B\) there are 180 roles and products
\([74065,23791,24242,17199,92261,65352,56350]\):
linear leader, \(D\), three \(M\)-reads, the remaining
sum, and the two other \(q\)-read product. All divisions
and split-place lifts are of these checked clock-field
coefficients, with no assumption on real roots of any
additional candidate polynomial.

### 18.20. The second proper receiver is at least thirteen

Keep the genuine both-six, independent-square three-contrast
physical-ten chart of §§18.17–18.19, with \(M(a)\ne0\) and
no singleton root. The second proper weighted row is at least
thirteen in this exact chart. No other inventory is excluded.

Suppose weighted \(b\) is physical twelve. Its sole
intermediate \(s=11\) is a later raw copy at some
\(\theta\in B\) with \(A_{12,s}\ne0\) by §18.19. Put
\(Z=\{t,u,\theta\}\). For notation call \(b\in Z\)
unmasked and \(b\in B\setminus\{\theta\}\) masked.
Both are treated below.

**A nonzero current mismatch pays the global commutator.**

Normalize \(d_0=d/M(a)\). Through physical eleven there
are four genuine pair contrasts, at \(a,t,u,\theta\).
The pair at \(a\) has its active old cube and the current
weighted zero cube; the three other pairs are the two
nonzero unequal dead cubes on their clocks. Interpolate
these four cube sums by a cubic \(R_3\). Then
\(z=d_0^{\odot2}-d_0R_3(C)\) is a true sixth with scalar
reads through eleven. Let \(p\) be the degree-six fit
on \(0,S\). We have \(p(0)=p(a)=0\) and
\[
                p(x)=-d_{0,x_1}d_{0,x_2}\ne0
                                \quad(x\in Z).
\]
At the actual weighted row twelve, \(z_{12}=0\);
the only possible scalar mismatch there is \(p(b)\).

**The mismatch cannot vanish.** In the unmasked case this
holds already by the three nonzero products. Otherwise
suppose \(p(b)=0\). Then \(z\) fits \(p(C)\mathbf1\)
through twelve, so \(p,Xp,Jp\) are genuine scalar
sevenths on that crop, the last by \(Az-\Delta^+p\).
There are five paired clocks with genuine differences
through twelve (the four above and old/current \(b\)).
The true \(d_0\mathcal P_4\) realizes five independent
physical contrasts, so at most two scalar seventh
directions exist. The first two \(p,Xp\) are independent
by the three nonzero \(p\)-reads on \(Z\); hence \(Jp\)
lies in their plane. Moreover \(Jp(a)=Jp(b)=0\) at the
actual weighted sites. On the four coordinates
\(S\setminus\{a,b\}\), the two known primitive rows
therefore give a two-dimensional kernel by the checked
two-column pivot. The two specified three-by-three
minors of \([p,Xp,Jp]\) are homogeneous binary cubics
in its free coordinates. Their padded Sylvester is a
unit over the split place, excluding every nonzero
\(p\). Thus \(p(b)\ne0\) also in the masked case.

**Strict reverse injectivity.** Through eleven the
contrast map on the actual \(F_6^+\) has rank four:
\(d_0\mathcal P_3\) independently sees the four pair
differences, and there are just four. The scalar
restriction kernel is exactly \(\mathbb R z\), since
\(F_6^+\) has dimension five and \(z\) has the nonzero
\(Z\)-reads above. At twelve \(p(b)\ne0\) makes this
last direction nonscalar as well. Thus \(F_6^+\) has
rank five on the prefix through twelve and intersects
the scalar subspace trivially there. The seven clock
polynomials through degree six are independent on
these seven actual labels, so \(E_6^+\) has full
**physical rank twelve** on this prefix. Any reflected
seventh zero on the strict reverse prefix before
\(r=1-b\) is supported in forward rows at most twelve;
it annihilates \(E_6^+\) by the true seam and is
therefore zero. This proves injectivity without an
assumed reverse-cubic read at a particular weighted slot.

Now the strict reverse prefix before \(r\) has literal
seeded zero, the four nonzero seeded proper labels
other than reflected \(a,b\), and three actual seed-zero
raws. Let \(H\) be \(Y\) times the hull of those four
seeded proper labels and \(g_-\) the reflected seed.
The entire \(H(Y)g_-\) input vanishes on the strict
prefix, so the genuine grade-seven commutator
\[
                     (YN-NY-N^2)H(Y)g_-
\]
is zero there and, by injectivity, globally. The current
read is \(-\delta_b^2 H(r)g_{-,r}\), with nonzero \(H(r)\)
and seed. Thus the actual \(A_{12,12}=\delta_b=0\).

We also need the intermediate diagonal. In forward
coordinates use \(L=CA-AC-A^2\) and the cubic-grid scalar
\(g=J(XP_S)\). The only nonzero proper seeded inputs
of \(H\) are at \(a,b\); their coefficients in \(g_-\)
are in ratio \(1/g(a):-1/g(b)\). Indeed the monic
reflected hull omitting only \(x\) has value
\(-(1-x)P_S'(x)\) at \(1-x\); multiplying by its
pinned weight gives \(1/[\operatorname{lc}(L_7')^2g(x)]\)
by the Legendre differential identity. Deleting the
other marked clock divides these values by \(b-a,a-b\).
Literal forward zero may contribute a seed but its
row in \(L\) is zero. Thus the global zero commutator
gives \(L_{12,\bullet}/g(b)=L_{10,\bullet}/g(a)\).
Its column eleven says
\((b-\theta-\delta_s-\delta_b)A_{12,11}=0\).
The actual tap is nonzero, so **\(\delta_s=b-\theta\)**.
Both diagonal conclusions precede their use below.

**Two affine multiplier tests on the same plane.**

Let \(c,d'\) be the labels of \(B\setminus\{\theta\}\).
Their later dead copies are still future at twelve.
If the weighted mate is future too, the old singleton
is the only source of its scalar pool. If its weighted
mate is the current \(b\), that actual coefficient is
\(\delta_b=0\), so the old singleton is still the only
source. Thus the cubic grid at these two labels gives
\[
 K_x[1+m(x-a)]={\rm constant}\quad(x=c,d'),\qquad
 K_x=\frac{\omega_{bx}/g(b)-\omega_{ax}/g(a)}{\omega_{ax}},
 \quad M(X)/M(a)=1+m(X-a).
\]
The checked leader fixes \(m\) uniformly. This uses
neither a future-column tap nor a nonzero current
diagonal of a masked receiver.

Since \(\delta_b=0\), \(Az-\Delta^+p\) reads the scalar
\(Jp\) through twelve even though \(p(b)\ne0\). Its sole
input mismatch at twelve contributes zero. Also the
genuine \( (C-b)z\) reads \((X-b)p\) there.
Consequently \(Jp(a)=Jp(b)=0\) and the actual normalized
row difference \(\lambda\) of §18.19 annihilates
\((C-b)z\) through twelve. The five proper \(p\)-reads
away from \(a\) lie in the kernel of three known rows
with columns
\[
 \bigl(\omega_{ax},\omega_{bx},
   (x-b)\{\omega_{bx}/g(b)-\omega_{ax}/g(a)\}\bigr)^{\mathsf T}.
\]
The minor on \(t,u,\theta\) is a checked unit (also
for masked \(b\)), leaving a projective line with
the two free reads at \(c,d'\).

Write \(P_Z=\prod_{x\in Z}(X-x)\). The true
independent-square seventh bank is
\(d_0\mathcal P_4+d_0^{\odot2}\mathcal P_1\). For the
seventh that reads \(Jp\), equal reads at both actual
dead sites of \(x\in Z\) make its affine square
multiplier \(Jp(x)/p(x)\), since \(p(x)\) is minus
their cube product. Therefore
\[
              \sum_{x\in Z}\frac{Jp(x)}{P_Z'(x)}
                      \prod_{y\in Z\setminus\{x\}}p(y)=0.
\]
This is a homogeneous binary cubic. In the unmasked
case the known \(Jp(b)=0\), with \(p(b)\ne0\), gives
instead the binary quadratic
\((x-b)p(x)Jp(y)-(y-b)p(y)Jp(x)=0\) on the other two
labels \(x,y\in Z\setminus\{b\}\). The cubic is retained
in the masked case.

For the second true multiplier, take the sixth
\(f_a=(C-a)(C-t)(C-u)d_0\), scalar through ten, and
its degree-six scalar fit \(p_a\) through that row.
Then \(Af_a-\Delta^+p_a\) is a genuine seventh.
At both actual sites of \(t,u\) it reads \(Jp_a\),
as it does at the old \(\theta\)-site. At stage eleven
its only correction is the actual current term
\[
  \delta_s(\theta-a)(\theta-t)(\theta-u)
             (d_{0,s}-d_{0,\mathrm{old}\,\theta}).
\]
Subtract the two read-per-cube ratios at \(\theta\);
the cubes are nonzero and unequal. The square
multiplier at \(\theta\) is
\([Jp_a(\theta)-\delta_s p_a(\theta)]/p(\theta)\).
Thus, with \(J^\sharp_x=Jp_a(x)-
\delta_s p_a(\theta)\mathbf1_{x=\theta}\), the
second homogeneous binary equation is the quadratic
\[
              \sum_{x\in Z}\frac{J^\sharp_x}{P_Z'(x)}
                       \prod_{y\in Z\setminus\{x\}}p(y)=0 .
\]
Both read comparisons use actual current diagonals.

**Exact replay.** Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
option \(\texttt{--physical-twelve-cubic-grid-closure}\). For the vanishing
current scalar test at \(100279\), all 30 ordered
\(a,b\) roles and all six choices of the two pivot
columns (180 checks) have pivot and padded cubic
Sylvester products \([80182,95794]\). The second
projective check has shared scalar-unit product 50968.
In \([360,180,360]\) roles, respectively \(b=t,u\),
\(b=\theta\), and masked \(b\), the products (leader
for \(m\), fixed three-column pivot, padded resultant,
normalized \(M\)-guards, marked primitive guards) are
\[
 [[62088,88634,97472,24260,91754],
   [74065,18516,67281,97824,85178],
   [28414,82704,88520,54739,74580]] .
\]
All homogeneous degrees follow before reduction,
and all divisions and Sylvester units lift in the
monic split ordered-root algebra of §13. Padded
homogeneous tests include infinity. Both the masked
and unmasked physical-twelve inventories are
excluded, with no conclusion about physical thirteen
or other stage-ten charts.

### 18.21. The two-triple placement at physical thirteen is impossible

Keep the genuine both-six independent-square three-contrast
chart of §§18.17–18.20. Suppose the second proper weighted row
\(b\) is thirteen, the two intermediates are the late \(a\)-copy
and the late \(\theta\)-copy for \(\theta\in B\), and
\(b\in Z=\{t,u,\theta\}\). Then the two triples through
thirteen are at \(a,b\). Both intermediate orders are excluded.
The one-triple and no-triple placements are not treated.

Write \(c,d'\) for \(B\setminus\{\theta\}\), \(P=P_S\), and
\(g=J(XP)\) as in §18.19. Both weighted mates and later raws
of \(c,d'\) are still future at thirteen. The two actual
old-singleton grid equations
\[
 K_x[1+m(x-a)]=D,\qquad
 K_x=\frac{\omega_{bx}/g(b)-\omega_{ax}/g(a)}{\omega_{ax}},
 \quad x=c,d'
\]
fix \(m,D\) by a checked unit. Define
\(f_a=(C-a)(C-t)(C-u)d_0\), \(d_0=d/M(a)\), and fit its
scalar reads through ten by \(p_a\). Write \(j_x=Jp_a(x)\),
and \(F_\theta^*=(\theta-a)(\theta-t)(\theta-u)\);
\(p_a(\theta)=F_\theta^* h\), with \(h\) the old normalized
\(\theta\)-cube.

**Two actual reflected profiles.** Let \(r,s\) be the two
unmasked strict seeded proper clocks in forward notation:
\(r=t,s=u\) if \(b=\theta\), otherwise \(r\) is the other
off-current clock and \(s=\theta\). Put \(\bar x=1-x\).
In the strict reverse crop before \(b\), take \(H=Y\)
times the four proper seeded clock hull and \(P_R\) the
quadratic hull of the actual raws at \(\bar c,\bar d'\).
The genuine raw-zero sixth is
\(\langle q_1,q_2,Yq_2\rangle\), where
\(q_1=\Delta^-H\) and \(q_2=vP_R(Y)\) is a true fifth.
Indeed the raw rank is two from \(v,Yv\); the strict
\(q_1\) seed reads \(-JH\) are nonzero at \(c,d'\),
where the \(q_2\) directions vanish, and those directions
are independent on the other two seeds.

Normalize products \(P_x=\Pi_x/\Pi_r\), where \(\Pi_x\)
is the product of the two dead normalized cubes at \(x\).
The actual mixed square gives \(v_{i(x)}\Pi_x=\rho/P'(x)\),
with \(\rho\ne0\). Thus the normalized \(q_2\) weighted
reads, up to one common scale, are \(F_x/P_x\) on \(Z\),
where \(F_x=(x-c)(x-d')/[b_xP'(x)]\). The true primitive
of the scalar fit of \(q_2\) through the strict crop
is earned in grade six by compensation (both raw seeds
and reads vanish). Its \(c,d'\) seed reads are
proportional to \(-JH\). With the cardinals \(L_x^-\)
at \(\bar x\) on the five strict seeded clocks this
fixes \(q_s=F_s/P_s=-A_rF_r/A_s\), where
\[
 A_x=\frac{JL_x^-(\bar c)}{JH(\bar c)}
       -\frac{JL_x^-(\bar d')}{JH(\bar d')}.
\]
All divisions here are checked uniformly.

**Actual forward multiplier and commutator.** The true
seventh \(Af_a-\Delta^+p_a\) has affine square multiplier
\(L_F\). Its common reads on the two dead copies at
\(t,u\) give \(L_F(x)=-j_x/\Pi_x\). At the late
\(\theta\)-copy only the current input mismatch matters
(the possible earlier late \(a\)-copy has none). The
actual two read-per-cube values yield
\(\Pi_\theta L_F(\theta)=\delta_\theta p_a(\theta)-j_\theta\).

The true reverse seventh \((YN-NY-N^2)H(Y)g_-\)
is supported in forward rows through thirteen.
Its six proper and origin scalar pools vanish.
Its four paid \(d_0P_3\) moments isolate the mixed
pools on the four contrast clocks \(a,t,u,\theta\);
the other labels are singletons on this support.
Thus on each doubled clock both actual reads vanish
by unequal cubes; only the two triples can support
the commutator. It is a common rescale of the actual
row difference \(L_{13,\bullet}/g(b)-L_{10,\bullet}/g(a)\)
for \(L=CA-AC-A^2\), by the marked-seed ratio of §18.20.
Hence when \(b\ne\theta\) we have \(L_{13,i_\theta}=0\).
When \(b=\theta\), write \(D_\theta\) for the late
normalized cube. The *local* zero scalar and \(d_0\)
pools on that triple give instead
\[
             (D_\theta-h)L_{13,i_\theta}
                    =h L_{13,13}=-h\,\delta_b^2 .
\]
This is an actual same-clock row identity, without
dividing by a diagonal or a commutator read.

**Late \(a\) first.** The true marked seventh vanishes
on the complete \(a\)-triple (there is no prior
\(\theta\) mismatch), so \(L_F(a)=0\). Consequently
\(\Pi_r L_F(X)=\nu(X-a)\) with
\(\nu=-j_r/(r-a)\). For \(b=\theta\), the already
fixed \(P_s\) fails \(-j_s=P_s\nu(s-a)\).
Otherwise \(P_b=-j_b/[\nu(b-a)]\) and the forward
multiplier fixes
\(\delta_\theta=(j_\theta+P_s\nu(\theta-a))/p_a(\theta)\).
The actual retap to the consecutive \(\theta\)-raw
is nonzero by §18.19; \(L_{13,i_\theta}=0\) then
fixes \(\delta_b=b-\theta-\delta_\theta\).
Fit the now known \(q_2\)-reads \(F_x/P_x\)
through the current \(b\) as well as the strict
seeds. The true compensated primitive remains
in the raw-zero sixth. Its \(q_1\) component is
fixed at \(c\), and its three remaining \(Z\)
reads must lie in \(\langle q_2,Yq_2\rangle\).
The actual three-read determinant, using current
\(q_1(b)=\delta_b H(\bar b)-JH(\bar b)\), is a unit.

**Late \(a\) last.** Use \(z=P_b\ne0\) and
\(U=z\delta_b\). At the three proper labels \(Z\),
\(q'_2=zq_2\) has normalized reads
\(zF_r,zq_s,F_b\). Its fit through the current seeded
row still pays a raw-zero sixth primitive; let \(J'\)
denote the primitive of that degree-five fit. Put
\(f_1=-JH\) on the reflected clock values. In the
three-read determinant use the rescaled \(zq_1\),
with current scalar \(z f_1(b)+UH(\bar b)\).
The third column after removing the \(q_1\) component
at \(c\) can be taken as
\(z f_1(c)J'q_2'-(J'q_2')_c\,zq_1\).
Divide the two strict rows \(r,s\) by their common
nonzero \(z\). The result is \(R(z,U)=0\).

Interpolate the actual pair cube sums at \(a,t,u,\theta\)
by \(R_3\). The sixth
\(\zeta=(d_0^2-d_0R_3(C))/\Pi_r\) has scalar fit \(p\)
through eleven, with \(p_a=p_0=0,\ p_x=-P_x\) on \(Z\).
Here \(p_x\) denotes a read of this fit, not the
earlier fit polynomial \(p_a\). At late \(a\)
let \(v_a=\zeta_{12}\) be its actual mismatch;
at current \(b\) the mismatch is \(-p_b\).
Writing \(U_0=A_{13,12}v_a\), the genuine weighted
test and \(\lambda(C-b)\zeta=0\) give
\[
 U_0=-U-Jp(b),\qquad
 Jp(a)=0,\qquad
 \sum_x E_x(x-b)p_x+(a-b)U_0/g(b)=0.
\]
The last equality keeps the actual late \(a\)-read
and drops only the current \(b\) mismatch by its
clock factor. The two-column pivot gives \(p_c,p_{d'}\)
affine in \(z,U\). The seventh \(A\zeta-\Delta^+p\)
has the common scalar \(Jp\) on the two dead sites
at each \(x\in Z\) (through eleven). Its square
multiplier is affine, so clearing the nonzero
products gives
\[
 Q(z,U)=\sum_{x\in Z}\frac{Jp(x)}{P_Z'(x)}
                        \prod_{y\in Z\setminus\{x\}}p_y=0 .
\]

Finally set \(\mathcal L(x)=\Pi_r L_F(x)\), recovered
from \(\mathcal L(t)=-j_t/P_t,\mathcal L(u)=-j_u/P_u\).
The actual forward \(\theta\)-read gives
\(\delta_\theta=[j_\theta+P_\theta\mathcal L(\theta)]/
p_a(\theta)\). At the late \(a\)-copy the same marked
seventh equates \(A_{12,11}F_\theta^*(D_\theta-h)\)
with \(v_a\mathcal L(a)\). Hence the actual
two-tap product times \(D_\theta-h\) is
\(U_0\mathcal L(a)/F_\theta^*\).
Put \(G=g(b)[M(\theta)/\{M(a)g(a)\}+D]/P'(\theta)
-\omega_{b\theta}h\). The grid gives
\(A_{13,11}(D_\theta-h)=G+\delta_b h\mathbf1_{b=\theta}\).
Multiplying the proper commutator equation by
\((D_\theta-h)z\) now gives the third condition:
\[
\begin{array}{ll}
 b\ne\theta: &G[(b-\theta)z-U-z\delta_\theta]
                          -U_0 z\mathcal L(a)/F_\theta^*=0,\\
 b=\theta: &-G(U+z\delta_\theta)-hU\delta_\theta
                          -U_0 z\mathcal L(a)/F_\theta^*=0 .
\end{array}
\]
In the second line the same-clock identity contributes
\(-h\delta_b^2\) on the right and the same term occurs
on the left; these cancel before clearing \(z\).
No square-diagonal value is divided.

In all three conditions the coefficient of \(U\)
has degree at most one in \(z\), and the constant
coefficient degree at most two. In the \(b\ne\theta\)
case \(z\delta_\theta\) is affine; in the \(b=\theta\)
case \(\mathcal L\) is fixed and \(\delta_\theta\)
is affine. The two minors eliminating \(U\) with
\(R\) as the common equation have degree at most
three with checked leaders and unit Sylvester.
This excludes the reverse intermediate order
without any case assuming a nonzero \(U\)-coefficient.

**Exact replay.** The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-thirteen-two-triples}\) uses
the same clock-field helpers as §18.20. At \(100279\),
the two role counts are \([360,180]\) for \(b=t,u\)
and \(b=\theta\). The shared product is 3034 and
the scalar/fit guards are
\[
 [[62088,24260,30354,983,15320,20073,6497],
  [74065,97824,10684,39295,32480,26322,38554]].
\]
The a-first terminal products are \([26509,29978]\);
the a-last pivot, degree-three leaders and Sylvester
products are
\[
 [[20073,40980,28352,74628],[26322,46684,2476,15161]].
\]
The bounds and identities precede reduction; all
units lift as in §13. No other physical-thirteen
inventory is excluded.

### 18.22. The one-triple placement at \(a\) is impossible

Keep the same exact three-contrast physical-ten chart as in
§§18.17–18.21. The two intermediate rows before the second
proper weighted \(b\) at physical thirteen are still the late
\(a\)-copy and the late \(\theta\)-copy, \(\theta\in B\).
Now \(b\in B\setminus\{\theta\}\), so the only triple through
thirteen is \(a\). Both intermediate orders are impossible.
Other one-triple and zero-triple placements are untreated.

Use \(d_0,\Pi_x,\lambda,g,E_x,K_x,H\) as in §§18.19–18.21.
Write \(c\) for the remaining \(B\) clock, \(Z=\{t,u,\theta\}\),
\(I=S\setminus\{c\}\), \(P=P_S\), and \(W_{yx}=\omega_{yx}\)
for the degree-six numerical scalar pools on \(0,S\).
Only old \(c\) is available at either receiver, so the cubic
grid gives \(D=K_cM_c\) with \(M_x=1+m(x-a)\).
At \(b\) only the old cube \(h_b=M_b/[W_{ab}P'(b)]\) contributes.
Retaining the actual current scalar tap gives
\[
 \delta_b=B_0/M_b,\qquad
 B_0=(W_{bb}-g(b)W_{ab}/g(a))M_b-g(b)W_{ab}D .
\]
At \(\theta\) the weighted mate is future. If \(h,d_\ell\)
are its old and late cubes and \(s\) is its physical late row,
\[
 A_{13,s}(d_\ell-h)=G,\quad
 G=g(b)(M_\theta/g(a)+D)/P'(\theta)-W_{b\theta}h,\quad
 h=M_\theta/[W_{a\theta}P'(\theta)].
\]

**The common reverse tests and actual commutator.**
The strict reverse seeded proper clocks are the reflections
of \(Z\cup\{c\}\), and the two raw clocks are the reflections
of \(b,c\). Use the same raw-zero sixth bank
\(\langle q_1,q_2,Yq_2\rangle\) as in §18.21, with
\(q_1=\Delta^-H\) and \(q_2=vP_{\rm raw}(Y)\) using their
quadratic hull. Its independence uses the nonzero
\(f_1(c)=-JH(1-c)\) and the three distinct \(q_2\) reads
on \(Z\). In seed-divided coordinates these reads are
\(q_x=F_x R_x\) up to a common scale, where
\[
 F_x=(x-b)(x-c)/[b_xP'(x)],\qquad R_x\ \propto\ 1/\Pi_x .
\]
Use \(J'q\) for the integral of the degree-five fit through
the actual current reverse \(b\), with zero values at \(b,c\)
and literal zero. The compensated \(Nq_2-\Delta^-({\rm fit})\)
is a true raw-zero sixth, with these \(J'q\) reads. Comparing
its \(q_1\) part at \(c,b\) and its remaining part on \(Z\)
gives
\[
 \begin{split}
 \mathcal R(q)
   &=M_b f_1(c)(J'q)_b
       -(M_b f_1(b)+B_0H(1-b))(J'q)_c=0,\\
 \mathcal D(q)
   &=\det_{x\in Z}
     [q_x,xq_x,f_1(c)(J'q)_x-f_1(x)(J'q)_c]=0 .
 \end{split}
\]
The term \(B_0H(1-b)\) retains the current primitive diagonal.

The true seventh \(w=(YN-NY-N^2)H(Y)g_-\), with the **actual** reflected seed \(g_-\), is zero on the strict reverse prefix because its entire input vanishes there. Thus it is supported in forward rows at most thirteen. Its scalar pools on \(0,S\) vanish by the seam. Only the five contrast clocks in \(I\) can have a nonzero mixed \(d_0\) pool, and the four paid \(d_0\mathcal P_3\) tests give mixed pools proportional to \(1/P_I'\). In forward notation \(w\) is a common nonzero multiple of \(L_{13,\bullet}/g(b)-L_{10,\bullet}/g(a)\), \(L=CA-AC-A^2\), by the exact seed ratio of §18.20. At \(b\) the pool is minus \(h_b\) times the weighted-current read, while at \(\theta\) it is \((d_\ell-h)\) times the late read. Since \(L_{13,13}=-\delta_b^2\), this gives the actual identity
\[
 (d_\ell-h)L_{13,s}=
     \frac{S_0B_0^2}{M_b},
 \qquad S_0=\frac{P_I'(b)}{P_I'(\theta)W_{ab}P'(b)} .
\]
The cofactor need not be nonzero. No zero current diagonal is assumed.

Let \(f\) be the degree-six scalar fit of \((C-a)(C-t)(C-u)d_0\) through ten, put \(j=Jf\), and \(F_\theta^*=(\theta-a)(\theta-t)(\theta-u)\). The genuine seventh obtained by advancing that sixth and subtracting \(\Delta^+ f\) has an **affine** square multiplier \(L_F\) in \(d_0\mathcal P_4+d_0^2\mathcal P_1\). At \(t,u\) the two equal reads \(j(x)\) give \(\Pi_x L_F(x)=-j(x)\). At the late \(\theta\) row there is only its own input mismatch, with correction \(\delta_\theta F_\theta^*(d_\ell-h)\); a preceding late \(a\) has zero marked input. Hence
\[
 \Pi_\theta L_F(\theta)=\delta_\theta f(\theta)-j(\theta).
\]
At the late \(a\) row the seventh is zero if this row comes first, and otherwise equals \(A_{12,11}F_\theta^*(d_\ell-h)\). Its reads at old and weighted \(a\) are zero since \(j(a)=0=f(a)\). All these are actual rooted-bank comparisons with the current coefficient retained.

**The late \(a\)-copy comes first.**

Then \(L_F(a)=0\). Its slope is nonzero because the affine functions \(j(t),j(u)\) have checked nonzero two-by-two coefficient determinant. Thus \(\Pi_x\ne0\) implies both \(j(t),j(u)\ne0\). The actual direct tap from thirteen to the late \(\theta\) row is nonzero by the retap theorem §18.19 (late \(a\) precedes \(\theta\)), so \(G\ne0\). The rows \(s=12\), thirteen are adjacent, and the commutator gives
\[
 \delta_\theta=N_\theta/(M_b G),\qquad
 N_\theta=[(b-\theta)M_b-B_0]G-S_0B_0^2 .
\]
Set \(U=j(\theta)M_bG-f(\theta)N_\theta\). Using \(L_F(X)=\nu(X-a)\), the three actual \(q\) reads can be scaled together to
\[
 q_t=(t-a)F_t j(u)U,\quad
 q_u=(u-a)F_u j(t)U,\quad
 q_\theta=(\theta-a)F_\theta M_bG\,j(t)j(u).
\]
The scaling is nonzero: \(U/M_bG=-\Pi_\theta\nu(\theta-a)\ne0\). The reverse tests become polynomials in \(m\), respectively of degree at most five and twelve, because every displayed \(q_x\) has degree at most four. Their padded Sylvester is a unit at every ordered residue role.

**The late \(a\)-copy comes last.**

Now the late \(\theta\) is eleven. Interpolate the true cube sums at \(a,t,u,\theta\) by a cubic \(R_3\), using \(d_{0,\mathrm{old}\,a}\) at \(a\), where the weighted cube is zero. Let \(\zeta=(d_0^2-d_0R_3(C))/\Pi_*\) be the true sixth for an arbitrary nonzero common normalization, and take \(R_x=\Pi_*/\Pi_x\) on \(Z\). Its scalar fit \(p\) through eleven has \(p(0)=p(a)=0,\ p_x=-1/R_x\) on \(Z\). Its only mismatches through thirteen are \(z_a=\zeta_{12}\) at late \(a\) and \(-p_b\) at weighted \(b\). With \(U_0=A_{13,12}z_a\), genuine \(A\zeta\) at the two weighted sites gives \(Jp(a)=0\) and \(U_0=\delta_b p_b-Jp(b)\). The true \(\lambda(C-b)\zeta=0\) gives
\[
 \sum_x (x-b)E_x p_x+(a-b)U_0/g(b)=0 .
\]
The \(b\) mismatch is masked by \(C-b\), but the late \(a\) mismatch is explicitly retained. Eliminate \(p_b\) from these equations using \(W_{ab}\) and the actual formula for \(\delta_b\). The coefficients at \(x\ne a,b\), up to a common nonzero factor, become \(W_{ax}[(x-a)K_x M_b-(b-a)D]\). In particular the \(c\) coefficient is exactly \(W_{ac}K_c(c-b)\) since \(D=K_cM_c\). Thus
\[
 p_c=-\frac{\sum_{x\in Z}W_{ax}[(x-a)K_x M_b-(b-a)D]p_x}
                  {W_{ac}K_c(c-b)},\qquad
 p_b=-\sum_{x\in Z\cup\{c\}}W_{ax}p_x/W_{ab}.
\]
The pivot is constant in \(m\), not an unchecked polynomial. Use the scaled \(\widehat p=R_tR_uR_\theta p\), so \(\widehat p_x=-\prod_{y\in Z\setminus\{x\}}R_y\) on \(Z\). Each fit coordinate is quadratic in \(R\), with coefficients affine in \(m\). The exact seventh \(A\zeta-\Delta^+p\) reads \(Jp\) at both physical dead sites of each clock in \(Z\), before any mismatch, so its affine square coefficient requires
\[
       \mathcal Q(R)=\sum_{x\in Z}
          R_x (J\widehat p)(x)/P_Z'(x)=0 .
\]

Put \(\mathcal L(X)=\Pi_* L_F(X)\), affine through the two reads \(\mathcal L(t)=-j(t)R_t,\ \mathcal L(u)=-j(u)R_u\). The actual late \(a\)-read of the marked seventh is \(z_a\mathcal L(a)\): its old \(a\) read is zero and the cubic coefficient at \(a\) is therefore \(-d_{0,\mathrm{old}\,a}L_F(a)\). By the actual earlier \(\theta\)-mismatch,
\[
 A_{13,12}A_{12,11}(d_\ell-h)
             =U_0\mathcal L(a)/F_\theta^* .
\]
No division by either physical tap or by \(z_a\) is used. Since \(s=11\), the true \(L_{13,11}\) has diagonal factor \(b-\theta-\delta_b-\delta_\theta\) times \(A_{13,11}\), minus this one two-step product before multiplication by \((d_\ell-h)\). Insert \(\delta_\theta f(\theta)R_\theta=j(\theta)R_\theta+\mathcal L(\theta)\) and the preceding commutator identity. Clearing only the known denominators gives the homogeneous cubic
\[
\begin{split}
 \mathcal C(R)&=
 G R_tR_u\{f(\theta)R_\theta[(b-\theta)M_b-B_0]
      -M_b[j(\theta)R_\theta+\mathcal L(\theta)]\}\\
 &\quad -(B_0\widehat p_b-M_b(J\widehat p)(b))
                   \mathcal L(a)f(\theta)/F_\theta^*
          -S_0 B_0^2 f(\theta)R_tR_uR_\theta=0 .
\end{split}
\]
This handles a zero as well as a nonzero two-step link.

**Exact elimination, including coordinate roots.**

Write \(\mathcal R(FR)=\alpha_t R_t+\alpha_uR_u+\alpha_\theta R_\theta\). Its three affine coefficients have checked nonzero leaders and pairwise distinct roots. If \(\alpha_i=0\) at the actual \(m\), choose the other coordinates \((R_j,R_k)=(\alpha_k,-\alpha_j)\) by rescaling and use the free affine coordinate \(R_i\). The cubics \(\mathcal D(FR),\mathcal Q(R)\) both vanish at the pure \(i\)-coordinate at infinity, so have affine degree at most two. Their padded quadratic resultant is a unit at the three actual coefficient roots. This also handles the pivot root; it does not exclude it by assuming \(\alpha_\theta\ne0\).

For the remaining values use
\[
 R_t=\alpha_\theta T,\quad R_u=\alpha_\theta V,\quad
 R_\theta=\ell=-\alpha_tT-\alpha_uV.
\]
The binary cubics \(\mathcal D^*=\mathcal D(FR)/\alpha_\theta\), \(\mathcal Q^*=\mathcal Q(R)/\alpha_\theta\), \(\mathcal C^*=\mathcal C(R)/\alpha_\theta^2\) are exact polynomial quotients. Indeed the determinant uses two distinct coordinate factors, each \(\widehat p\) term uses two distinct coordinates, and the commutator uses either \(R_tR_u\) or one such \(\widehat p\) and one factor \(\mathcal L\) supported on \(t,u\). Their coefficient degrees in \(m\) are at most \(2,3,5\): before substitution the respective bounds are \(0,1,4\) and the substitution adds at most three. Take the two binary resultants
\[
 A(m)=\operatorname{Res}_{T,V}(\mathcal D^*,\mathcal Q^*),
 \qquad B(m)=\operatorname{Res}_{T,V}(\mathcal D^*,\mathcal C^*).
\]
They have degrees at most fifteen and twenty-one.

Both have the **exact** factor \(\alpha_t\alpha_u\alpha_\theta^2\), for the following reasons. At either nonpivot coefficient root the substituted line contains the corresponding pure coordinate, where all three cubics vanish. At the pivot root work locally with uniformizer \(\pi=\alpha_\theta\) in the coefficient polynomial ring and with the independent linear coordinate \(\ell\) centered at that root's projective point. The same factor ledger above gives \(\mathcal D^*,\mathcal Q^*\in(\pi,\ell)^2\), \(\mathcal C^*\in(\pi,\ell)\). Thus for the first resultant the reduced forms share a double \(\ell\) factor, and the Sylvester corank at least two makes \(\pi^2\) divide the determinant. For the second, if the reduced \(\mathcal C^*\) also has a double root, use the same argument. Otherwise take the affine chart at \(\ell=0\): the simple root of \(\mathcal C^*\) lifts modulo \(\pi^2\) by the linear correction, and the lifted \(\ell\) is in \((\pi)\), so \(\mathcal D^*\) vanishes there modulo \(\pi^2\). Evaluation at this actual residue-ring root makes the resultant zero modulo \(\pi^2\). This proves the shared factor over the actual clock field, before modular reduction. The three distinct coordinate-root cases were checked separately above.

The analytic degree bounds, checked leaders, and monic division by the four exact root factors give a degree-eleven and a degree-seventeen quotient. Their Sylvester is a unit; no residual \(m\) is possible.

**Exact replay.** Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-thirteen-one-triple-at-a}\).
At the split \(100931\) the 360 unordered-\(t,u\) roles have
shared scalar products \(80284\) and \([12592,55786,43192]\);
the a-first affine guard, leaders and resultant give
\([91649,59529,2829,58583]\). The a-last quotient leaders
and resultant give \([62187,6815,1047]\), and the three
sets of 360 coordinate roots give \([44043,19010,16643]\).
The analytic degrees and exact common factors precede
reduction in the monic split ordered-root algebra of §13.

### 18.23. The second proper receiver is exactly fifteen

Keep the exact both-six, independent-square three-contrast
physical-ten chart of §§18.17–18.18, with \(M(a)\ne0\) and
no singleton root. The first proper receiver is \(a\) at
ten. We show the second is **fifteen**; this subsumes the
earlier placements excluded in §§18.20–18.22 only in this
same chart. No other physical-ten inventory is covered.

Use the reflected actual clock, primitive, seed and cube
\(Y,N,g_-,v\). The true word banks are \(F_4^-=v\mathcal P_1(Y)\),
\(F_5^-=v\mathcal P_2(Y)\), and every proper cube read is
nonzero, including at seedless raws. The literal reflected
origin is the nonzero-weight terminal, seeded at zero
with cube zero. The remote unit seed is literal forward
row one, absent before all the proper probes below. The
exact \(C^-(2)\) scalar moments apply; no reflected rooted
product is used.

We prove that the first raw needs **five** earlier proper
seeded stages. After the second proper forward receiver are
exactly four weighted proper stages and the weighted
terminal, so its physical index is at most fifteen. At any
smaller index there is also a later dead stage, giving a
strict reflected raw among only four proper seeds. Thus
the index is fifteen, stages \(15,\ldots,20\) are all
weighted, and the four late copies of \(a,B\) are the
actual intervening raws \(11,\ldots,14\).

**At most two earlier proper seeds.**

At a raw with fewer than two earlier proper seeds, the two actual moments at that row force the properly seeded taps to vanish (there are at most the two distinct scalar labels zero and one proper). Thus \(N Y^2g_-\) is zero there and the raw cube is zero, impossible.

Suppose the first raw of clock \(\tau\) follows the first two proper seeded clocks \(u,v_1\) and precedes the third \(w\). Write \(d_x\) for the **seed-divided** cube at a seeded \(x\), and \(L_e,L_4\) for the ratios of \(\Delta^-(Y^3)\), \(\Delta^-(Y^4)\) to the actual cube at any proper site. These are affine and quadratic by the stated banks. At the raw the two earlier proper seeded moments give
\[
       L_e(\tau)=u+v_1,\qquad
       L_4(\tau)=u^2+uv_1+v_1^2 .
\]
In detail, at a seedless row the first proper seed-weighted moment is zero; on the two nonzero labels the recurrence gives the cubic and quartic moments from the second moment by those factors. The origin contributes no positive power. No tap or raw diagonal enters these ratios. If another raw of distinct clock precedes \(w\), these two equal \(L_e\)-reads force \(L_e\) constant. But at the first proper \(u\), its actual \(C^-(2)\) diagonal is \(u/2\), and
\[
      d_u=u^3/6,\qquad L_e(u)=3u/2,\qquad L_4(u)=9u^2/5 .
\]
This would give \(v_1=u/2\), excluded by the pinned two-clock guard. Any other raw before \(w\) must therefore have the same clock \(\tau\); the crop argument below masks all of them.

If \(\tau=u,v_1\), the genuine \(\Delta^- P_3\), \(P_3=Y(Y-u)(Y-v_1)\), is zero at the raw but has nonzero \(-JP_3\) seed-divided read at its seeded mate; this contradicts the same-clock actual fourth model and the nonzero cubes. If \(\tau=w\), use instead \(P_4=P_3(Y-w)\) at the raw and at \(w\) and the true fifth model. The pinned primitive guards are nonzero in every tied case.

For distinct \(u,v_1,w,\tau\), \(L_e\) is now known from \(u,\tau\); the actual zero \(P_3\) input through \(v_1\) and zero \(YP_3\) input give
\[
 \begin{aligned}
 [L_e(v_1)-u-v_1]d_{v_1}&=-JP_3(v_1),\\
 L_4(v_1)&=(u+v_1)L_e(v_1)-uv_1-J(YP_3)(v_1)/d_{v_1}.
 \end{aligned}
\]
So all three necessary \(L_4\) nodes \(u,v_1,\tau\) are known. The true \(\Delta^-P_4\) at \(w\) gives
\[
   [L_4(w)-(u+v_1+w)L_e(w)+(uv_1+uw+v_1w)]d_w=-JP_4(w),
\]
using no read at any intervening seedless site as a scalar input. All denominators are guarded.

Let \(p\) be the degree-three fit of the three actual seed-divided cubes \(d_x\) and zero at literal zero. On the entire crop through \(w\), \((Y-\tau)v\) agrees with the scalar input \((Y-\tau)p(Y)g_-\): all raws there are at \(\tau\) and hence masked. Thus the genuine fifth
\[
 N[(Y-\tau)v]-\Delta^-[(Y-\tau)p]
\]
reads \(J[(Y-\tau)p](Y)g_-\) there. Its ratio to \(v\) is quadratic and zero at the active raw. At \(u,v_1,w\) the seed-divided ratios are \(J[(Y-\tau)p](x)/d_x\). Evaluating their actual quadratic interpolant at \(\tau\) is a checked unit in all 360 ordered roles, contradiction.

**Exactly three earlier proper seeds.**

Let \(U=\{u,v_1,w\}\) be the strict three proper seeded clocks before the first raw \(\tau\), and \(H=Y\prod_{x\in U}(Y-x)\). If \(\tau\in U\), the true fifth \(\Delta^-H\) is zero at the raw while its true seeded read at that clock is \(-JH\ne0\); again the same-clock fifth model contradicts this. Otherwise write \(r_x=1/d_x\) and \(\ell_x\) for the quadratic cardinals on \(U\). Because the actual input \(H(Y)g_-\) vanishes through the raw, the quadratic ratio of \(\Delta^-H\) yields
\[
              \sum_{x\in U}\ell_x(\tau)\,JH(x)\,r_x=0.
\]
Every coefficient is nonzero with the numerical guards. The three \(r_x\) thus lie on a projective line.

Again take \(p\) the degree-three fit on zero and the three strict seeds. The genuine fourth \(Nv-\Delta^-p\) has ratios \((Jp)(x)r_x\) at the three seeded sites, hence these are affine. At the first raw, the only actual input mismatch so far is its own \(v_\tau\). Both this fourth and \(N(Yv)-\Delta^-(Yp)\) retain the corresponding diagonal corrections, \(\delta_\tau v_\tau\) and \(\tau\delta_\tau v_\tau\). Their true fifth difference
\[
    N(Yv)-\Delta^-(Yp)-Y(Nv-\Delta^-p)
\]
has zero raw read, and its seed-divided values are \(-J^2p\) by integration by parts. Thus
\[
     \sum_{x\in U}\frac{(Jp)(x)r_x}{P_U'(x)}=0,\qquad
     \sum_{x\in U}\ell_x(\tau)(J^2p)(x)r_x=0 .
\]
The actual fit \(p\) is linear in \(1/r_x\). Multiply by the three nonzero \(r\)'s and impose the linear relation from \(\Delta^-H\); both equations are homogeneous binary cubics on that line. Their padded Sylvester is a checked unit in all sixty roles, with no assumed nonzero diagonal or affine-projective chart.

**Exactly four earlier proper seeds.**

Call the four chronological proper seeded clocks \(r,s,w,x\), and let the following first raw have clock \(\tau\). There are no preceding raw stages and the only other preceding seed is literal zero. Use uppercase \(U,V,W\) for the seeded ratios at \(s,w,x\), with \(h_r=1,h_s=U,h_w=V,h_x=W\); here \(h_y\) is the seed-divided cube at \(y\) divided by the seed-divided cube \(r^3/6\) at the first proper \(r\). All are nonzero. The corresponding common rescale of \(v\) is harmless. Let \(p_4\) be the degree-four scalar fit of these four values and zero at literal zero, and \(H_4=Y(Y-r)(Y-s)(Y-w)(Y-x)\). Write \(p_1=(Yp_4)\bmod H_4\), the exact degree-four fit of \(Yv\) through the four seeds.

Both
\[
       Nv-\Delta^-p_4,\qquad N(Yv)-\Delta^-p_1
\]
are genuine **fifths**: their primitive parts have grades four and five, and both scalar discrepancies have grade at most five. At seeded \(y\) their seed-divided reads are \(Jp_4(y)\) and \(Jp_1(y)\), while at the first raw their actual reads are \(\delta_\tau v_\tau\) and \(\tau\delta_\tau v_\tau\), since the only input mismatch through the raw is its own coordinate and its seed is zero. Their ratios to \(v\) are therefore two true quadratic polynomials whose values at \(\tau\) differ by the factor \(\tau\), **without dividing by the raw diagonal**.

If \(\tau\) is not among \(r,s,w,x\), interpolate the two ratio quadratics on \(r,s,w\), with cardinals \(\ell_y\) on those three clocks. The necessary linear-in-\(W\) equation is
\[
 T=T_0+T_1W
   =\sum_{y\in\{r,s,w\}}\ell_y(\tau)\,
      [Jp_1(y)-\tau Jp_4(y)]
        \prod_{z\in\{r,s,w\}\setminus\{y\}}h_z=0 .
\]
For a tie at any of the four seeded clocks, read the same ratio comparison at its **actual seeded mate** instead. Now use \(T=J(p_1-\tau p_4)(\tau)=0\) directly, dividing only by its nonzero seeded cube. Its coefficient of \(h_\tau\) vanishes identically: for the cardinal \(L_\tau\) on \(0,r,s,w,x\), \((Y-\tau)L_\tau\) is a scalar multiple of \(H_4\); its remainder is zero. In particular a tie at \(x\) gives an equation just in \(1,U,V\). For an early tie this direct \(T\) removes only the nonzero monomial \(UV,V,U\), respectively, relative to the interpolation form.

**Use the actual leading-four solver.**

The tracked \(\texttt{actual\_four}\) provider in the current-repeat replay applies word-for-word to these first four **seeded** rows. Use the seed-divided actual tap row (multiply the physical tap by source seed and divide by receiver seed); literal zero drops out of moments of positive degree. At the second proper, solve moments one and two using its cube, at the third moments one through three using the affine fourth profile, and at the fourth moments one through four using the quadratic fifth profile. These are unique Vandermonde rows: the physical current coordinate is included in each. Compute \(Nv\) and \(N(Yv)\) on those rows. The former must be affine times \(v\) and the latter quadratic times \(v\). This is exactly the solver previously used in §18.13 (but here no special old-cube model is imposed).

Call its necessary third relation \(F(U,V)=0\), fourth affine and quadratic residuals \(R_1,R_2\), with the actual fourth normalized cube \(W\) free. Use
\[
 R_1=A_0+A_1W+A_2W^2,\qquad
 R_2-xR_1=K+LW .
\]
The quadratic term cancels: only the actual current tap times its own cube can supply \(W^2\), and the \(Yv\) residual multiplies that term by its clock \(x\). For distinct or early-tied \(\tau\), necessary planar equations, with **no division by \(T_1\) or \(L\)**, are
\[
       F=0,\qquad G=KT_1-LT_0=0,\qquad
       Q=A_0T_1^2-A_1T_0T_1+A_2T_0^2=0 .
\]
For \(\tau=x\), solve the directly checked linear \(T=0\) for \(V\) affine in \(U\) (the \(V\)-coefficient is checked). On this line use
\(F=0\) and \(A_2K^2-A_1LK+A_0L^2=0\), the old fourth comparison without dividing by \(L\). Their degrees are at most three and ten; the padded resultant is a unit in all 360 chronological roles.

**Exact factors in the four other comparisons.**

Before setting \(h_r=1\), the leading solver is homogeneous in the first three cube variables. The third \(F\) has degree three and no single-variable cube monomial: the moment rows use \(h_rh_s\) and \((\alpha h_r+\beta h_s)h_w\), and the actual \(Nv\) comparison multiplies these by a cube or multiplies a quadratic in \(h_r,h_s\) by \(h_w\). In \(U,V\), \(F\) therefore has coordinate degrees at most two, no constant, and the coefficient guards are \([V]F(0,V)\ne0\) and \([U^2V]F\ne0\).

For clarity the fourth row's constant tap vector in \(W\) is a scalar multiple of \(h_rh_sh_w\); its linear tap vector is a squarefree quadratic in \(h_r,h_s,h_w\). In the explicit moment solve the latter uses \(h_sh_w,\ E_xh_w,\ F_x\), where \(E_x\) is linear in \(h_r,h_s\) and \(F_x\) is a linear combination of \(h_sh_w,\ F_sh_w,\ F_w\), with \(F_s\) linear in \(h_r,h_s\) and \(F_w\) squarefree quadratic. Hence the actual \(A_0,K\) early degrees are four, the \(A_1,L\) degrees three, the \(A_2\) degree two. The first four have coordinate degrees in \(U,V\) at most two; \(A_2\) has at most one. Their orders at \(U=V=0\) are at least two for \(A_0,K\) (the factor \(UV\)) and at least one for \(A_1,L,A_2\) by the same tap ledger. These are structural bounds, not conclusions from modular interpolation.

For distinct \(\tau\), \(T_0,T_1\) have homogeneous early degrees three and two, coordinate degrees at most two and one, and both vanish at \(U=V=0\). For early ties the corresponding degrees are one and zero, and \(T_0\) lacks the tied variable. This gives the table for \(G,Q\), listing the common coordinate bound when they agree; the two entries of the total and local order columns are for \(G,Q\) respectively:
\[
\begin{array}{c|c|c|c|c|c}
\tau &\deg_{U,V}G,\deg_{U,V}Q\text{ bounded by}
     &\deg_h(G,Q)&\operatorname{ord}_{(U,V)}(G,Q)
     &\text{resultant degree caps}&\text{exact removable }U\text{ powers}\\ \hline
\text{distinct}&(4,4),(5,5)&(6,8)&(2,3)&(14,18)&(2,3)\\
r &(3,3)&(4,4)&(2,2)&(10,10)&(2,2)\\
s &(2,3)&(4,4)&(1,1)&(9,9)&(1,1)\\
w &(3,2)&(4,4)&(1,1)&(9,9)&(1,1)
\end{array}
\]

Here the resultants eliminate \(V\) against \(F\). At \(U=0\), \(F\) has the **simple** \(V=0\) root by its first coefficient guard. The formal root through it has \(V=O(U)\); substitution into \(G,Q\) gives the displayed powers in the resultant by multiplicativity. At infinity, rescale \(U=1/\epsilon,\ V=z/\epsilon\) and homogenize by the listed early degrees. The rescaled \(F\) has the **simple** \(z=0\) root at \(\epsilon=0\) by \([U^2V]F\ne0\). For a comparison \(G_*\) with homogeneous degree \(d\), \(V\)-bound \(n\) and \(U\)-bound \(k\), its rescaled form vanishes to order at least \(d-k\) along that lifted root. The Sylvester scaling is
\[
  \operatorname{Res}_{z}(\epsilon^3 F(1/\epsilon,z/\epsilon),
                   \epsilon^d G_*(1/\epsilon,z/\epsilon))
   =\epsilon^{\,3n+2d-2n}\operatorname{Res}_V(F(1/\epsilon,V),G_*(1/\epsilon,V)).
\]
Thus the resultant degree cap is \(n+d+k\), exactly the table. This proves all removals before reduction. Only physically nonzero \(U\) is removed; no equation discards any possible finite \(V\).

**Exact replay.** The [shared replay](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-ten-second-proper-fifteen}\) checks
all probes at the split \(100931\), using the same actual-four
provider as §18.13. Tied early-read and half-clock guard
products are \([83775,8643,80917]\). The after-two ordered
roles give \(360/[80640,3770,53741,7037]/40922\), and the
after-three unordered triples give \(60/[99234,1]/17557\).
For exactly four earlier proper seeds, simple-root guards
are \([28433,28433]\); the distinct and four tied counts
are \([720,360,360,360,360]\) with products
\[
 [[39165,35317,92092],[31162,64075,743],[3815,97184,743],
   [73899,33925,23979],[73741,82399,24851]] .
\]
The last row gives the tied-fourth affine coefficient,
its substituted third leader and the padded resultant.
All degrees and exact factor removals precede reduction
in the monic split ordered-root algebra of §13. The result
is only the stated second-receiver chronology, not a
width gain or a claim of existence.

### 18.24. The remaining both-six physical-ten chart is impossible

Keep the exact real width-20, ordinary order-14, twelve-dead
six-proper live-origin mask. The first proper weighted row is
physical ten, in the genuine three-contrast \(t^2u^2\) case of
§§18.17–18.18: old \(a\) is active, both strict off-current
pairs are unequal, \(\kappa M\ne0\), \(M(a)\ne0\), and no
singleton is a root. Both actual cubics see all six proper
clocks and the rooted square is independent. Each proper
fibre has two dead rows with nonzero unequal normalized forward
cubes and one weighted mate. Section 18.23 now forces the
second proper receiver to physical fifteen. In reflection
there are therefore the literal origin, five proper seeds,
four consecutive proper raws at the late copies of \(a,B\),
then weighted \(a\), where \(B=S\setminus\{a,t,u\}\). The remote
unit seed is absent from these cuts. This remaining chart is
impossible; other real DIRK14 masks are not treated.

**Weighted trace and the dead sixth.**

Use \(d=d_0\) for the forward cube (divided by the nonzero \(M(a)\)) and \(v\) for the actual reflected cube, with reflected primitive \(N\), clock \(Y=I-C\) and seed \(g_-\). Let \(\Pi_x,\chi_x\) be the product and sum, respectively, of the two dead cube values at proper clock \(x\). The known block identities are
\[
 \langle v,d\rangle_x=0,\quad
 \langle v,d^2\rangle_x=v_{i(x)}\Pi_x=\rho/P_S'(x)\ne0 .
\]
The ordinary rooted product \(d^{\odot3}\) has grade nine. Its pairings with \(v,Yv\) vanish: expanding in \(C\), the primitive terms are \(b^{\mathsf T}(I-C)^2 A C^j d^{\odot3}\), \(j=0,1\), paid through actual order \(9+2+1+j+1\le14\). The other terms with \(b\) vanish pointwise since \(Bd=0\). Thus the local relation \(d^3=\chi_xd^2-\Pi_xd\) gives
\[
      \sum_{x\in S} x^j\chi_x/P_S'(x)=0,\quad j=0,1.
\]
On six distinct clocks these two independent cofactor rows kill exactly the evaluations of a cubic \(\chi\). Therefore the true forward sixth \(\zeta=d^2-\chi(C)d\) reads \(-\Pi_x\) at BOTH dead positions, and zero at all weighted sites.

Every \(f\in F_6^-\) has zero scalar pools on all eight clocks (the grade-six/seventh seam with the eight scalar columns). The paid pairings with \(\zeta,C\zeta\) give \(\sum \Pi_x f_{i(x)}=\sum x\Pi_x f_{i(x)}=0\). Consequently \(f_{i(x)}/v_{i(x)}\) has a **proper-weighted** cubic profile. Take a genuine reflected sixth with nonzero mixed \(d\) cofactor, already ensured by §§18.17–18.18, and subtract the matching \(v\mathcal P_3(Y)\) at proper weighted sites. The result also vanishes at the singleton endpoints by its scalar pools. In each proper block its two dead coordinates have sum zero. This line is identified by the nonzero mixed \(d\) cofactor, and \(v\odot d\) occupies the same line with mixed cofactor \(\rho/P_S'(x)\). Hence, as actual physical spaces,
\[
 z=v\odot d\in F_6^-,\qquad
 F_6^-=v\mathcal P_3+\mathbb R z,\qquad
 F_7^-=v\mathcal P_4+z\mathcal P_1 .
\]
The powers are paid clock advances, and independence follows from the six nonzero weighted \(v\)-reads and distinct active blocks. This uses no ordinary reflected order.

**A degree-twelve monic algebra for the first four seeded cubes.**

Write the first five proper reflected seeded clocks in chronological order as \(r,s,w,x,y\). Let \(h_i\) be the actual seed-divided reflected cube normalized by its first value \(r^3/6\); all are nonzero. Set \(h_r=1,h_s=U,h_w=V,h_x=W\). There are no raws before these seeds. Use the shared actual-four word solver of §§18.13 and 18.23 with these cubes. Seed-divided taps solve the actual positive-power moments, with the current physical coefficient included; the literal zero contributes nothing to those powers. The true fourth/fifth models give
\[
           F(U,V)=0,\qquad
           R_1=A_0+A_1 W+A_2 W^2=0,\qquad
           R_2-xR_1=K+LW=0 .
\]
Here \(F\) is the third \(Nv\) comparison, and the fourth comparisons are the actual \(Nv,N(Yv)\) reads in their affine and quadratic banks. The quadratic term cancels in \(R_2-xR_1\) at the actual fourth diagonal. Eliminate \(W\) without dividing by \(L\):
\[
       G=A_2K^2-A_1KL+A_0L^2=0.
\]
The fourth tap vector constant in \(W\) is scaled by \({\rm pre}=h_rh_sh_w\), so \(A_0={\rm pre}\,\widehat A_0\) and \(K={\rm pre}\,\widehat K\). Remove this physically nonzero **exact** factor before projection:
\[
 G^\flat=A_2\,{\rm pre}\,\widehat K^2
              +L(\widehat A_0 L-A_1\widehat K).
\]
The same moment ledger as §18.23 gives \(F\) homogeneous early degree three, coordinate \(U,V\) degrees at most two, no single-variable cube monomial; \(A_0,K\) have early degree four, \(A_1,L\) three and \(A_2\) two. The latter four-tap vector's linear part is a squarefree quadratic in the first three cubes. Therefore \(G^\flat\) has homogeneous early degree seven, coordinate \(U,V\) degrees at most five.

**Exact finite and reciprocal orders.** At \(U=0\) use the simple \(V=0\) formal branch of \(F\). At infinity set \(U=1/\epsilon,\ V=z_0/\epsilon\), rescaling early cubes to \((\epsilon,1,z_0)\); again \(F\) has the simple \(z_0=0\) branch. The relevant derivative coefficients are \([V]F(0,V)\) and \([U^2V]F\), both guarded. In either branch one of \(r,s\), call it \(j\), supplies the dominant cube and the other two early cube coordinates are \(O(\epsilon)\). The third scaled tap vector is \(O(\epsilon)\) by its moments. On \(F=0\), \(Y_w-jZ_w h_w=O(\epsilon^2)\): here \(Z_w h_w\) is the scaled third \(Nv\) comparison, and the \(N(Yv)-jNv\) terms at the other two labels both have a small cube. Similarly \(Y_s-jZ_s=O(\epsilon)\), and the affine \(Z\) shape interpolated on the same three clocks as the quadratic \(Y\) shape gives \(Y_x-jZ_x h_w=O(\epsilon^2)\). The constant fourth tap vector is \({\rm pre}\) times a fixed scalar vector with \({\rm pre}=O(\epsilon^2)\); the linear part is \(O(\epsilon)\). It follows directly that
\[
 \widehat K-(j-x)\widehat A_0=O(\epsilon),\qquad
 L-(j-x)A_1=O(\epsilon^2),\quad A_1,L,A_2=O(\epsilon).
\]
Thus \(G^\flat=O(\epsilon^3)\) **without dividing by a guessed local order of the lifted \(h_w\)**. At finite \(U=0\) this proves the exact \(U^3\) factor of the resultant. At infinity the Sylvester scaling exponent is \(3\cdot5+7\cdot2-2\cdot5=19\); the same order at least three gives degree at most sixteen.

**Exact leading-\(V\) factor.** Let \(F_2(U)=[V^2]F\), affine with nonzero constant and leader. In the fourth solver's leading \(V^2\) terms,
\[
 K_2=(w-x)(A_0)_2,\qquad
 L_2=(w-x)(A_1)_2-w\ell_w(x)F_2.
\]
Indeed the constant tap term by \(h_w\) dominates \(A_0,K\); in the linear fourth moment row the only extra \(V^2\) term in \(Y_x\) is the cardinal \(\ell_w(x)\) times the third \(N(Yv)\) leading term \(wF_2\). The coefficient \(V^6\) of \(G\) is \(L_2((A_0)_2L_2-(A_1)_2K_2)\), so at the root of \(F_2\) the leading coefficient of \(G^\flat\) in \(V\) vanishes too. The padded resultant therefore has this exact affine factor (common infinity). The [padded quotient](#padded-one-ghost-quotient) retains any **finite** common \(V\) at this old parameter: infinity is the known ghost, and \(U^3\) is a unit there by the checked nonzero constant of \(F_2\). The independently checked unit of \(F_2\) in the monic quotient below excludes that retained parameter.

Divide \(\operatorname{Res}_V(F,G^\flat)\) by the exact \(U^3\) and the monic leading-\(V\) factor. The checked degree-sixteen leader gives a monic degree-twelve polynomial \(\mathcal P(U)\) containing all actual profiles. Work in its finite-free coefficient algebra. The leading coefficient of \(F\) is a unit there; reduce \(G^\flat\) modulo the monic quadratic \(F\) in \(V\). The remainder \(A+B V\) has checked unit \(B\), so \(V=-A/B\). Likewise the actual fourth comparison gives \(W=-K/L\) with \(L\) a unit. These checks concern the whole degree-twelve quotient, not only known real roots.

**Recover the fifth seed, then remove the forward affine parameter.**

For any \(Q\in\mathcal P_2\), let \(p_Q\) be the **degree-five** fit of seed-divided \(Q(Y)v\) through the five proper seeds and literal zero. The true sixth \(N(Q(Y)v)-\Delta^-p_Q\) has seed-divided reads \(Jp_Q\) on the five proper seeds. Its weighted ratio \(E_Q=Jp_Q/h\) there is therefore cubic. Choose \(Q(Y)=Y-y\). As \(Q(y)=0\), the five \(Jp_Q\)-reads depend only on the four already recovered cubes, and the cubic cofactor equation on the five seed clocks gives a linear equation for \(h_y\):
\[
 h_y\sum_{i\in\{r,s,w,x\}}\frac{(Jp_Q)(i)}{h_i P_{\rm seed}'(i)}
                   +\frac{(Jp_Q)(y)}{P_{\rm seed}'(y)}=0 .
\]
Use the checked unit of its coefficient after clearing the four actual nonzero cubes. The inverse tests include \(U,V,W,h_y\); the literal first \(h_r=1\).

Normalize the actual weighted \(v\)-reads to \(v_{i(x)}=b_x h_{1-x}\), where \(b_x\) is the actual nonzero Lobatto weight. Up to the nonzero cofactor \(\rho\), the five corresponding products are \(1/[P_S'(x)b_x h_{1-x}]\). Write \(D_x\) for the **late** dead normalized cube at \(x\in\{a\}\cup B\) and \(\ell_x=\rho/D_x\). By the actual old singleton taps at receiver \(a\),
\[
    \ell_x=\frac{b_x h_{1-x}}{W_{ax}}[1+m(x-a)]\quad(x\in B).
\]
At \(a\), the true \(A\zeta\) read is zero at this weighted row. Its old \(a\) tap is \(1/[P_S'(a)d_{\rm old,a}]\), by the normalized old \(a\) cubic pool, and its other actual dead inputs have values \(-\Pi_x\) and pools \(W_{ax}\). Therefore
\[
     D_a=-P_S'(a)\sum_{x\ne a}W_{ax}\Pi_x .
\]
In the read formulas scale all \(\ell\) by \(D_a/\rho\), making \(\ell_a=1\). This scale is nonzero at any actual candidate; no modular inversion of it is used. These four scaled inverse cubes are affine in the one unknown \(m\).

Let \(\tau_1,\tau_2,\tau_3\) be the first three actual reflected raw clocks, and \(Q_j\) their first-\(j\) hull (\(j=2,3\)). For each use the genuine compensated \(N(Q_jv)-\Delta^-p_{Q_j}\). The degree-five fit through five seeds is legitimate for **both** probes; the compensated degrees are six and seven respectively. Its weighted ratio \(E_{Q_j}\) is degree at most three and four, respectively, with measured values \(Jp_{Q_j}/h\) on the seeds, as above. On the actual reverse crop through raw \(j\), the input \(Q_jv\) agrees with the scalar fit, because every previous raw and the current raw are masked. Thus the actual compensated read is zero at those raws. From the now-proved bases, this requires
\[
 \begin{split}
    &(E_{Q_2}\ell)(\tau_1)=(E_{Q_2}\ell)(\tau_2),\\
    &\sum_{i=1}^3 (E_{Q_3}\ell)(\tau_i)/
                   P_{\{\tau_1,\tau_2,\tau_3\}}'(\tau_i)=0 .
 \end{split}
\]
Here \(\ell(\tau)\) denotes the scaled inverse cube at its corresponding **forward** clock. The first has constant and the second affine surplus coefficient before multiplication by the inverse cube. These tests are actual raw-zero comparisons with no unearned statement of full reflected order, no erased physical diagonal and no later input. Each is linear in \(m\). Their two-by-two coefficient determinant is necessary, with no division by a coefficient of \(m\).

**Exact replay.** Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
option \(\texttt{--physical-ten-both-six-closure}\). It shares
the actual-four provider with §§18.13 and 18.23. At the split
\(100931\), the shared clock product is \(57393\). The 720
seeded orders give projection guards
\([79110,79110,38942,79110,79110]\) and
denominator norms \([4609,20377,33433,39154,1,1,99990,65470]\).
For each leading order there are twenty first-three raw sets
and the three choices of first pair inside each; the fourth
raw and \(t,u\) are not enumerated. The two groups (first
three excluding or including \(a\)) give \([21600,21600]\)
norms and products \([27871,93447]\). The [original replay](https://github.com/dzhang314/RKResearch/blob/be754c74ef50803ffce70e65f8e7346b55ab56ed/ai-generated/research/dirk14-six-proper-current-repeat-replay.py) with the same flag preserves its earlier separate finite-pivot and residual receipts. The analytic degrees
and exact factor removals precede reduction. All divisions
and final two-mask determinants lift in the monic split
ordered-root algebra of §13. This closes only the stated
remaining both-six chart, not an unrestricted stage count.

### 18.25. Zero cubic pools with one active old current copy

Keep the six-proper live-origin mask of §18, with first proper
receiver \(a\) at physical ten. Suppose \(M\equiv0\), and there is
exactly one strict old row at \(a\), with nonzero true cubic.
This slice is impossible; silent or multiple strict \(a\)-copies
are not covered.

Put \(D=S\setminus\{a\}\), \(H=X P_S\), and use the actual
\(\beta,\mathfrak w,\omega_x\) of §§18.5 and 18.10. Only a
repeated strict label in \(D\) can have a nonzero cubic, since
a singleton has its actual nonzero tap \(\omega_x\) and its
cubic pool is zero. There are two excess sites on \(D\), so
there are at most three active labels including \(a\).
The three paid \(\mathfrak w C^j d=0\), \(0\le j\le2\), separate
these labels. Both actual raw rows thus kill each active
cubic block, in particular the single active old \(a\)-read.
The two \(a\)-clock scalar pools now give the actual diagonal
\(\delta=\omega_a\) and \(\kappa=\delta^2 H'(a)\ne0\).

Causally concentrate every active block on its first nonzero
cubic, carrying its seed and both raw rows. The dirty axes
are ignored by both rows, including the one at clock \(a\).
The actual pure-zero receiver stays last, and all passive
strict proper sites stay on the five measured labels \(D\).
A seeded measurement can be chosen at every label by the
nonzero \(\omega_x\), leaving zero, one or two passive spares for
three, two or one dirty axes, respectively. The original
first two proper seeded reads stay available. A marked
scalar input on any selected physical prefix matches the
\(k\) dirty axes by a degree-at-most-\((k-1)\) clock multiple
of \(d\), using the actual carried seed even if it is zero.

For three axes, §16.7's signed Gram and §16.7a's
rank-one veto use only the proper measurements in \(D\).
If fifth measurements vanish,
the three seeded heads precede the first clean read; the
next clean read is a copy in \(D\) or a new singleton. The
typed copy and distinct integrals guard all proper head
roles, including a dirty head at \(a\). For two axes, the
only doubled passive fibre lies in \(D\), so both branches
of §16.9 use the same two word lifts \(d,Cd\), passive
rank floor and actual fourth/fifth primitive fits. For
one axis, the nonzero first proper cube makes the old
\(a\) the actual head; all three distinct non-axis reads
in the typed §16.10 test are available on \(D\). Both
spares are on \(D\), and the final passive last-column
test removes the dirty head, retaining the actual
receiver diagonal \(\omega_a\). Thus §§16.7, 16.9 and 16.10
exclude all three inventories with the shared replays.
No ordinary-product assertion after the causal changes is required.

### 18.26. The physical-ten receiver cannot have both cofactors nonzero

Keep the six-proper live-origin mask of §18. If the first
proper weighted row is physical ten, \(\kappa=0\) or the
affine cubic cofactor \(M=0\). This conclusion does not
eliminate the remaining zero-cofactor placements.

By §18.10 the current \(a\) repeats. Among the strict old
rows the extra multiplicities are \(a^3,t^3,a^2t^2,t^2u^2\).
Section 18.11 excludes the first three when
\(\kappa M\ne0\) (sole \(a\) needs only \(M\ne0\)).
In \(t^2u^2\), the old \(a\)-cube is active by §18.12.
If neither other pair has unequal cube reads,
\(\mathfrak w(C-a)C^jd=0\), \(j=0,1\), gives the
same checked two-by-two mask as §18.1: the common
cube on either pair uses its pooled \(\omega\) tap.
Thus \(M=0\), contradiction. With both pairs unequal,
§18.12 excludes zero current diagonal and
§§18.13–18.24 close the remaining genuine
three-contrast branch.

It remains that the \(t\)-pair is unequal and the \(u\)-pair
has equal cube reads. Use the one-repeat calculation of
§18.11 with \(B=S\setminus\{a,t\}\), which now includes
the equal pair at \(u\). The genuine fifth
\(f=(C-a)(C-t)d\) has scalar fit \(p\) on **all ten**
physical rows, zero at \(0,a,t\). At \(x\in B\) its
value is \((x-a)(x-t)M(x)/[\omega_xP'(x)]\),
including the two \(u\) rows: only their **sum** of
actual output taps is used. The genuine
\(\mathfrak w f=0\) kills \([X^6]p\); the same
§18.11 signed mask fixes \(M\) with no proper root.
Its unchanged guards give \(Jp(t)\ne0\) and \(R(a)\ne0\),
where \(R\) interpolates \(Jp(x)/d_x\) on \(B\).

Thus \(z=Af-\Delta^+p\) is a genuine sixth with
scalar reads \(Jp\) through ten. In a relation
\(dQ_4(C)+(\alpha+\gamma C)z=0\) on the prefix,
the two different \(t\)-cubes force \(Q_4(t)=0\)
and \(\alpha+\gamma t=0\). At \(a\) the old active
cube and \(Jp(a)=0\) give \(Q_4(a)=0\). The top
divided difference on \(S\) gives
\[
 0=\gamma\sum_{x\in B}\frac{(x-t)Jp(x)}{d_xP'(x)}
   =-\gamma R(a)/P_B(a).
\]
All six labels are cubic-active, so this makes
the five \(d\mathcal P_4\) directions and \(z,Cz\)
a basis of the seventh prefix. Every read is constant
on each actual \((c_i,d_i)\) state. There are nine
states: seven labels, with exactly the two contrasts
at \(a,t\). The scalar cardinals and \(d,Cd\) already
span their functions in \(E_6^+\). Therefore the
sixth and seventh prefix spaces coincide; the causal
advances make this plateau permanent, contradicting
full \(E_{11}^+\). This uses the existing §18.11
guards only; no new replay is required.

### 18.26a. The zero-adjoint receiver needs two varying strict labels

Keep the six-proper live-origin width-twenty mask of §18,
first proper weighted row at ten, and \(M\ne0\).
A strict label is *varying* if its actual pre-ten cubic values
differ, including a difference from zero. All old \(a\)-cubes
cannot be zero, for either adjoint cofactor. If \(\kappa=0\),
there must be two varying strict labels. After §18.11 excludes
\(a^3\), the remaining strict inventories are \(a^2t^2\)
with both labels varying or \(t^2u^2\) with both off-current
labels varying. In the latter, §18.12 gives
\(\delta=0,\ M(a)\ne0\), not in the former. Nothing here
excludes \(M=0\) or changes the unrestricted bound.

**No old \(a\)-cube.** Section 18.10 earns an earlier \(a\)-copy.
Of the three excess proper reads through ten, that copy spends
one, so at most two off-current labels can vary. The
[§18.12 silent-current argument](#1812-two-off-current-doubles-at-physical-ten)
therefore applies for either adjoint cofactor.

**A strict contrast and a true sixth.** Assume now
\(\kappa=0\); let \(\tau\) be the one varying clock, or
choose \(\tau=a\) if none varies. On every old \(x\ne\tau\)
the uniform cube is \(h_x=M(x)/[\omega_xP'(x)]\).
If \(\tau\ne a\), the true \(\mathfrak w(C-\tau)d=0\)
isolates \(-\delta^2(a-\tau)d_{\rm old,a}\) since the old
\(a\)-cube is common and nonzero and the current is cubic-zero.
Thus \(\delta=0\) before using the formula at \(a\).
In the uniform case the same conclusion follows from
\(\mathfrak w d=0\).

Let \(q_j=(X-\tau)X^j\), \(j=0,1\), and let \(p_j\) be
its cubic-mark fit on \(0,S\) using \(h_x\), zero at
\(0,\tau\). Write \(F_j^*=[X^6]p_j\). These are the
actual §18.8 or §18.9 coefficients as \(\tau=a\) or not.
They cannot both vanish: that would give \(R=F_1^*=0\)
in §18.8, or \(W_*=F_0^*=0\) in §18.9's silent cut,
both guarded. The combination
\[
 p=F_1^*p_0-F_0^*p_1,\quad q=F_1^*q_0-F_0^*q_1,\quad
 V=p(C)\mathbf1-q(C)d\in E_5^+
\]
vanishes strictly before ten. It matches current as well
when \(\tau=a\); otherwise the zero actual diagonal makes
\(AV\) vanish there despite a possible scalar mismatch.
Thus \(AV=Jp(C)\mathbf1+f_6\) with \(f_6\in F_6^+\) is
zero through ten, and \(Jp(a)=0\) also follows from the
actual \(\beta\) rule on this fit.

If there are at most two \(\tau\)-levels, the strict
nine rows have at most eight states. A state-constant
sixth contradicts the paid state plateau of §18.12 on
this strict crop, using whichever \(q_j(C)d\) has \(F_j^*\ne0\).
In particular an independent square supplies the whole
state-constant sixth \(d\mathcal P_3+\mathbb R d^2\).
In the uniform case independence is §18.4's nonsingular
six-label square Gram, with all six cubes nonzero by its
masked-square checks.

**Removing the other sixth direction.** For \(\tau\ne a\),
if \(AV=Jp+d r_3\) on the actual prefix with \(r_3(\tau)=0\)
and \(r_3\) cubic, then \(r_3(a)=0\) by the active old
\(a\). Provided \(Jp(\tau)=0\), §18.9's two cleared
cofactors give \(U_0=U=W_*=0\), impossible. If a remaining
\(M\)-value at \(y\) vanishes, the actual row equation gives
\(Jp(y)=0\), and only its term survives after clearing;
no cube at that root is divided.

Three distinct strict levels can now occur only in \(t^3\).
They give two unequal nonzero cubes and thus the actual
\(d\mathcal P_3,d^2\) sixth basis. The quadratic identity
for \(AV\) at three levels kills the square coefficient,
\(Jp(t)\), and \(r_3(t)\); use the preceding cut.

Otherwise the square is dependent, \(d^2=dQ_3(C)\), and
the varying clock has just the levels \(0,h_\tau\ne0\).
If \(F_5^+\subset d\mathcal P_3\) but is not \(d\mathcal P_2\),
then \(F_6^+=d\mathcal P_4\) by advance on at least five
active clocks, already state-constant. If a fifth \(z\)
lies outside \(d\mathcal P_3\), it completes the sixth
basis. Unless the sixth is state-constant, \(z\) distinguishes
a strict equal-state pair. In \(AV=Jp+d r_3+\nu z\) that
pair forces \(\nu=0\); the two \(\tau\)-levels then force
\(Jp(\tau)=r_3(\tau)=0\). For \(\tau\ne a\) use the
\(U_0,U\) cut. For \(\tau=a\), §18.8's cleared coefficient
\(R\) vanishes. If all off-\(a\) cubes are active, dependence
makes \(F_1^*=0\) by the cubic \(Q_3\); otherwise an actual
old root \(y\) gives \(Jp(y)=0\), hence \(H_y=R=0\) by
the same single-term rule. Both are guarded in §18.8.

In the remaining \(F_5^+=d\mathcal P_2\) case, clock
advance gives \(F_4^+=d\mathcal P_1\). The masked-square
guard prevents \(M(\tau)=0\), since then the \(\tau\)
square pool \(h_\tau M(\tau)/P'(\tau)\) is zero. The square
test fixes \(h_\tau=-\sum_{x\ne\tau}\omega_x h_x^2/
[M(\tau)/P'(\tau)]\). Either \(M\) has a root \(y\ne\tau\)
and is proportional to \(X-y\), or the five active
off-\(\tau\) cubes lie on \(Q_3\), giving the linear
condition \(\sum_{x\ne\tau}(x-\tau)h_x/P'(x)=0\).
These are the two fixed §18.9 dependent-square models,
including \(\tau=a\). The first three distinct proper
labels are active by the actual fifth-clean short hull.
Any intervening repeat is also active and has the same
cube as its mate by dependence. Thus the positive
moments and actual \(Ad,\Delta X^3\) in the first-three
test use the summed taps, including the current diagonal.
The existing 4320/10800 \(F_0\) tests exclude both models.

No new replay is required. The [same shared runner](dirk14-six-proper-current-repeat-replay.py)
provides the old §18.12 gates via \(\texttt{--physical-ten-off-doubles}\),
the §18.8 gates via \(\texttt{--physical-nine-late-commutator}\),
and the §18.9 gates via \(\texttt{--physical-nine-closure}\).
The equal-state and early distinct-label arguments use actual
coordinates, not a folded tableau.

### 18.26b. The varying old-current pair cannot include one zero cube

Keep the \(\kappa=0,\ M\ne0\) branch of §18.26a with
strict \(a^2t^2\) and both strict pairs varying. Suppose one
old \(a\)-cube is zero; call its actual position \(s_0\)
and the nonzero one's \(s_*\). We exclude this case for
either diagonal \(\delta\). Two nonzero old \(a\)-cubes
and the two off-current doubles remain separate.

**Five scalar sevenths.** Put \(f=(C-a)(C-t)d\), a true
fifth. It and \(Cf\) have degree-six scalar fits \(p_0,p_1\)
through all ten rows, including the weighted current. At
\(B=S\setminus\{a,t\}\) the cubes are
\(h_x=M(x)/[\omega_xP'(x)]\). The five paid scalar seventh
profiles are \(f,Xf,X^2f,Jp_0,Jp_1\), the last two by
compensating the actual primitives of the matched fits.
If independent on \(D=S\setminus\{a\}\), they would fill
the seventh with \(d,Cd\), all constant on the nine
physical \((c,d)\) states. The sixth already spans those
nine state functions by cardinals and \(d,Cd\), giving
the forbidden causal plateau. The determinant \(G(M)\)
therefore vanishes. This is the §18.17 quintic with
\(\psi=t\). Its checked leader and root values exclude
\(M(a)=0\) and all other proper roots.

If all sixths agreed at \(s_0\) and current, the sixth
would be state-constant. With \([X^6]p_0\ne0\), the
true fifth \(f\) pays the state plateau of §18.12.
With zero leader, §18.11's signed-fit proof uses this
degree-five fit, not a nonzero \(\kappa\): the unchanged
\(Jp_0(t),R(a)\) guards give the seventh state plateau.

**The unaligned sixth.** The square is consequently
dependent, \(d^2=dQ_3(C)\), since an independent square
would fill the sixth by the state-constant
\(d\mathcal P_3,d^2\). The unequal \(t\)-pair also has
one zero cube. If the fifth were \(d\mathcal P_3\),
its advance would give the state-constant \(d\mathcal P_4\).
If a true fifth \(z\) lies outside \(d\mathcal P_3\), it
completes \(F_6^+\), so \(z_{s_0}\ne0\). Its clock advance
has \((C-\lambda)z=dR_3\). At \(s_0\) it gives
\(\lambda=a\), and at \(s_*\) it gives \(R_3(a)=0\).
Subtract the paid \(d[R_3/(X-a)](C)\) to obtain a true
fifth \(e\) supported at \(a\), with \(e_{s_0}\ne0\).

The true \(\mathfrak w(C-t)d\) test kills the raw
\(\mathfrak w\)-tap at \(s_*\). Its tap at \(s_0\) is
therefore \(-\delta^2\), so \(\mathfrak w e=0\) earns
\(\delta=0\). The two actual old \(\beta\)-taps at \(a\)
now sum to \(\omega_a\ne0\), and the old reads of \(e\)
span their mean-zero line. Use the §18.9 fits for
\(q_j=(X-t)X^j,\ j=0,1\), with mean cube
\(M(a)/[\omega_aP'(a)]\) at \(a\). Correct their two
strict old-\(a\) mismatches by genuine multiples of \(e\).
The standard top-zero combination gives
\(V\in E_5^+\) zero strictly and \(AV=0\) through ten
by the zero actual diagonal. In \(AV=Jp+d r_3+\nu e\)
the current, old silent \(a\), and old active \(a\) give
\(Jp(a)=\nu=r_3(a)=0\). The silent and active \(t\)
give \(W_*=Jp(t)=r_3(t)=0\). The two cleared cofactors
give \(U_0=U=0\), excluded by §18.9's existing quadratic
check. No raw old tap is divided.

**The cyclic model.** It remains \(F_5^+=d\mathcal P_2\),
\(F_4^+=d\mathcal P_1\). The four active \(B\) values fix
the actual cubic \(Q_3\) by interpolation: every nonzero
cube equals it at its clock. The first three distinct
proper rows are active by the fifth-clean short hull.
Any earlier equal-clock inputs have the same nonzero
cube, so they use their summed actual taps in the
§18.9 first-three \(R_0\) test, with the current diagonal
included. This makes \(R_0\) a cubic in the two coefficients
of \(M\), since \(Q_3\) is affine in the slope
\(m\) after \(M(a)=1\).

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-ten-zero-adjoint-a-split-one-zero}\).
At split 100279 the 30 quintic leaders and proper-root
guards have products \(81980,10444\). The padded resultant
of \(G,R_0\) has unit products \([94175,52018,77668]\)
over \([720,2160,720]\) ordered first-three roles, grouped
by membership of \(a,t\). The monic \(G\)-quotient lifts the
check without an actual leading-degree assumption on \(R_0\).
Only the cyclic \(R_0\) consumer is new; prior flags are unchanged.

### 18.26c. The remaining zero-adjoint, nonzero-cubic cases

Keep the exact six-proper live-origin width-twenty mask of §18
and first proper weighted row \(a\) at ten. Assume
\(\kappa=0,\ M\ne0\). Sections 18.26a–b leave only both-varying
\(a^2t^2\) with two active old \(a\)-cubes, and both-varying
\(t^2u^2\). They are impossible as follows. Together with
§18.26, this forces \(M=0\) at physical ten in this mask.
It does not dispose of \(M=0\) or change the unrestricted bound.

**Two active old \(a\)-cubes and a silent \(t\)-mate.**
The five scalar sevenths of §18.26b again force the quintic
\(G(M)=0\): \(d,Cd,d^2\) have three independent physical
contrasts (three levels at \(a\), two at \(t\)), leaving scalar
rank at most four. Its same guards exclude all proper roots.
Also \(Jp_0(t)\) is a unit in its quotient. Write \(h_x\)
for the nonzero cube at each off-\(a\) clock, using the
active \(t\)-mate at \(t\). If
\(\sum_{x\ne a}(x-a)h_x/P'(x)\ne0\), the actual
\(d\mathcal P_4+d^2\mathcal P_1\) gives seven independent
sevenths: two divided nonzero \(a\)-reads force the linear
square coefficient to vanish at \(a\), and the displayed
cofactor kills its remaining slope. This would make silent
\(t\) seventh-clean despite its true \(Jp_0(t)\ne0\).
Thus the five off-\(a\) values interpolate to a cubic \(Q\);
\(e=d^2-dQ(C)\) is a sixth with prefix support only at \(a\).
There its two divided nonzero reads differ.

The actual sixth is \(d\mathcal P_3+\mathbb R e\).
If the fifth is not cyclic, it cannot be \(d\mathcal P_3\),
whose advance would put \(d\mathcal P_4\) in this sixth.
In a fifth \(dR_3+\nu e\) with \(\nu\ne0\), comparison of
its clock advance on the \(a\)-pair forces the next
\(e\)-coefficient to be \(a\nu\). Then the six active clock
reads force \(\deg R_3\le2\), so \(e\) is fifth. Its
actual \(\mathfrak w\)-read is
\(\delta^2 d_{a,1}d_{a,2}\): the old \(a\)-taps sum to
\(-\delta^2\) and kill their cubic pool. Thus \(\delta=0\).
Use the actual old-\(a\) \(\beta\)-mean correction by \(e\)
as in §18.26b and the same top-zero \(V\). In
\(AV=Jp+d r_3+\nu e\), current gives \(Jp(a)=0\), the
two divided \(a\)-reads kill \(r_3(a),\nu\), and the
two \(t\)-levels kill \(W_*=Jp(t),r_3(t)\). This gives
the same impossible \(W_*=U_0=U=0\).

In the cyclic case, the first four distinct proper sites
are active and no repeat precedes the fourth, by the
actual cyclic short-hull/first-clean tests of §18.15.
The cubic \(Q\) interpolates the four singleton values
and so fixes the active \(t\)-cube. The first-three
orders omitting \(a\) use exactly §18.26b's fixed model
for \(R_0\). Otherwise let the leading \(a\)-cube be
free. In the actual comparison \(R_0,R_1\) with fixed
fourth, both degrees in the free cube are at most two,
with total degrees three and four. Their padded
resultant has slope degree at most \(2\cdot3+2\cdot4-4=10\),
because each determinant term uses index sum four in the
free-cube coefficients. Its norm in the monic \(G\)-quotient
is a unit in all 5400 roles. This completes the silent
\(t\)-mate case.

**Two off-current doubles: a singleton root.** Here
\(\delta=0,\ M(a)\ne0\) by §18.12. If \(M(y)=0\) at
\(y\in B=S\setminus\{a,t,u\}\), the initial scalar rank
argument of §18.15 is already paid: three physical
contrasts, the actual \(f=(C-a)(C-t)(C-u)d_0\), and the
strict compensated \(Jp\) with zero diagonal. It gives
a two-dimensional scalar sixth space, full seventh
prefix rank and \(\ell\) supported on \(W=\{t,u,y\}\)
with all three entries nonzero. The same rooted-square
subtraction there gives the global dependent square.

To recover cyclicity with zero adjoint, subtract a
\(d\mathcal P_2\) contrast correction from any extra
fifth to obtain a scalar prefix \(z\). If nonzero, \(z,Xz\)
are independent by \(\beta z=0\) and the nonzero weights,
hence span the scalar sixth space. So \(f=(\alpha+\gamma X)z\).
As \(f|_W=0\), \(z|_W\) has at most one nonzero read;
\(\ell z=0\) forces none. On the other two labels the
\(\beta,\beta C\) moments then force \(z=0\).
Thus the actual fifth/fourth are \(d\mathcal P_2,d\mathcal P_1\).
The exact remaining singleton-root checks of §18.15
now apply, including the early-away roles of §§18.13–18.14.
The old adjoint row is not needed for their paid profile.

**Shared reflected-rank transfer.** Now \(d\) is active on
all six labels, both in the root-free off-doubles and in
the remaining \(a^2t^2\) with both pairs nonzero. The
live-origin endpoint saturation of §18.13 forces
\(f_5^-\le3\). The receiver-free minimum in §18.17, which
uses just this budget, the actual proper seeds and the
same short-hull guards, gives five or six reflected
cubic labels.

The nonzero grade-six mixed cofactor of §18.17 is
available whenever \(d\) sees all six: otherwise the
clock images of \(F_6^-+YF_6^-\) saturate the six-dimensional
dead \(d_x^\perp\) sum in the true seventh, by zero total
pools and whole-sixth noninvariance. The same real
three-silent seventh contradiction follows. Take an
actual sixth \(z\) with nonzero mixed cofactor.
For exactly five reflected labels, the five paid
\(v\mathcal P_4(Y)\) block components have true nonzero
dead restrictions. Their orthogonal on the dead mask
has dimension seven, one block summand of dimension two
and five lines containing the six \(d_x\) directions.
The independent \(z,Yz\) tests cut this to \(F_6^+\).
Thus there is a genuine single-clock sixth \(e_\theta\)
as in §18.17. For \(a^2t^2\) with both pairs nonzero,
\(F_6^+=d\mathcal P_3+\mathbb R d^2\); the square component
of \(e_\theta\) cannot vanish, but the two distinct
nonzero divided reads at whichever of \(a,t\) is not
\(\theta\) force it to vanish. This excludes five.

For \(t^2u^2\), the actual visibility and location argument
of §18.17 applies to \(e_\theta\): an invisible \(e_\theta\)
and its independent primitive would leave only
\(d\mathcal P_4\) on the crop, contrary to the guarded
two-read \(Jf(t),Jf(u)\); actual nonzero singleton taps
and the old \(a\)-tap force \(\theta=t\) or \(u\).
Write \(\theta=t\) after relabeling. The same true scalar
sixth \(H\) as there has reads
\[
 H_x=(x-a)(x-u)\frac{1+m(x-a)}{\omega_xP'(x)} .
\]
Its first shift is genuinely sixth by the single-clock
construction, and \((X-t)H=f\) has the independent paid
cubic mark. The scalar-seventh cap gives the usual
\(G=\det[H,XH,X^2H,JH,J(XH)]=0\).
The actual old cube \(d_{0,a}=1/[\omega_aP'(a)]\)
is now fixed by the zero diagonal. In the degree-six
strict fit \(p\) of \((C-t)(C-u)d_0\) use this value at
\(a\); the possible current mismatch is killed by
\(\delta=0\), so \(Jp\) is a genuine scalar seventh.
Consequently \(K=\det[H,XH,X^2H,JH,Jp]=0\) also.
The two affine-built degree-five determinants have
unit resultant, excluding exactly five labels.

With six reflected cubic labels the same linear block
tests give exactly two dead rows per label. The paid
forward fifth is locally along \(d_x\), and the actual
\(z,Yz\) tests give
\(F_6^+\cap\bigoplus_x\mathbb R d_x=d\mathcal P_3\).
Both the fifth and its clock advance belong to this
intersection, so the actual fourth/fifth are cyclic,
without \(\mathfrak w\). The reflected fourth/fifth
are cyclic by \(f_5^-\le3\) and the actual \(v\) powers.
For the off-doubles, the zero mixed-square branch now
has the precise dependent model of §18.18. Its
early-away §§18.13–18.14 use the true cyclic profile
and unchanged actual prefix fits; the other orders
use the same §18.18 first-four check. In the fully
active \(a^2t^2\) case the two unequal nonzero \(a\)-cubes
already make the mixed-square cofactor nonzero.

The nonzero mixed square makes all the proper actual
seeded and raw reflected cubes nonzero. Sections
18.23–18.24 now give the five-seed/four-raw cut and
the same reflected banks, including the two actual
raw mask equations. In the off-doubles the raw labels
are the usual \(a,B\). In \(a^2t^2\) both \(a,t\)
copies are old, so the four raws are the distinct
singleton donors in \(B=S\setminus\{a,t\}\).
Their inverse-cube reads use the same actual
\(\omega_{ax}\) formula off \(a\). The §18.24
no-\(a\) mode multiplies them by the computed \(c_a\);
here it is just a common scale in homogeneous equations.
There is no presumed late \(a\)-copy. The existing
no-\(a\) mask unit (\(21600/27871\)) excludes them.

**Exact replay.** The [shared runner](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-ten-zero-adjoint-nonzero-cubic}\)
adds only the two new consumers at \(100279\).
The \(Jp_0(t)\) norm product is \(29332\) on 30 roles,
and the three first-four groups give \([1800,1800,1800]\)
and \([41096,41096,41096]\). The exactly-five reflected
cut gives \(120/[87987,75815]\) (leader and resultant).
The monic ordered-root lift uses the proved padded
degrees. All historical flags and guards are retained.

### 18.27. A silent old current cannot have two active off-current doubles

**Scope.** Keep the width-twenty real ordinary DIRK14 six-proper, twelve-dead, live-literal-origin chart of §18. The first proper weighted row is \(a\) at physical ten; its only strict old \(a\)-copy is cubic-silent. The other two strict excesses are at distinct proper labels \(t,u\ne a\), and both true cubic blocks are active. Assume the actual cubic cofactor \(M\equiv0\). This exact inventory is impossible, for all \(\kappa\) and actual current diagonals \(\delta\). No single-active inventory, additional old \(a\)-copy, or unrestricted stage bound is claimed.

**The paid passive word space.**

Let \(D=S\setminus\{a\}\), \(H=XP_S\). Use the genuine rows \(\beta,\mathfrak w\), proper pools \(\omega_x,\kappa/H'(x)\), and pure-zero origin and weighted current of §18.5. The zero cubic pools make every singleton in \(D\) cubic-zero and make \(\beta\) kill the two actual cubic blocks. The genuine \(\mathfrak w d,\mathfrak w C d\) separate those two blocks. At each pair the two rows are therefore proportional on the one-dimensional annihilator of its nonzero two-vector, with nonzero scalar \(\beta\) pool. Concentrate the cubic causally, carrying the seed and both rows, then normalize its one passive measurement seed by the nonzero pool. The strict crop now has two ignored dirty axes, paid by \(d,Cd\) at grade four, and one passive seeded proper site on each of the six proper labels. The passive site at \(a\) is the silent old copy, still of seed one. Write \(b_*,w_*\) for the two row taps there. All five other passive taps are \(\omega_x,\kappa/H'(x)\), respectively. No rooted square after similarity is needed.

If \(b_*=w_*=0\), the two current-clock pools give \(\delta=\omega_a\) and \(\kappa=\delta^2 H'(a)\ne0\). Use the proportional case of §16.9: the five measured \(D\) reads have the original aligned Gram. The two actual fourth axes give §16.9's rank-two passive fifth floor; either selected seeded label may be the unmeasured \(a\). The measured fifth rank is at least one and at most one: filling the whole aligned two-dimensional shape gives four sixth measured directions after the clock shift, plus the two axes. Thus the unmeasured old \(a\)-site has a true fifth coordinate lift. The measured sixth is \(\langle\psi,X\psi\rangle\), since those two are independent by the two \(\beta\) moments and the three invisible genuine axes. The three axes pay all hidden marks in §16.7a, including the off-grid old \(a\), without using \(a\) as a measurement.

Suppose at least one old tap \(b_*,w_*\) is nonzero. A fifth zero on \(D\) has zero old \(a\)-read by the actual two row tests. The same first-two passive tests now give rank at least two on \(D\). Write \(U\) for this fifth trace. Its clock shift is in the sixth trace, of dimension at most three because the two true dirty axes are invisible. Also \(U\) is in the hyperplane with all-nonzero normal \(((x-a)\omega_x)_{x\in D}\) by the paid \(\beta(C-a)\) test. A nonzero clock-invariant subspace would contain a coordinate axis; hence \(\dim U=2,\ \dim(U+XU)=3\). Choose \(\psi,X\psi\) spanning \(U\) and lift \(\psi\) to a genuine fifth \(z\). The true sixth \(Cz\) and a fifth lift of \(X\psi\) differ on the prefix only by the two dirty axes: the sixth kernel on \(D\) has exactly that dimension. Thus \(z,Cz\) have genuine fifth prefix lifts and \(C^2z\) a sixth lift. On all six proper passive sites the true fifth/sixth images are exactly \(z\mathcal P_1,z\mathcal P_2\), respectively. Here \(z\) means the actual passive read, with a separate value \(z_a\).

The first four proper passive sites in this branch are all distinct and
seeded. The no-spare case of [the shared four-read test](#1842-the-shared-four-passive-read-test)
excludes these actual fifth/sixth banks, independently of the taps at
old \(a\). The earlier aligned rank-one argument is separate.

**Two weight profiles retained for §18.31.** The three paid \(\beta C^jz=0\), \(0\le j\le2\),
give a weighted numerator \(N/P_S'\), \(\deg N\le2\), on six nonzero
weight labels. In the \(b_*\kappa\ne0\) chart the paid
\(\mathfrak w(C-a)z=0\) fixes one coefficient by
\[
 \sum_{x\in D}\frac{(x-a)N(x)}{\omega_x xP_S'(x)^2}=0
\]
with the fixed nonzero constant-term pivot. Thus the \(D\)-profile is
binary with values \(N(x)/[\omega_xP_S'(x)]\).
If \(b_*=0\), or if \(\kappa=0,\delta\ne0\) when \(\mathfrak w z=0\)
forces \(z_a=0\), the five measured moments instead give
\(z_x=(\lambda+\mu x)/[\omega_xP_D'(x)]\) on \(D\).
The [prior profile-by-profile proof and receipts](https://github.com/dzhang314/RKResearch/blob/6981e20a0fd137a177d82b52a827a147ce12f72c/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1827-a-silent-old-current-cannot-have-two-active-off-current-doubles)
and their runner mode remain available.


### 18.28. One active cube cannot have measured fifth rank three

**Scope.** Keep the six-proper, live-literal-origin, twelve-dead real ordinary order-14 width-twenty chart of §18, with first proper receiver \(a\) at physical ten, exactly one strict old \(a\), that old cube silent, \(M\equiv0\), and exactly one active proper cubic label in the strict prefix. Assume the old \(a\) has nonzero actual raw \(\beta\)-tap (so is a passive measurement), and the fifth trace on the six distinct proper passive measurements has rank three. This slice is impossible for all \(\kappa,\delta\), with no placement condition on the spare. The fourth- or fifth-only hidden spare, smaller measured rank and unmeasured old \(a\) do not enter the proof.

Let \(D=S\setminus\{a\}\) and \(H=XP_S\). The scalar and word bank of §18.5 is actual through the current row. The two raw rows \(\beta,\mathfrak w\) both kill the one active strict cubic block: use its zero \(\beta\)-pool and the paid \(\mathfrak w d=0\). Causally concentrate this cube on its earliest nonzero read as a true third axis; carry the seed and both rows. The seven strict proper sites off \(a\) have the five labels \(D\), and one is now the separated dirty axis. There are six remaining proper passive sites on \(D\), so one label \(\tau\) is doubled. Causally concentrate \(\beta\) at its latest nonzero raw tap there, leaving a spare of seed \(\gamma\), and normalize the six measurement seeds to one. The nonzero raw measurement weights are \(\omega_x\) for \(x\in D\) and the actual old \(a\)-tap at \(a\). The spare and the dirty axis are \(\beta\)-invisible; \(\mathfrak w\) ignores the dirty axis. The spare's contribution to \(\mathfrak w f\) beyond the clock pool is exactly \(\mathfrak w_s(f_s-\gamma f_\tau)\); the old \(a\) is treated by its actual raw tap, not by replacing it with the whole clock pool.

Write \(W,V\) for the passive fifth and sixth images on the strict crop. The true third axis gives \(\dim W\le3,\dim V\le4\); the rank-three measurement hypothesis makes the fifth projection injective. No nonzero \(C\)-eigenvector belongs to \(W\): the true \(\beta\) test kills its single possible measurement read, and no invisible fifth is left. Since \(W+CW\subset V\), the former has dimension four. The conditions \(Cz,C^2z\in W\) cost at most one dimension each: first use the map \(W\to(W+CW)/W\), then the map from its kernel to its quotient in \(W\). A nonzero such \(z\) has independent first three shifts (a first dependence would yield an invariant subspace with an eigenvector). The next shift is independent for the same reason. Thus on the actual passive sites
\[
                  W=z\mathcal P_2(C),\qquad V=z\mathcal P_3(C).
\]
The first three shifts have genuine fifth prefix lifts and the fourth a sixth lift, including zero current and literal reads. The four paid \(\beta C^jz=0\), \(j\le3\), imply that on the six distinct proper measurements the weighted \(z\)-reads have numerator \(N\) affine over \(P_S'\). In particular
\[
               z_x=N(x)/[\omega_x P_S'(x)]\quad(x\in D).
\]
The numerator is nonzero by the genuine measured fifth injection.

**Nonzero adjoint cofactor.** Suppose \(\kappa\ne0\). The typed contrast \(z_s-\gamma z_\tau\) is nonzero. Otherwise the two paid \(\mathfrak w(C-a)C^j z=0\), \(j=0,1\), contain only the five unchanged \(\mathfrak w\) pools \(\kappa/H'(x)\) on \(D\). They give exactly the nonsingular two-by-two signed mask of §18.1 against the affine \(N\); \(\kappa\ne0\) then forces \(N=0\).

Now put \(q=(X-a)(X-\tau)\). The actual \(q(C)z\) has a fifth lift; correct its one dirty read using the true \(d\)-axis. On the entire crop through the weighted receiver it then equals a scalar fit \(p(C)g\) of degree at most six on \(0,S\): the mask kills both physical \(\tau\)-reads as well as both \(a\)-reads, even for a seed-zero spare. On \(S\setminus\{a,\tau\}\) the values are \(q(x)N(x)/[\omega_x P_S'(x)]\). Because \(\mathfrak w\) kills the paid fifth, its numerical moment rule gives \(\kappa[X^6]p=0\), so \(\deg p\le5\). This fixes the nonzero affine \(N\) by precisely the §18.11 signed mask for the role \(t=\tau\); its existing proper-root guard is \(Jp(\tau)\ne0\).

Advance the corrected fifth and subtract the genuine \(\Delta p\). The resulting true sixth reads \(Jp(C)g\) on the whole crop, by the actual causal match, including physical current diagonals. On the passive sites it must be \(z R(C)\) with \(\deg R\le3\). At the two \(\tau\)-sites its reads are \(Jp(\tau),\gamma Jp(\tau)\). Their typed difference gives \((z_s-\gamma z_\tau)R(\tau)=0\). Thus \(R(\tau)=0\), and the unit-seeded measured read gives \(Jp(\tau)=0\), a contradiction. Only the existing signed mask and primitive guard of §§18.1 and 18.11 are used.


**Zero adjoint cofactor: aligned contrast.** Suppose \(\kappa=0\). Write \(\delta=A_{10,10}\), \(w_a\) for the actual old \(a\)-tap of \(\mathfrak w\), and \(\Delta_z=z_s-\gamma z_\tau\). The \(a\) pool gives \(w_a=-\delta^2\); the two paid \(\mathfrak w z,\mathfrak w Cz\) give \(w_a z_a=0\) and \(\mathfrak w_s\Delta_z=0\), since \(a\ne\tau\). If \(\Delta_z=0\), the entire passive sixth is aligned on the two \(\tau\)-sites. Let \(\ell^{\mathsf T}=e_s^{\mathsf T}-\gamma e_\tau^{\mathsf T}\) on those actual sites, \(B\) the primitive restricted to strict passive rows and columns, and \(G(p)=p(C)g\) on the passive rows. Then
\[
 \ell^{\mathsf T}B G(p)=0\quad(\deg p\le5),
 \qquad
 \ell^{\mathsf T}B(zq)=0\quad(\deg q\le2).
\]
For the first, compensate the scalar input on the single true dirty axis. The actual primitive then reads \(G(Jp)\) plus a true sixth, both killed by \(\ell\). The second follows by advancing the genuine fifth after the same dirty-axis compensation. Thus the seeded clock pools of \(\ell^{\mathsf T}B\) on \(0,S\) are \(K/H'\). Since the aligned \(zq\) is scalar on every passive clock, the latter three equalities, masked by \(X-a,X(X-a)\), give the same §18.1 two-by-two signed contradiction against \(N\) if \(K\ne0\). Hence \(K=0\). All singleton taps of \(\ell^{\mathsf T}B\) are zero because their seeds are nonzero; on the sole doubled block the zero pool makes this row proportional to \(\ell\). Its actual primitive tap at the removed dirty axis is also zero, by \(\ell^{\mathsf T}A d=0\) from the true fourth. Causality gives no taps beyond the strict crop. Hence the extended nonzero \(\ell\) is invariant under actual right multiplication by \(A,C\) and kills the seed. This contradicts full \(E_{11}^+\), since the same-clock similarities carry that actual word space.

**Zero adjoint cofactor: nonzero contrast.** Suppose \(\Delta_z\ne0\). Necessarily \(\mathfrak w_s=0\). For any \(q=(X-\tau)L\), \(\deg L\le1\), fit the scalar \(p\) on \(0,S\) to the measured \(qz\). The spare matches because the mask kills both \(\tau\) sites. If \(\deg p\le5\), the genuine fifth \(qz\), adjusted on its one dirty coordinate, advances to a true compensated sixth with scalar reads \(Jp(C)g\) on the whole **strict** crop. There is no need to match \(p(a)\) at the later weighted current: the old \(a\) is already a measured strict site. The nonzero typed contrast and sixth model \(z\mathcal P_3\) therefore require \(Jp(\tau)=0\).

If \(\delta\ne0\), the above \(w_a z_a=0\) gives \(z_a=0\) and \(N\) is a nonzero multiple of \(X-a\). Choose \(L\) by the existing §18.11 signed mask at \(a,\tau\). Then \(p\) is exactly its signed degree-five fit up to a nonzero scale, with \(Jp(\tau)\ne0\), contradicting the previous paragraph.

If \(\delta=0\), the old \(a\) has measurement weight \(\omega_a\), by the actual scalar pool. Thus \(z_x=N(x)/[\omega_xP_S'(x)]\) now holds on **all six** measured proper labels. For \(i=0,1\) let \(p_i\) be the degree-six fit corresponding to \(q_i=(X-\tau)X^i\), and put \(T=S\setminus\{\tau\}\). Define
\[
 \alpha_i=[X^6]p_i,\qquad
 \lambda_i=Jp_i(\tau),\qquad
 K_i=\sum_{x\in T} Jp_i(x)\,\omega_x(x-\tau)\!
                               \prod_{y\in T\setminus\{x\}} N(y).
\]
Choose nonzero coefficients \((l_0,l_1)\) killing \(\alpha\). Their \(p\) is of degree at most five. As above \(\lambda\) kills the same coefficients. On the five \(T\)-measurements \(Jp(x)=z_xR(x)\) with \(\deg R\le3\). Substituting in the last form gives \(\prod_{x\in T}N(x)\sum_{x\in T}R(x)/P_T'(x)=0\), so \(K\) also kills the coefficients. This condition never divides a potentially vanishing \(N\)-value. The two necessary determinants \(\alpha_0\lambda_1-\alpha_1\lambda_0\) and \(\alpha_0 K_1-\alpha_1 K_0\) are homogeneous binary forms of degrees two and six in the two affine coefficients of \(N\). Their padded Sylvester is a unit in all 30 ordered \(a,\tau\) roles, with product \(103\) at \(1237\) and \(15072\) at \(100279\). The auxiliary top-map determinant products are \(327,34248\); the proof does not divide either top coefficient. Use the [shared replay](dirk14-six-proper-current-repeat-replay.py) option \(\texttt{--physical-ten-one-active-measured-rank-three}\), whose clock and polynomial providers are unchanged. The monic split ordered-root lift of §13 applies. No chronology relative to the last passive site is used.

### 18.29. The smaller measured ranks with one active cube

**Scope.** Keep the exact six-proper, live-literal-origin, twelve-dead real ordinary DIRK14 chart with first proper receiver \(a\) at physical ten, \(M\equiv0\), one strictly old and silent \(a\)-copy, and exactly one active strict cubic label. The actual old \(a\)-tap of \(\beta\) is nonzero. Assume the fifth trace on the six proper passive measurements has rank at most two (rank three is already separate). We exclude this slice for all \(\kappa,\delta\). An unmeasured old \(a\), or more strict copies at \(a\), are not covered.

**The rank reduction and the true hidden spare.**

Use the actual §18.5 bank, \(S\) the six proper labels, \(D=S\setminus\{a\}\), \(H=XP_S\), \(\delta=A_{10,10}\). The zero cubic pools and the one genuine \(\mathfrak w d=0\) make both actual rows ignore the cubic after causal concentration to one dirty axis. Among the six proper labels after subtracting that axis, only \(\tau\in D\) has a passive repeat. Concentrate \(\beta\) on its latest nonzero raw tap, leaving one spare \(s\) of seed \(\gamma\), and normalize the six measurement seeds to one. The measured weights are \(\omega_x\) on \(D\) and the actual nonzero old \(a\)-tap \(b_*\) at \(a\). The raw \(\beta\) spare and dirty taps are zero; \(\mathfrak w\) ignores the dirty axis. The original first two distinct proper seeded rows stay available. All subsequent axis assertions are actual prefix lifts, not coordinate pures presumed outside the crop.

At the first two **distinct seeded non-axis** proper labels \(x,y\), the hull \(X(X-x)(X-y)\) matches the only marked dirty input by the true third axis. Its primitive gives a genuine fourth, with a nonzero read at both selected sites by the original proper short-hull guard. At least one site is measured, since there is only one spare. Thus the measured fourth image is nonzero. Its clock advance in the fifth prevents fifth rank zero or one: a single invariant measurement line would contain a numerical axis, killed by its nonzero \(\beta\) weight. Hence the fifth measured rank is exactly two, and the fourth measured rank is one by the same invariance argument.

If the measurement projection has no additional fifth kernel after removing the dirty axis, the strict fourth/fifth are \(\langle d,Z\rangle,\langle d,Z,CZ\rangle\), where \(Z=Ad/d_u\) at the genuine first proper head \(u\). Its actual second-proper read is nonzero by the degree-two cardinal. Indeed \(Z\) is a genuine fourth, and the strict passive fourth injects into the one-dimensional geometry; the fifth is generated by its two independent clock reads. The typed §16.10 1260 test uses just these grades and the first three distinct seeded non-axis labels, which are available on the six proper measurements even if one is the old \(a\). Actual repeated passive labels are pooled as in that provider; no placement is inferred for the spare.

Otherwise the additional hidden fifth is precisely an actual \(e_s\)-lift, after removing its dirty-axis read using \(d\). Both raw rows ignore it, by \(\beta_s=0\) and \(\mathfrak w F_5=0\). If it has a genuine fourth lift, the two genuine fourth coordinate lifts \(d,e_s\) (even if at the same clock) give exactly the passive two-axis bank used in §18.27 after its carrier normalization. The shared four-read test uses only the matching by two actual fourth lifts, the six proper seeded passive sites, and their earned cyclic fifth/sixth bank. No rank or cubic claim about \(e_s\) is imported.

It remains a genuine fifth-only spare. Take a true fourth \(z\) with nonzero measured line. Both \(Cz\) and \(C^2z\) have the true fifth and sixth lifts, respectively. The paid \(\beta z,\beta Cz,\beta C^2z\) imply at least three nonzero measured sites; hence the measured fifth and sixth are exactly \(z\mathcal P_1,z\mathcal P_2\) by independence and the two actual invisible axes. On **all six** measurements
\[
               z_x=\frac{N(x)}{\nu_x P_S'(x)},\qquad
 \deg N\le2,\quad \nu_a=b_*,\quad \nu_x=\omega_x\ (x\in D),
\]
by the three paid moments. Here \(N\ne0\). For any \(q\in\mathcal P_1\), the genuine fifth \(qz\) can be matched to a scalar fit \(p_q\) on \(0,S\) after correcting its dirty and spare coordinates by their genuine third and fifth lifts. If \(\deg p_q\le5\), the compensated advance gives the genuine measured sixth \(Jp_q\) on the entire **strict** crop. In particular it belongs to \(z\mathcal P_2\). This use of a fifth, not fourth, spare costs one grade.

For a four-set \(U\) of proper measured labels use the cleared quadratic-fit cofactor
\[
        {\cal T}_U(f)=
          \sum_{x\in U}\frac{f_x}{P_U'(x)}
                    \prod_{y\in U\setminus\{x\}}z_y .
\]
It kills \(z\mathcal P_2\) even at a zero \(z_y\), since substitution gives the product of all four reads times the ordinary zero cofactor. Thus it never divides a candidate cube or measurement.

**Nonzero \(\kappa\), and the zero-\(\kappa\) nonzero-diagonal case.**

If \(\kappa\ne0\), choose \(q=X-a\). The actual \(\mathfrak w(C-a)z=0\) gives the binary quadratic-numerator shape
\[
    \sum_{x\in D}\frac{(x-a)N(x)}{\omega_x x P_S'(x)^2}=0.
\]
Its constant coefficient is a checked unit; write \(N\) in the remaining two homogeneous coordinates. The adjusted genuine fifth \(qz\) matches \(p_q\) including the current, where its true read and \(p_q(a)\) both vanish. Hence \(\kappa[X^6]p_q=0\). On \(D\), every \({\cal T}_U(Jp_q)\), \(U\subset D\) of size four, is a homogeneous binary quartic in \(N\). The exact full coefficient rank at degree seven excludes any common projective root.

**Clean-old-\(a\) comparison (\(\kappa=0,\delta\ne0\)).** The sole
strict \(\mathfrak w\)-tap \(-\delta^2\) gives \(z_a=0\). The two axes and
\(z,Cz,C^2z\) span the sixth on the crop, so the clean old row
\(\beta^{\rm old}\) integrates degree five and kills
\(d,e_s,z,Cz\) by their actual advance grades \(4,6,5,6\); so does \(\beta\).
The difference has pools \(\rho/H'\). On \(D\) the reads are
\(z_x=n(x)/(\omega_xP_D'(x))\) with \(n=N/(X-a)\) nonzero affine.
The two tests on \(z,Cz\) are §18.1's signed pair, so \(\rho=0\).
Both rows ignore the axes; the equal pools give equal taps off the two \(a\)-slots.
Causality gives \((e_{\rm current}-e_{\rm old})^{\mathsf T}A
=\delta(e_{\rm current}-e_{\rm old})^{\mathsf T}\), a same-clock, seed-zero
invariant line, contrary to full \(E_{11}^+\). Only the affine shape on \(D\) was used.

**The last measured column when \(\kappa=\delta=0\).**

Now \(b_*=\omega_a\), and \(\mathfrak w=0\) as an actual row: both invisible taps are zero, the actual current is zero, and the scalar pools are zero. Let \(l\) be the **last measured proper site**, even if the spare appears later. In its actual column the equation \(\beta A=\beta(a-C)\) gives \(A_{ll}=a-l\): any later strict dirty/spare taps and the current raw \(\beta\)-tap are zero, and \(\beta_l=\omega_l\ne0\). If \(B\) is the primitive restricted to strict passive rows and columns, the measured read of \(B e_l\) is therefore \((a-l)e_l\). No spare diagonal is used.

For \(i=0,1\) let \(p_i\) be the degree-six fit of \(X^i z\) on \(0,S\), and \(\alpha_i=[X^6]p_i\). Set \(J_i=Jp_i\), and let \(L_l\) be the scalar cardinal of \(l\) on \(0,S\) with \(\alpha_l=[X^6]L_l\). For each four-set \(U\subset S\) put
\[
 \Phi_i={\cal T}_U(J_i),\qquad
 \Gamma_l={\cal T}_U(JL_l-(a-l)e_l).
\]
Every top-zero combination of \(p_i\) gives the genuine measured sixth just described, so its same combination of \(\Phi_i\) is zero. If both \(\alpha_i=0\), then \(\Phi_0=\Phi_1=0\). Otherwise pick \(q=q_0+q_1 X\) with \(\alpha\cdot q=\alpha_l\). The scalar polynomial \(p=L_l-q_0p_0-q_1p_1\) has degree at most five. The actual input \(G(p)+qz\), adjusting the spare and dirty coordinates by their paid lifts, matches the column \(e_l\) through the entire strict crop including the last actual passive row. Thus \(B e_l-Jp\) is a genuine measured sixth. It follows that \(\Gamma_l=q_0\Phi_0+q_1\Phi_1\). In both cases the necessary equations are
\[
                       \alpha_i\Gamma_l-\alpha_l\Phi_i=0
                  \quad(i=0,1;\ U\subset S,\ |U|=4).
\]
These are homogeneous ternary quartics in the coefficients of \(N\); no unknown top coefficient is divided.

**Exact membership replay.**

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py) option \(\texttt{--physical-ten-one-active-measured-lower-rank}\), reusing the existing clock provider. For the binary forms it multiplies the displayed quartics by every monomial of degree three; for the ternary forms it multiplies them by every monomial of degree one if \(l\ne a\), degree two if \(l=a\). The resulting rows are actual homogeneous polynomial combinations of the necessary equations. Full coefficient rank in degree seven (binary), or degree five/six (ternary), makes **every monomial of that degree** a combination before reduction: a full-rank minor at a split place is nonzero over the ordered-root field. A nonzero projective \(N\) cannot make all those monomials vanish. This argument needs neither an affine candidate normalization nor a modular-only removed factor.

Both split primes check six binary roles and \(30+6\) ternary roles. The exact receipts \((\mathrm{clock},\mathrm{binary\ pivot},\mathrm{counts},\mathrm{binary\ rank\ product},\mathrm{ternary\ rank\ product})\) are
\[
 (258,1197,[6,30,6],344,1028),\qquad
 (65139,69288,[6,30,6],97884,23499)
\]
at \(1237,100279\), respectively. Existing typed and two-axis providers are reused without new checks for the cases not having a fifth-only spare. Together with §18.28, this excludes the measured old-\(a\) branch with one active cubic in the stated zero-pool mask. An unmeasured old \(a\) is not covered.

### 18.30. The unmeasured silent old current in the one-active case

**Scope.** Keep the exact six-proper, live-literal-origin, twelve-dead, real ordinary order-14 width-twenty mask of §18. First proper receiver \(a\) is physical ten, \(M=0\), there is one strictly old \(a\)-site, it is cubic-silent, and there is exactly one active strict cubic label. Its actual old \(a\)-tap of \(\beta\) is zero. This excludes the unmeasured-old-\(a\) slice at all \(\kappa\), without touching inventories with multiple strict old \(a\)-copies.

**The actual two spares.**

Use the §18.5 bank with \(D=S\setminus\{a\}\), \(P=P_S\), \(H=XP\), actual receiver diagonal \(\delta\). Each singleton in \(D\) is cubic-silent by its zero cubic pool and nonzero scalar tap. Both raw rows kill the sole active block, by its zero pool and the paid \(\mathfrak w d=0\). Causally concentrate its cubic to one genuine third axis, carrying both rows, seed, and word spaces. Among the strict proper sites that remain on \(D\), exactly one clock \(\tau\) has a passive repeat. Concentrate \(\beta\) to one seeded measurement there and normalize the five \(D\)-measurement seeds. There are two passive spares, the old \(a\) and an extra \(\tau\)-site of carried seed \(\gamma\). Both are raw \(\beta\)-zero, and the dirty axis is ignored by both raw rows. The current receiver remains last and pure-zero. The two actual \(a\)-clock pools give
\[
 \delta=\omega_a\ne0,\qquad w_a:=\mathfrak w_{\mathrm{old}\,a}
                           =\kappa/H'(a)-\delta^2.
\]
Write \(w_s=\mathfrak w_s\) for the spare-\(\tau\) tap. Neither spare is counted as a measurement.

Set \(g_x=1/[\omega_x P_D'(x)]\) on \(D\), and use the two clock sums
\[
 T_i(a)=\sum_{x\in D}\frac{x^i}{\omega_x x P_D'(x)^2},\qquad i=0,1 .
\]
The exact checks below give \(T_0\ne0\) and \(T_1-\tau T_0\ne0\) in every proper role.

**Rank-three geometry cannot survive.**

The measured fifth lies in \(g\mathcal P_2\) by its two \(\beta\) moments. If it has rank three, the measured sixth contains its four shifts \(g\mathcal P_3\). Tight \(f_6=5\) then makes the measured sixth kernel precisely the true dirty axis. Lift \(g\) to a real fifth \(z\). Comparing its clock shift to a fifth of geometry \(Xg\) leaves only the dirty axis; repeat for the second shift. Thus \(z,Cz,C^2z\) have true fifth prefix lifts with zero current as usual, and \(C^3z\) has a sixth lift. The actual passive fifth/sixth are \(z\mathcal P_2,z\mathcal P_3\).

If \(\kappa\ne0\), the genuine \(\mathfrak w(C-a)(C-\tau)z=0\) now erases both passive spares and gives \(\kappa(T_1-\tau T_0)=0\), impossible. If \(\kappa=0\), then \(w_a=-\delta^2\ne0\). The two genuinely paid \(\mathfrak w z,\mathfrak w Cz\) separate the two spare terms, so \(z_a=0\). If \(z_s-\gamma z_\tau\ne0\), take \(q=(X-\tau)L\) with \(L\) the signed affine mask of §18.11 for the role \((a,\tau)\). The true fifth \(q(C)z\), adjusted on its dirty coordinate, matches the scalar fit \(p\) on the entire strict crop including both spare sites. Its proper readings on \(D\) are \((x-a)(x-\tau)L(x)/[\omega_xP'(x)]\); at \(a\) the fit is zero. The same signed guard makes \(p\) degree at most five with \(Jp(\tau)\ne0\). But the corrected true sixth reads scalar \(Jp\) at the paired \(\tau\) sites; its \(z\mathcal P_3\) form and the nonzero contrast force \(Jp(\tau)=0\).

If instead the \(\tau\) contrast is zero, let \(\ell^{\mathsf T}=e_s^{\mathsf T}-\gamma e_\tau^{\mathsf T}\) on the actual passive pair; let \(B\) be the strict passive primitive. The whole sixth is aligned there, and \(\ell\) kills scalar marks. Compensating the single dirty input proves \(\ell B G(p)=0\) for all \(\deg p\le5\), and \(\ell B(zq)=0\) for all \(\deg q\le2\), via real scalar advances and real fifth lifts. Thus the seeded numerical pools of \(\ell B\) are \(K/H'\) on \(0,S\). Testing the scalar-aligned \((C-a)z\) uses \(z_a=0\) and gives \(K T_0=0\). Hence the actual row has no singleton taps, and at \(\tau\) it is proportional to \(\ell\). The true \(Ad\)-test also gives zero actual dirty tap. Triangularity and clock support therefore give a nonzero \(A,C\)-invariant row that kills the seed, impossible by full \(E_{11}^+\). This handles both rank-three possibilities without a last-row assumption.

**The lower-rank carriers.**

If \(w_a=w_s=0\), then \(\kappa=\delta^2 H'(a)\ne0\). Use §16.10's fully aligned branch on \(D\), with the two seeded-spare possibilities at the proper clocks \(a,\tau\). Fourth geometry is zero by the aligned Gram; the true first-two distinct seeded non-axis \(J\)-hull therefore puts both readings on the two spares. Its fourth-axis lifts, signed fifth/Cramer cuts, or short first-clean primitive use those actual spare seeds and their distinct proper clocks. None needs a measurement at \(a\).

Otherwise fourth geometry is nonzero. If zero, the exact same first-two true fourth hull has nonzero reads on both distinct spares, and the paid \(\mathfrak w,\mathfrak w C\) tests would kill both raw spare taps. Since fifth rank is at most two, fourth geometry is a line and fifth geometry has rank two: the first clock shift of any nonzero fourth geometry cannot be an eigenline in the nonzero-weight \(\beta\) hyperplane. Sixth geometry has rank at least three.

* With both raw spare \(\mathfrak w\)-taps nonzero, their distinct clocks make the invisible fourth kernel just \(d\). A fifth with zero measurement reads beyond \(d\) would have nonzero reads on both spares; its shift and \(d\) give three invisible sixth directions, against the three measured sixth directions. Thus the genuine strict fourth/fifth are \(d,Z\) and \(d,Z,CZ\); the typed 1260-role transfer of §16.10 applies to the actual first three distinct seeded non-axis labels, possibly including old \(a\).
* If \(w_a=0,w_s\ne0\), then \(\kappa\ne0\). The single active-spare branch of §16.10 applies after the rank cap already earned. Its measured contrast is at the unchanged proper measured clock \(\tau\). The other spare is the raw-ignored old \(a\): if an actual fourth lift of it exists, remove it and the dirty axis for the independent \(\tau\) test of §16.9; if it has no fifth lift, use the same typed 1260. In the fifth-only case, its actual compensated removal leaves exactly \(0,D\) with the \(\tau\) mate and spare in the strict passive block, the precise carrier of the existing last-column argument. The actual current diagonal remains \(\omega_a\); an old-\(a\) dirty/passive input already removed never becomes a measurement at \(a\).
* If \(w_a\ne0,w_s=0\), a zero-geometry fourth or fifth has only the dirty and spare-\(\tau\) coordinates. A true fourth spare lift and the dirty coordinate reduce to the already checked two-axis passive carrier of §18.27, now with old \(a\) as the sole remaining extra proper passive read, not a second \(\tau\)-spare. With no fifth spare lift, the typed 1260 again applies. It remains the genuine fifth-only spare-\(\tau\) lift, detailed next.

With \(w_a\ne0,w_s=0\) and a fifth-only spare axis, take the genuine fourth measured generator \(z\). The fifth/sixth geometry are exactly \(z\mathcal P_1,z\mathcal P_2\) (two independent invisible sixth axes and the three independent clock reads). The three paid \(\beta C^j z\), \(j\le2\), give \(z_x=g_x N(x)\) on \(D\), \(N\) affine and nonzero.

If \(\kappa\ne0\), \(\mathfrak w(C-a)z=0\) fixes projective \(N=T_0 X-T_1\). The true fifth \((C-a)z\), adjusted by the genuine dirty and fifth spare axes, matches the scalar fit \(p\) through the current, with \(p(a)=0\). Its degree-six leading coefficient vanishes by its actual \(\mathfrak w\)-test, so the compensated advance gives \(Jp\) in the measured sixth on all \(D\). This requires the highest quadratic cofactor to vanish on each four-set \(U\subset D\):
\[
        \sum_{x\in U}\frac{Jp(x)}{P_U'(x)}
                      \prod_{y\in U\setminus\{x\}}z_y=0.
\]
The exact unit in every one of these thirty roles contradicts it, without dividing any candidate reading.

If \(\kappa=0\), then \(w_a=-\delta^2\ne0\).
The \(n=N\) affine shape on \(D\), the two genuine axes and
the three sixth shifts give the clean-old-\(a\) contradiction
of §18.29 verbatim, without a measurement at old \(a\).

**Shared replay.**

Use the [shared replay](dirk14-six-proper-current-repeat-replay.py) option \(\texttt{--physical-ten-one-active-unmeasured-old-a}\), which reuses the tracked clock provider. At \(1237,100279\), respectively, the existing cardinal products and the \(6,30,30\) products for \(T_0\), \(T_1-\tau T_0\), and the cleared \(Jp\) cofactors are
\[
              [33,1114,786,542],\qquad[21935,10233,79569,30036].
\]
Only clock-field units and known profile coefficients are reduced; all older typed, signed and Cramer guards are unchanged. Together with §§18.28–18.29, which cover a nonzero old \(a\)-tap, this excludes the one-active inventory with exactly one silent strict old \(a\) in the stated zero-pool mask. Multiple strict \(a\)-copies are not covered.


### 18.31. The first proper weighted row is at least eleven

**Scope.** In the real ordinary width-twenty DIRK14
six-proper, twelve-dead, live-literal-origin chart of §18,
physical ten is impossible for the first proper weighted row.
This is not a tableau existence statement or an unrestricted stage bound.

**Census.** Section 18.9 rules out all earlier positions and
§18.10 rules out a current clock \(a\) with no strict old copy.
Sections 18.26 and 18.26a–c rule out \(M\ne0\). If \(M=0\) and
there is just one old \(a\), §18.25 covers its active cube.
If it is silent, the leading proper cube \(d_2=c_2^3/6\ne0\)
still gives at least one active block. The two strict excesses
off \(a\) allow at most two active blocks; two require the two
off-current doubles of §18.27, and one is §§18.28–30, split
by the actual old \(a\)-tap and measured fifth rank. Thus only
zero \(M\) with strict \(a^3\) or \(a^2t^2\) remains.

**Actual carriers.** Keep the §18.5 bank, \(P=P_S,\ H=XP\)
and \(D=S\setminus\{a\}\). At most two numerical blocks are
cubic-active. Both rows kill each by the zero \(\beta\)-pools
and the true \(\mathfrak w d,\mathfrak w Cd\). Causally
concentrate the cubes, carrying the seed and both rows.
The dirty axes are ignored by both rows, with grade three
for one, and two real fourth lifts via \(d,Cd\) for two.
At each \(D\)-label focus \(\beta\) on its latest nonzero
passive tap and normalize its nonzero seed by \(\omega_x\).
At a pair of passive \(a\)-sites focus \(\beta\) if nonzero,
otherwise \(\mathfrak w\). This leaves either one passive
\(a\) and one spare at \(\tau\in D\) (one active block at
\(a\)), two passive \(a\)'s (one active block, put \(\tau=a\)),
or one passive \(a\) and no other spare (two active blocks).
The strict original first two proper seeds remain genuine.
On the passive \(a\)-block the actual seeded pools are
\[
             B_a=\omega_a-\delta,\qquad
             W_a=\kappa/H'(a)-\delta^2.
\]
A nonzero raw \(\beta\)-tap at \(a\) is a sixth measured
coordinate, even if its carried seed is zero; normalize
it only if seeded. With no such tap the measurements are
the five \(D\)-sites. If every passive \(a\)-seed is zero,
then \(\delta=\omega_a\) and \(\kappa=\delta^2H'(a)\ne0\).
The current stays untouched, and no rooted square is
asserted for a changed seed.

**Two genuine fourth axes and a single passive \(a\).**
This also treats a genuinely fourth hidden spare below.
If the passive \(a\)-site is seeded, use §18.27 after
normalization: its two axis lifts are only used to match
actual inputs and for the sixth dimension budget. Its
fully aligned Cramer branch includes that possible
off-measurement seed. With at least one raw old \(a\)-tap,
its distinct-seeded cyclic bank uses the no-spare test of
§18.42 without fixing a value for the old \(a\)-read.

If this site is unseeded, \(\kappa=\delta^2H'(a)\ne0\).
The first two distinct seeded nonaxis labels are in \(D\);
the actual two fourth axes match §16.9's hull pair, since the
old \(a\)-mark vanishes. The fifth rank on \(D\) is at least two. If
both raw \(a\)-taps are zero, the aligned fifth fills
\(\langle B_2,B_3\rangle\); its shift gives four independent
measured sixths besides the two axes, impossible.
Otherwise projection to \(D\) is injective on the passive
fifth by the two row tests. The hyperplane with normal
\(((x-a)\omega_x)_{x\in D}\), the sixth budget three on \(D\)
and the true-shift lifts of §18.27 give measured fifth/sixth
\(z\mathcal P_1,z\mathcal P_2\). If the raw \(\beta\)-tap
at \(a\) is nonzero, the three paid \(\beta\)-moments
and the \(\mathfrak w(C-a)z\) test give the binary
\(D\)-profile of §18.27's first chart. If it is zero
the moments give that section's second binary profile.

Let \(T\subset U\subset D\) be the first three and four
proper measurement clocks. With \(K_R=XP_R\), the inputs
of both \(K_T,K_U\) through the last selected site match
the two fourth axes: even an earlier \(a\)-site has zero
scalar seed. Thus \(JK_T,JK_U\) are genuine fifth/sixth
reads and impose the two cleared highest cofactors
\[
       \sum_{x\in R}\frac{JK_R(x)}{P_R'(x)}
                     \prod_{y\in R\setminus\{x\}}z_y=0
          \qquad (R=T,U).
\]
Their padded binary degrees are two and three. The
[shared replay](dirk14-six-proper-current-repeat-replay.py)
mode `--physical-ten-seed-zero-old-a-two-hulls` checks
their padded Sylvester on \(6\binom54\binom43=120\) nested
roles per profile. The clock, shape-pivot and two products
are \(731,1197,[536,1211]\) at \(1237\), and
\(3034,69288,[59496,1770]\) at \(100279\). Thus no
projective point survives, by the same ordered-root lift;
no candidate read is divided.

**One axis, rank-three fifth geometry.**
The true \(z,Cz,C^2z\) fifth lifts of §§18.28/30 and
their sixth shift apply: with six raw reads the \(\beta\)
normal has no invariant line, and with five the fifth
fills \(G\mathcal P_2\), \(G_x=1/(\omega_xP_D'(x))\).
The \(D\)-profile is \(N/(\omega_x P'(x))\) with nonzero
affine \(N\) in six geometry, or \(G\) in five.

For \(\tau\ne a\) use §18.28 or §18.30, respectively.
With \(\kappa\ne0\) their compensated mask \( (X-a)(X-\tau)\)
erases all old \(a\)-reads, and neither the signed
\(\tau\)-contrast test nor \(T_1-\tau T_0\) uses an
\(a\)-seed. With \(\kappa=0\) the sole passive \(a\)-seed
is nonzero by the two pools, as required in the old
proofs. For \(\tau=a,\kappa\ne0\), the true fifth mask
\((C-a)C^jz\) erases both old \(a\)'s; it gives the
signed §18.1 pair (\(j=0,1\)) in six geometry or
\(\kappa T_0=0\) (\(j=0\)) in five.

For \(\tau=a,\kappa=0\), the passive \(a\)-seed vector
is nonzero. If the \(z\)-pair is proportional to this
seed, let \(\ell\) be the same-clock row annihilating it.
It kills the full strict sixth. The true degree-five
scalar primitives calibrate the pools of \(\ell A\)
to \(L/H'\), and its true tests on the masked fifths
\((C-a)C^jz\) give the same signed pair or \(LT_0=0\).
Hence all singleton taps vanish, the actual dirty
tap vanishes by \(\ell Ad=0\), and the \(a\)-pool
makes \(\ell A\) a multiple of \(\ell\).
If the \(z\)-pair is not proportional, use its earlier
zero read with nonzero seed, or clear the later read
by causal subtraction; the resulting nonzero seed
normalizes to one. The site is genuinely sixth-clean.
Subtract its row \(\beta^c\) from the current \(\beta\).
The identical paid masked fifths make the numerical
pools of \(\beta-\beta^c\) zero. The dirty tap vanishes
by the true \(Ad\), and the other nonclean \(a\)-tap by
the true \(z\)-read. Singleton and literal taps agree.
Causality and the zero \(a\)-pool now give
\(\beta-\beta^c=\delta(e_{\rm current}-e_c)^{\mathsf T}\).
Either same-clock seed annihilator is invariant under
\(A,C\), contrary to full \(E_{11}^+\).

**One axis, lower rank.**
The true first-two distinct seeded nonaxis fourth hull
in §18.29 has two nonzero readings. At least one is
measured unless there are two unmeasured spares at
distinct clocks. In that exception zero fourth geometry
would put the two readings on those seeded spares, and
\(\mathfrak w,\mathfrak w C\) kill both spare taps.
The aligned §18.30/§16.10 proof applies (their distinct
nonzero spare seeds have just been earned). Otherwise
the fourth and fifth measured ranks are one and two
by the nonzero \(\beta\) normal and clock growth.

If just the dirty axis lies in the fifth measurement
kernel, the actual \((d,Z),(d,Z,CZ)\) flags
\(Z=Ad/d_2\) give the typed 1260 test of §16.10.
All first distinct labels there are chosen by genuine
seed; the first two original head reads and actual
earlier repeated columns are retained. With two
unmeasured raw \(\mathfrak w\)-taps at distinct clocks
this is the only possible kernel: an extra invisible
fifth and its shift would consume two more invisible
sixth dimensions, leaving fewer than three measured.
For two spares at the same \(a\), the focus leaves
at most one nonzero raw \(\mathfrak w\)-tap; if there
is none the aligned Gram contradicts the nonzero
fourth geometry. In the remaining cases an extra
hidden lift is the sole raw-ignored spare. If fourth,
use the two-axis argument above, or §16.9's independent
\(\tau\)-pair when removing the only passive \(a\)
leaves exactly \(0,D\) and the raw-sighted \(\tau\)-spare.

For a fifth-only hidden lift, the genuine fourth
generator \(z\) and its first two shifts fill the
measured sixth, with both axis inputs compensated
by their paid lifts. The following existing tests
then apply to the actual matching, not hypothetical
new scalar donors.
* Six raw measurements and \(\kappa\ne0\): §18.29's
  \((C-a)z\) probe includes the current and kills
  every \(a\)-input, even a seed-zero raw measurement.
  Its true fifth adjoint test pays the degree-five
  fit and the binary test on \(D\).
* Six measurements and \(\kappa=\delta=0\): \(a\) has
  seeded tap \(\omega_a\), and \(\mathfrak w=0\)
  since both hidden taps are zero. The true last
  measured column \(l\) thus has diagonal \(a-l\);
  all later raw \(\beta\)-taps, including the current,
  are zero. The §18.29 last-column test compensates
  the hidden fifth site regardless of its clock.
* Five measurements and the only passive \(a\) is the
  hidden fifth: the actual \(0,D\) carrier has only
  the raw-sighted \(\tau\)-pair after compensation.
  The diagonal remains \(\omega_a\) and \(W_a=0\).
  This is the §18.30 reuse of §16.10's last-column
  test, with the removed \(a\)-seed not used as a donor.
* Five measurements, passive \(a\) remains, \(\kappa\ne0\):
  the genuine \((C-a)z\) fit, including the current,
  has projective \(D\)-numerator \(T_0X-T_1\) by
  \(\mathfrak w(C-a)z=0\). Its top coefficient is
  zero by the same paid fifth mask. This is the
  fixed quartic test of §18.30.
* In either geometry with \(a\) remaining and
  \(\kappa=0,\delta\ne0\), the sole nonzero strict
  \(\mathfrak w\)-tap has \(a\)-pool \(-\delta^2\);
  the seed is nonzero. Its actual \(z\)-read is
  zero, hence the site is sixth-clean. The affine
  \(D\)-numerator and true advances of \(d,e_s,z,Cz\)
  of grades \(4,6,5,6\) give §18.29's clean-old-\(a\)
  comparison. Both rows ignore the hidden fifth
  even if it shares \(a\); no grade-seven clean
  read is used.

Five-measurement geometry forces \(\delta=\omega_a\ne0\), so this
exhausts the remaining ranks and physical-ten inventories.


### 18.32. A unique physical-eleven current needs zero cubic pools

Keep the exact six-proper live-origin width-twenty mask of
§18. If the first proper weighted row is through physical
eleven and its clock \(a\) has no strict earlier copy, then
\(M=0\). Section 18.31 already forces that row to be eleven.
This leaves either a strict current-clock copy or zero cubic
pools at that position, not an unrestricted stage claim.

**Actual contrast space.** Use the true \(\beta,\mathfrak w,d\)
of §18.5. The unique \(a\) has \(\delta=\omega_a\ne0\), hence
\(\kappa=\delta^2(XP_S)'(a)\ne0\). Suppose \(M\ne0\).
The current cube is zero, so \(M=\eta(X-a)\), and the cubic
pools strictly at the five labels \(D=S\setminus\{a\}\) are
\(\eta/P_D'(x)\). All five labels are active. A label is
*varied* if its actual strict cube values differ. If at most
two vary, use their hull \(Q\) in the genuine fifth
\(\mathfrak w Q(C)d=0\). On each unmasked label its common
cube is \(\eta/[\omega_xP_D'(x)]\), including equal copies.
The actual sum is the signed quadratic mask of §16.1
with the same \(\omega_x\) on \(0,a,D\), impossible for
\(\eta\kappa\ne0\). There are only four excess strict
copies (nine old proper rows), so three or four labels vary.

Let \(R\) record all strict difference reads within each
clock, using one reference per clock and both differences
in a triple. Its zero reads are genuine scalar prefix
profiles. For \(K_7=d\mathcal P_4\), the whole difference
vector at a clock is the polynomial value times that of
\(d\). Thus \(K_7\) has strict rank five and its difference
rank is the number of varied labels, as for \(K_6=d\mathcal
P_3\). The genuine \(\Phi=\Delta^+(XP_D)\) has strict
scalar profile \(-J(XP_D)\), nonzero at each proper label
by the old guard. It is independent of \(K_7\) on the
crop, so strict \(F_7^+\) rank is at least six. If a
nonzero sixth were invisible strictly, it and both
advances would lie in the same at-most-one-dimensional
invisible seventh kernel. This common \(A,C\) eigenline
is \(b\)-orthogonal, contrary to full \(E_{11}^-\).
The true sixth restriction is therefore injective.

A scalar strict sixth \(h\) has a degree-five fit \(p_h\)
on \(0,D\), with \(p_h(0)=0\). The paid \(\beta h=0\)
is the scalar balance \(\sum_D\omega_xh(x)=0\), since
the current pure read is zero. The actual
\(Ah-\Delta^+p_h\) pays \(Jh\) as a scalar seventh on
the strict crop. No current input is presumed matched.

**Four varied labels.** They are four doubles and a
singleton \(y\). The scalar-sixth kernel is one-dimensional
by the four contrasts. The scalar seventh has rank at
most three, and contains the nonzero \(y\)-only strict
profile \(\prod_{x\in D\setminus\{y\}}(C-x)d\).
Consequently its projection to the four varied labels
has rank at most two, and contains \(h,Xh,Jh,J(XP_D)\)
for the nonzero balanced sixth \(h\). This is exactly the
four-label projection test of §15.34 with the all-proper
roles of §16.1, not a claim about seed-zero old inputs.

**Three varied labels.** Write \(U\) for these and
\(a_0,a_1\) for the other two. The genuine sixth
\(\prod_{x\in U}(C-x)d/\eta\) has scalar profile \(f_0\),
zero on \(U\) and \(1/[\omega_{a_i}(a_i-a_{1-i})]\)
on \(a_i\) by the actual pools. Thus \(Jf_0\) is a
genuine compensated seventh; \(f_0,Xf_0\) give the two
unpaired scalar columns. If the true sixth difference
rank exceeds three, choose one sixth independent of
\(R K_7\) on the difference rows. With \(K_7,\Phi\)
it fills the seventh, so its coefficient in any scalar
seventh is zero. The remaining polynomial multiplier of
\(d\) vanishes at each varied label (the full difference
vector there is nonzero, even in a triple). Then
\(Jf_0/J(XP_D)\) must be constant on \(U\), excluded by
the old cross-products.

Otherwise the scalar-sixth kernel has dimension two
and contains a read nonzero on \(U\): balance allows
only one unpaired-only direction. The scalar seventh
has rank at most four, and its two unpaired columns
make the projection to \(U\) at most two-dimensional.
It contains \(J(XP_D),Jf_0,h,Xh,Jh\) with the same
actual balance. This is precisely the three-active
kernel comparison of §16.1, including its adjustment
by \(f_0\) at an unpaired label. Equal unvaried copies
give the same label profiles and neither difference
in a varied triple is discarded.

No new replay is needed. The
[existing all-proper replay](dirk14-twelve-dead-four-label-lobatto-replay.py)
from §§15.34 and 16.1 checks the mask products
\([1197,404,968]\), the \(180/1158\) cross and \(60/552\)
three-label tests, and the \(30/302\) four-label test.
All compensated integrals here use actual forward
word grades and the same fixed scalar coefficients.


### 18.33. Three active cubic labels are impossible at the unique eleventh receiver

**Scope.** Keep §18.32 with first proper weighted row at
physical eleven and no earlier copy of its clock \(a\).
Its zero cubic pools cannot have exactly three active
numerical labels in the strict prefix. The one- and
two-active cases and any repeated current are separate.

Let \(D=S\setminus\{a\}\), \(Q=XP_D\), \(H=(X-a)Q\).
There are four strict extras; the actual current has
\(\delta=\omega_a,\ \kappa=\omega_a^2H'(a)\).
Both raw rows ignore each active block by the zero
cubic pools and the three paid \(\mathfrak w C^jd\) tests.
Causally concentrate the cubes, and then the passive
\(\beta\)-taps with their nonzero seeds. This gives three
real fifth axis lifts via \(d,Cd,C^2d\), five unit-seeded
measurements on \(D\), and one spare \(s\) at \(\tau\in D\)
with arbitrary seed \(\gamma\) and zero raw \(\beta\)-tap.
The dirty heads keep their original seeds, and both
rows ignore them. All lifts and comparisons are causal
prefix assertions; no rooted square is used after a shear.

**Rank zero.** The measured fifth has rank at most one.
If zero, a fifth spare axis would leave measured sixth
rank at most one, while the first-two hulls \(Jp,J(Xp)\)
of §16.9 give independent sixths by matching all four
actual fifth axes. Hence all passive sites are fifth-clean.
The fourth is \(d\mathcal P_1\): if it filled all three
axes, the marked \(X(X-y)\) at the first seeded passive
proper row would give a nonzero fifth there. Its actual
grade-four scalar rule forces all three seeded dirty
heads earlier and \(y\) distinct from them by the short
hull guard. The actual \(Ad=ACd=0\) and affine fourth
then give the 840/90187 first-clean test of §15.10,
as in §16.8. An earlier zero-seed passive row has no
marked scalar or cubic input to those equations.

**Rank one.** The two paid \(\beta\)-moments on \(D\) make the
generator \(z\) and its clock advance independent on the measurements.
They fill the passive sixth, including the spare. The three true fifth
axes pay its hidden marks for §16.7a, without a pair-alignment or
last-site hypothesis. The [former last-column and seventh proof](https://github.com/dzhang314/RKResearch/blob/97bc942e4c3c2a7f08b43293bc947a5bc255bba0/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1833-three-active-cubic-labels-are-impossible-at-the-unique-eleventh-receiver)
and its \texttt{--physical-eleven-unique-three-active} mode remain
available as historical regression checks.


### 18.34. The physical-eleven receiver needs an earlier copy

**Scope.** In the exact width-twenty, six-proper, twelve-dead,
live-literal-origin ordinary DIRK14 mask of §18, if the first
proper weighted row is physical eleven, its clock already occurs
strictly earlier. This does not exclude repeated-current eleven.

By §18.32 a unique current \(a\) has zero cubic pools. Its
leading actual cube \(d_2\ne0\) rules out zero activity.
Four active labels use all four extras as distinct pairs.
The forward §16.8 proof needs only the true local zero pools,
the original seeds and the grade-seven-clean receiver:
the 840-role first-clean gate, the proper copy tests and the
720/64359 unpaired norm have all the required proper roles.
Three active labels are §18.33. It remains to exclude one or two.

**True lower ranks.** Put \(D=S\setminus\{a\}\). Concentrate the
\(k=1,2\) cubes and the actual passive \(\beta\)-taps as in §18.33.
The dirty axes' two raw rows vanish by the paid cubic moments.
There are \(s=4-k\) spares, five \(D\)-measurements, and just the
six strict scalar nodes \(0,D\). The axes cost at most four and the
passive fifth \(W\) has dimension at most \(s\).

Two genuine fourth axes and passive fifth rank at most one are
impossible by §16.9: through the first two distinct seeded passive
reads the hull pair matches using just those axes, so the actual
passive fifth has rank at least two.

With one dirty axis and at most two passive fifths, the actual
fourth has \(Z=Ad/d_2\) nonzero at the second original proper
row by its degree-two cardinal. A fourth eigenline has no
measurement by \(\beta\), and can be sheared to an invisible
fourth coordinate, reducing to the two-axis argument.
Otherwise the passive fourth is a line and \(W=(Z,CZ)\).
Normalize all surviving nonzero passive seeds before the
§15.25/§16.10 typed 1260 test of the actual flags
\((d,Z),(d,Z,CZ)\). Its first distinct seeded labels,
separate actual dirty tap and pooled identical repeated
donors are unchanged; no reflected condition is used.

**Full rank and the cyclic passive bank.** If \(W\) fills
dimension \(s\) but has zero geometry, the spares and dirty axes
are four actual hidden fifth inputs. They match the hull pair of
§16.9 through the first two measured labels. Its polynomials still
have degree at most four, so §2 gives measured sixth rank two,
contradicting the rank cap \(5-4=1\).
For nonzero geometry, a fifth eigenline is on spares only
by \(\beta\); shear it to an actual fifth coordinate and
compensate it together with the dirty axes. Both its
raw taps are zero. This drops the passive dimension and
spare count by one and preserves measured geometry.
Repeat. With \(1\le m\le3\) spares left, \(W\) is
\(z\mathcal P_{m-1}\) and the sixth is \(z\mathcal P_m\)
passively: the one-dimensional clock exit costs at most
one dimension per required shift, and a dependence would
give an eigenline. These shifts have genuine fifth lifts
after the hidden-coordinate corrections, and the last is
a sixth. For \(m=1\) the three hidden fifth axes pay all marks
of §16.7a on the seeded proper \(D\)-reads. For \(m=2,3\) the
\(m+1\) paid \(\beta\)-moments give
\[
        z_x=G_xN(x),\quad G_x=1/(\omega_xP_D'(x)),\quad
        0\ne N\in\mathcal P_{3-m}.
\]

A row annihilating the seed and \(z\) separately on each
passive fibre kills the true sixth. Its advance ignores
all hidden taps by their actual sixths; its degree-five
scalar tests kill all pools on \(0,D\). Its true tests on
\(C^jz,\ 0\le j<m\), now separate the \(z\)-sums at the
at most \(m\) repeated clocks. Thus the space of such rows
is \(A,C\)-invariant and kills the seed, which contradicts
full \(E_{11}^+\) unless it is zero. Consequently the
\(m\) spares are at distinct clocks, each in a pair
with nonzero actual contrast.

**Actual last column, \(m=2,3\).** The passive primitive
takes \(G(p)=p(C)g\) to \(G(Jp)\) modulo \(z\mathcal P_m\)
for \(\deg p\le5\), by hiding only the genuine paid axes;
it takes the genuine fifths to \(z\mathcal P_m\).
At a last passive singleton, its cardinal marks exactly
its column. The earlier zero typed difference at a pair
kills the correction there, wrongly giving a zero
proper cardinal integral. Hence the last site is a mate
at some spare clock \(\tau\).

If its earlier mate is unseeded, the earlier \(z\)-read
is nonzero and at the zero-seed spare. Its zero read in
the last measured column kills the correction at \(\tau\).
The actual diagonal and \(\mathfrak w\)-pool give exactly
the old §16.10 30/859 test, with the unchanged current
tap \(\omega_a\). Otherwise let \(R\) be the other spare
clocks and \(f=P_R(C)z\in W\). Fit scalar \(p\) on \(0,D\)
to \(f\) off the last passive site: at the earlier
\(\tau\) use its genuinely nonzero seed, and at every
other \(\rho\in R\) the physical pair has \(f=0\).
The input \(G(p)-f\) is supported on the actual last
column by the nonzero contrast, even if the last
mate is a zero-seed spare. Its earlier zero typed
differences force the correction polynomial to have
the factor \(P_R\). The earlier genuine seeded reads
therefore require
\[
 Jp(\rho)=0\ (\rho\in R),\qquad
 Jp\in p\mathcal P_1\text{ on }D\setminus R,\qquad
 p(x)=P_R(x)G_xN(x)\ (x\ne\tau,\ x\in D).
\]
Here \(p(0)=0\) and \(U=p(\tau)\) is free. For \(m=2\)
the first equation fixes \(U\) by a nonzero
\(JL_\tau(\rho)\); the four cleared triple cofactors
of the affine fit span all binary cubics in the
two coefficients of \(N\). For \(m=3\) the two
\(Jp(\rho)\) equations have nonsingular coefficient
matrix in the constant \(N\) and \(U\).

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode `--physical-eleven-unique-low-active` checks
the \([120,180]\) roles. The pivot and two exact matrix
products are \([532,483,286]\) at \(1237\) and
\([78608,46545,96219]\) at \(100279\). Lifting the
minors by §13 excludes these nonzero \(N\)'s before
any candidate read is divided. This completes the
unique-current census, not the repeated-current chart.


### 18.35. A sole old current copy at eleven cannot be active with zero cubic pools

Keep the exact real ordinary width-twenty six-proper,
twelve-dead, live-literal-origin mask of §18. Suppose the
first proper weighted row is physical eleven, at \(a\),
with \(M=0\) and exactly one strict old \(a\)-site, at which
the cubic is nonzero. This slice is impossible; silent
or multiple strict old \(a\)'s are not covered.

The old \(a\)-tap of \(\beta\) is zero by its actual
cubic pool, so the unchanged current diagonal is
\(\delta=\omega_a\). There are three extras off \(a\),
giving \(1\le k\le4\) active labels including \(a\).
For \(k\le3\) the genuine \(\mathfrak w C^jd\) tests
separate them, so \(\mathfrak w\) also ignores the old
\(a\) and \(\kappa=\delta^2H'(a)\). Causally concentrate
the dirty axes and focus the passive taps. All original
first seeds and the current are retained. The old \(a\)
is one of \(k\) genuinely paid axes of grade at most
\(k+2\); the strict passive carrier is exactly \(0,D\)
with five proper measurements and \(4-k\) spares.

Thus the one- and two-active tests of §18.34 apply with
the actual old \(a\)-marked inputs compensated. Its
invariant rows kill the old tap by the paid dirty-axis
advance **before** calibrating the pools on \(0,D\).
For \(k=3\), the same actual carrier gives §18.33's rank-zero
test or §16.7a's genuine rank-one veto. The latter matches any
nonzero old \(a\)-mark using its true fifth lift strictly before
the current; no separately compensated seventh is needed.

For \(k=4\), there are three active \(D\)-pairs and two
\(D\)-singletons. Use only the raw \(\beta\) concentration:
the three pairs and the old \(a\) give four distinct
seed-one dirty heads with zero raw \(\beta\)-taps, and
five proper measurements. No fourth \(\mathfrak w\)
test is used. The local forward §16.8 proof then has
its exact sixth rank, first-clean and copy/unpaired
roles (840/90187, proper 720-role copies, 720/64359).
Those roles test the actual local proper tuples without
an omitted-receiver parameter, so they include \(a\)
as a dirty head. No new arithmetic is needed.

### 18.36. A silent old current with three varying clocks needs the cyclic fifth

Keep the exact physical-eleven mask of §18 with \(M\ne0\) and
all earlier \(a\)-cubes zero. Suppose three distinct off-current
clocks \(T=\{t,u,v\}\subset D=S\setminus\{a\}\) vary in their
actual cubic reads. The nine strict dead rows then have one old
\(a\), three \(T\)-doubles and two \(D\)-singletons. We show
\(F_5^+=d\mathcal P_2(C)\) in this exact inventory; the cyclic case
is treated in §18.38. No diagonal or adjoint assumption is used.

On the actual prefix through eleven, let \(R\) take all four
within-clock differences, and put \(K_j=d\mathcal P_{j-3}(C)\).
Here \(M=\eta(X-a)\), \(\eta\ne0\); all five \(D\)-labels are
cubic-active and \(RK_6=RK_7\) has rank three. For a scalar
sixth profile \(f\), interpolate its reads by \(p\) of degree at
most six on \(0,S\). The genuine seventh \(Af-\Delta p\)
reads \(Jp\) on this prefix, including the current diagonal.
Write these scalar reads as \(Jf\). Also \(Xf\) has a seventh
lift, and \(\beta f=0\).

The scalar sixth \(f_0=\prod_{\tau\in T}(C-\tau)d\) is supported
at the two singleton labels, with both reads nonzero. For any
pair \(t,u\) in \(T\) its fit is \(\eta(p_1-vp_0)\), where \(v\)
is the remaining label and \(p_j\) are the §18.12 two-mask fits
with values \(x^j(x-t)(x-u)(x-a)/(\omega_x P_S'(x))\) on \(D\),
zero at \(0,a\). The checked two-primitive determinant at \(t,u\)
implies \(Jf_0\) is nonzero at at least two labels of \(T\).
A scalar column in \(K_7\) must vanish at all three by the
physical differences. Thus \(K_7\) and this genuine seventh give
six independent prefix reads. The invisible-line argument of
§18.32 makes the sixth prefix restriction injective.

In fact \(RF_6^+\) has rank four. If its rank were three and
did not grow at the seventh, the seven paid scalar cardinals
would give a proper rank-ten causal plateau on eleven sites.
If it did grow, the two-dimensional scalar sixth space \(U\)
would have \(U+XU\) and \(JU\) in the at-most-three-dimensional
scalar seventh. No clock eigenline lies in \(U\): the pure
reads at \(0,a\) are zero and the other scalar weights are nonzero
in the \(\beta\) test. Thus \(U+XU\) has dimension three, and
\(U=\langle h,Xh\rangle\) by the kernel of advancement modulo
\(U\). The scalar seventh is supported on \(\operatorname{supp} h\).
As \(f_0\) is an affine clock multiple of \(h\), this support
contains at most one label outside the two singletons, contrary
to the two nonzero varied reads of \(Jf_0\).

The true rooted square has contrast in \(RK_6\), so lies in
\(K_6\): that is the whole inverse image of this rank-three
contrast in the five-dimensional sixth. Consequently each
varying pair has one zero cube and one nonzero cube. If
\(F_5^+\ne K_5\), choose a genuine fifth \(z\notin K_6\):
otherwise \(F_5^+=K_6\) and its clock advance would give
\(F_6^+=K_7\), with only three contrasts. The extra sixth
contrast of \(z\) is at old/current \(a\), with zero current
read. Hence \((C-a)z\in K_6\), making the three cubic-zero
off-current rows truly sixth-clean. The six independent
sevenths \(K_7+\mathbb Rz\) vanish there, leaving seventh trace
rank at most one on those sites.

In \(XP_T\mathcal P_2\), matching the six other strict proper
marks by a true sixth costs at most one condition: the five
active \(D\)-reads detect \(K_6\) and the old \(a\)-read detects
\(z\), so the sixth image there has rank five. These fits also
match the three clean rows and literal zero, giving a full strict
fit on a space of dimension at least two. Section 2 with \(k=7\)
gives the same rank at the three clean seventh reads, contradicting
the cap one.

No new arithmetic is needed. The [existing replay](dirk14-six-proper-current-repeat-replay.py)
\(\texttt{--physical-ten-off-doubles}\) tests the sixty
two-primitive determinants used above (products \(1013\) at
\(1237\) and \(88659\) at \(100279\)). Other multiplicities,
\(M=0\), and the unrestricted width are unaffected.


### 18.37. A sole silent old current at eleven cannot have three active doubles

**Scope.** Keep the exact six-proper live-origin ordinary
DIRK14 width-twenty mask of §18, with first proper
weighted row at eleven, \(M=0\), just one strict old
\(a\)-site, and its cube silent. This excludes exactly
three active old labels, independently of the actual
diagonal and the raw tap at old \(a\). The lower-active
and multiple-old-\(a\) cases are separate.

There are three excess strict sites on \(D=S\setminus\{a\}\),
so all three active blocks are doubles. The two actual rows
ignore the three concentrated axes by the zero cubic pools
and the paid \(\mathfrak w C^j d\) tests, \(j\le2\).
Causally focus the passive \(\beta\)-taps in \(D\), carrying
the seeds. The three dirty axes have real fifth prefix lifts
via \(d,Cd,C^2d\). All six distinct proper **passive** sites
are now unit-seeded, including the old \(a\) whether its
raw \(\beta\)-tap vanishes or not.

Passively the fifth has rank at most one. Rank zero gives
the usual first-clean §15.10 gate: the fourth cannot fill
all three axes (use the marked \(X(X-y)\) at the first
seeded passive proper \(y\)); fifth cleanliness then puts
all three heads earlier and \(y\) distinct from them.
If the nonzero fifth line were a clock eigenline, the
true \(\beta\) test confines it to old \(a\), giving a fourth
invisible fifth axis. With just the seeded \(0,D\) outside
these axes, §18.34's four-axis hull obstruction applies. Thus the passive
fifth/sixth are \(\mathbb R z,z\mathcal P_1\).
The three paid fifth axes and the six true proper seeds give
§16.7a, including the actual old \(a\)-read whether or not its
raw tap is nonzero. The
[earlier first-four and seventh proof](https://github.com/dzhang314/RKResearch/blob/97bc942e4c3c2a7f08b43293bc947a5bc255bba0/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1837-a-sole-silent-old-current-at-eleven-cannot-have-three-active-doubles)
and its \texttt{--physical-eleven-silent-old-a-three-active} replay
remain as historical regression checks.

### 18.38. A silent old current with nonzero cubic cofactor is impossible at eleven

Keep the exact real width-twenty order-fourteen six-proper
live-origin mask of §18. Suppose the first proper weighted site
is physical eleven, \(M\ne0\), and all old \(a\)-cubes are zero.
Section 18.12 excludes at most two varied clocks. The nine
strict dead sites allow at most three; in that last inventory
§18.36 gives \(F_5^+=d\mathcal P_2(C)\) and \(d^{\odot2}=dQ_3(C)\).
Thus the three varied \(D\)-pairs each have one zero and one
nonzero cube. The five nonzero strict cubes are at distinct
\(D\)-labels \(D=S\setminus\{a\}\). A cubic-zero row is fifth-clean:
before four active proper rows the short marked hull or, for
a distinct clean fourth, the actual §15.10 first-clean test
(840/90187) excludes it. Hence the first four physical proper
rows \(r,s,w,x\) are active and distinct. The clock advance
also gives \(F_4^+=d\mathcal P_1(C)\).

Let \(B\) be the two singleton labels of \(D\), and put
\(M=\eta(X-a)\). The projective active cube model has
\(h_b=\eta_* K_b\) for \(b\in B\), \(K_b=1/(\omega_bP_D'(b))\),
\(\eta_*\ne0\), and \(\sum_D h_y/P_D'(y)=0\) by the cubic
multiplier. It is linear in \(\eta_*\) and two varied cube
values. The checked sum \(\sum_B K_b/P_D'(b)\ne0\) earns
independence of any three leading models with at most one
singleton. Use the actual §18.13 \((R_0,R_1,R_2)\) moment
solves, retaining the fourth diagonal.

With two leading singletons, set \(\eta_*=1\); \(R_0\) is a
quadratic in the third free value. Leave the fourth cube \(H\)
free. The existing division-free residual \(B_2K^2-B_1LK+B_0L^2\)
has degree at most ten in the free leading value by the
homogeneous quartic bounds. Its checked quotient norm and the
quadratic leader exclude this case.

Otherwise use \((R,S,W)=(h_r,h_s,h_w)\) as homogeneous coordinates
with \(R=1,U=S/R,V=W/R\). The fourth model \(H\) is linear. If
it is the second singleton, \(H\) is a multiple of the actual
nonzero leading singleton cube \(q\). Both fourth residuals
are divisible by \(q\): the unmarked fourth RHS carries
\(RSW\), and every added term and subtraction carries \(H\).
After division they are homogeneous cubics of \(V\)-degree
at most two. In the other case they are the usual quartics
of \(V\)-degree at most three. In both cases the fourth
residuals and \(R_0\) vanish at \((1,0,0),(0,1,0)\).
Even after division, the remaining product of two early
cubes is zero at these axes, and the scaled third taps,
\(F_x^*\) and \(Y_x^*\) vanish there; the other added terms
carry \(W\).

For a fourth residual of homogeneous degree \(g\) and assigned
\(V\)-degree \(b\), its padded resultant against \(R_0\) is
\(\epsilon^{-b-2g}\) times the resultant at
\((R,S)=(\epsilon,1)\) when \(U=1/\epsilon\).
The two axis roots give a factor \(U\) and degree at most
\(b+2g-1\), namely ten or seven. Remove only this \(U\)
factor (both leading cube values are nonzero), then test
the two projected quotients for coprimality. No higher
valuation, diagonal division or unproved clock order is used.

The [shared runner](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-eleven-silent-current-cyclic}\) uses
the unchanged actual-four provider. At \(100279\) the geometric
sum product is \(93243\); the one-singleton, two-leading-singleton,
and three leading positions of the singleton when its mate is
fourth have counts \([2880,2160,720,720,720]\) and nonzero
products \([58445,92080,4621,4621,18458]\). All projected degrees
and removals precede reduction; the unit leaders give the
split lift of §13. This completes only the stated
\(M\ne0\), all-old-\(a\)-silent physical-eleven slice.

### 18.39. An active old current at eleven needs further cubic variation

Keep the exact six-proper live-origin mask of §18. Suppose the
first proper weighted row is physical eleven, \(M\ne0\), and at
least one old \(a\)-cube is nonzero. A label varies when its
actual cubes through the receiver differ. We exclude no off-\(a\)
variation for all adjoint cofactors, and only one off-\(a\)
variation if \(\kappa\ne0\). Extra equal physical copies do not
change either test.

If only \(a\) varies, every off-\(a\) cube is
\(M(x)/(\omega_xP_S'(x))\), using the summed true tap in its fibre.
The §18.11 fits of \((C-a)C^jd\), \(j=0,1\), still match all
inputs through eleven. Its \(G_0,G_1\) guard makes at least one
compensated scalar seventh independent of \(d\mathcal P_4\).
If a model cube vanishes, the old single-surviving-term guard
uses its actual zero read, without dividing by it. If \(a\)
has at least three levels, the rooted square completes these
six directions to a seventh basis. The scalar cardinals,
\(d,d^{\odot2}\) already fill the rank-nine read space at six
(constant off \(a\), quadratic in \(d\) at \(a\)), giving a
proper causal plateau.

With two levels, the state-affine space is paid at six and
has rank eight. Any sixth outside it would use the sole
available seventh direction outside it and again plateau.
Otherwise take the rows \(W\) with zero seed and cubic pairings
separately on **every** prefix fibre. For \(v\in W\),
\(\ell=vA\) kills \(E_5^+\), so its scalar pools are
\(\rho/(XP_S)'(x)\). The two genuine tests
\(\ell(C-a)C^jd=0,\ j=0,1\) yield the same §18.1 mask on
\(\rho M\) and force \(\rho=0\). The off-\(a\) cube is uniform
in each fibre, so zero pools kill those \(d\)-pairings,
and the total \(\ell d=0\) kills the remaining \(a\)-pairing.
Hence \(W\) is \(A,C\)-invariant and annihilates the seed,
contrary to full \(E_{11}^+\).

If one other label \(t\) varies and \(\kappa\ne0\), the true
fifth \(f=(C-a)(C-t)d\) is scalar throughout the actual prefix.
Its fit \(p\) has degree at most five by the \(\mathfrak w\)-test.
All unmasked fibres have uniform cubes, so the two-contrast
guard of §18.11 pays the same \(Jp(t),R(a)\ne0\). For the
genuine sixth scalar \(z=Af-\Delta p\), \(Jp(a)=0\) follows
from the actual receiver. The \(t\)-difference and an active
old \(a\) force \(Q_4(t)=Q_4(a)=0\) in a relation between
\(dQ_4\) and \((\alpha+\gamma C)z\); the old top cofactor
\(-\gamma R(a)/P_{S\setminus\{a,t\}}(a)\) makes
\(d\mathcal P_4,z,Cz\) a seventh basis. The rooted square
allows just two levels on each varied fibre. The seventh
read space is then already filled at six by the seven
cardinals and \(d,Cd\), a deficient rank-nine plateau.

The [existing replay](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-ten-repeated-current}\) and §18.11's
unchanged six-role and signed-mask guards suffice. No case
with one varying off-\(a\) label and \(\kappa=0\), a larger
variation inventory, or \(M=0\) is excluded here.

### 18.40. Three two-level contrasts with an active old current cannot be cyclic

Keep the exact six-proper live-origin mask and first proper
weighted stage eleven. Suppose \(M\ne0\), some old \(a\)-cube is
active, and exactly three fibres \(a,t,u\) vary through the
actual receiver, each with at most two cubic levels. We exclude
\(F_5^+=d\mathcal P_2(C)\) in this inventory, without a restriction
on \(\kappa,\delta\).

Let \(R\) be all physical within-clock differences through
eleven, and \(K_j=d\mathcal P_{j-3}(C)\). The true scalar sixth
\(f=(C-a)(C-t)(C-u)d\) has fit \(M_0p_0+M_1p_1\) in the
§18.12 two-mask bank, including any equal old copies and the
current. Advance this true sixth and compensate its scalar fit
to get the genuine scalar seventh \(Jf\). It cannot vanish at both \(t,u\) by the old
two-primitive guard. Thus it is independent of \(K_7\), whose
scalar reads vanish at the varied labels. Six independent
seventh prefix reads give sixth injectivity by §18.32.

In fact \(RF_6^+\) has rank four. Otherwise its rank is three;
no seventh contrast growth gives a proper rank-ten plateau.
With growth the scalar sixth \(U\) has dimension two,
and its at-most-three-dimensional scalar seventh contains
\(U+XU\) and \(JU\) by actual degree-six prefix fits. Nonzero
\(\beta\) weights exclude a clock eigenline in \(U\), so
\(U=\langle z,Xz\rangle\) and the scalar seventh is
\(\langle z,Xz,X^2z\rangle\). Both \(z,Xz\) have true sixth
lifts by membership in \(U\). Since \(f\) is an affine clock
multiple of \(z\) with at most three support labels, \(z\)
omits some \(\lambda\ne a\). Then \(\beta z,\beta Xz,
Jz(\lambda),J(Xz)(\lambda)\) all vanish. This contradicts the
four-by-four guard \(x^jJL_x(r)\), with \(r=a,\lambda\),
\(j=0,1\), \(x\in S\setminus\{a,\lambda\}\), and the degree-six
cardinals \(L_x\) on \(0,S\).

For each varied label the square's contrast is the
sum-of-levels multiple of the cubic contrast. Interpolate
these three sums by a quadratic. Thus \(R(d^{\odot2})\in RK_6\)
and \(d^{\odot2}\in K_6\), the whole inverse image of that
rank-three contrast in the five-dimensional sixth.

If the fifth were cyclic, the fourth would be \(d\mathcal P_1\).
Before the first silent row, equal-clock active repeats have
equal nonzero cubes by the rooted square, so the actual scalar
and marked taps pool on the first distinct active labels.
The first occurrence of a new label keeps its real diagonal.
A silent row before the fourth distinct active label is
impossible by a short hull, or by the actual pooled 840/90187
clean-fourth test when it follows three distinct active labels
and introduces a new clock. The §18.13 first-four solver
therefore applies to the first four distinct active labels,
not necessarily four consecutive rows.

If all six proper labels have nonzero strict cubes, the three
unvaried values are fixed by \(M\) and the nonzero old \(a\)
value is a free coordinate. The active cubes at \(t,u\) follow
by cubic interpolation, giving exactly §18.18's homogeneous
model, without its reflected hypotheses. The old check covers
first-three orders containing \(t\) or \(u\); the §18.13
free-fourth guard, including its nonzero leading constant
profile for \(M(a)=0\), covers three unvaried labels.
Extend the same fixed-model selector to the first three being
\(a\) and two unvaried labels. The existing quotient degrees
and exact factors remain the same.

Otherwise the sole unvaried root \(y\) of \(M\) omits one
cubic label. With \(M\) proportional to \(X-y\), the factor
\(x-y\) cancels in the remaining two unvaried cube values,
leaving \(1/(\omega_xP_{S\setminus\{y\}}'(x))\) up to scale.
This is exactly the §18.38 five-label cubic model with only
the omitted label changed to \(y\ne a\); the actual weights
still evaluate at \(a\). Its free-fourth and sparse exact
nonzero-cube divisions are unchanged.

The [shared runner](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-eleven-active-old-a-cyclic-two-level}\)
checks the thirty scalar pivots (products 328 and 34730 at
\(1237,100279\)), then just the added fixed-model roles.
At \(100279\), all-six counts are \([2160,360,360,360]\)
with Sylvester products \(62244,28784,28784,74842\);
omitted-root counts are \([8640,6480,2160,2160,2160]\)
with products \(88561,16076,98331,98331,94393\).
The same coefficient lifts apply. Noncyclic fifths, genuine
third cubic levels, other variation inventories and other
widths are not addressed.



### 18.41. A silent old current at eleven with two active proper blocks

Keep the exact width-twenty, six-proper, twelve-dead, live-literal-origin
real ordinary DIRK14 mask. Let the first proper weighted row be physical
eleven at \(a\), with \(M=0\), one strict old \(a\) whose cube is zero, and
two strict cubic-active labels off \(a\). This inventory is impossible
for every \(\kappa,\delta\). No one-active, multiple-old-current, or
unrestricted stage bound is asserted.

**Actual passive bank.** Use §18.5's \(\beta,\mathfrak w\),
\(H=XP_S\), current diagonal \(\delta\), and
\(\omega_x=JL_x(a)\) on \(0,S\). The true \(\mathfrak w d,\mathfrak w Cd\)
separate the two active blocks; both raw rows annihilate them. Causally
concentrate the cubes and then the passive \(\beta\)-taps, carrying the seed
and both rows. The two ignored dirty coordinates have true fourth lifts
from \(d,Cd\). The strict passive block has one unit-seeded site at each
proper clock (old \(a\) included regardless of its raw tap), and one
extra site \(s\) at \(\tau\ne a\) of seed \(\gamma\), with raw \(\beta_s=0\).
The old \(a\)-taps are \(\omega_a-\delta,\ \kappa/H'(a)-\delta^2\).
No transformed rooted square is needed.

The passive fifth \(W\) has dimension at most two. Section 16.9's
actual first-two hull pair, compensated by these fourth axes,
gives rank at least two on the passive sites. The seed at old \(a\)
and any early carried spare seed are included when choosing those
first two distinct labels.

A clock eigenline in the two-dimensional \(W\) is confined to the spare or
old \(a\) and ignored by both raw rows. Compensate this true fifth axis.
Zero remaining \(D\)-geometry gives a fourth hidden fifth axis,
the exact four-axis hull obstruction of §18.34. Otherwise the remaining
fifth has a nonzero \(D\)-read and its clock advance is independent by \(\beta(C-a)\); these fill the passive sixth.
The three paid hidden fifth inputs and the actual surviving proper
seeds give §16.7a, whether the compensated input is the spare or old
\(a\). No scalar current fit is used.

Thus \(W=z\mathcal P_1\) and the passive sixth is \(z\mathcal P_2\) by the
one-dimensional clock exit; both \(z,Cz\) have true fifth lifts after
correcting the two dirty axes. The typed contrast \(z_s-\gamma z_\tau\)
is nonzero. If it were zero, the physical pair contrast row kills the
sixth. Its advance ignores the dirty axes and has scalar pools \(R/H'\)
on \(0,S\) by the paid degree-five primitives. A degree-six scalar fit of
either actual fifth \(z,Cz\) would force \(R=0\), making the contrast a
seed-zero invariant row, contrary to full \(E_{11}^+\). Otherwise the fit
\(p_z\) of \(z\) has degree at most four, since its clock advance still
has a degree-five fit. Its compensated sixth gives the polynomial identity
\(Jp_z=p_z q_2\) (degree at most six, seven actual scalar nodes). A nonzero
anchored polynomial whose primitive is a polynomial multiple of itself
is monomial, by degree, the order at zero and coefficient comparison.
But \(\beta(C-a)z=0\) would then give
\(\int_0^a(X-a)p_z(X)\,dX=0\), impossible.

The shared test below now excludes this one-spare bank in either
chronological order. The earlier passive reductions, including the
rank-one transfers, are unchanged.


### 18.42. The shared four-passive-read test

The actual passive fifth and sixth are \(z\mathcal P_1,z\mathcal P_2\),
with true fifth lifts of \(z,Cz\), literal-origin read zero, and genuine
fourth lifts for the removed coordinate inputs. There are at least
four seeded passive proper labels from \(S\), and all other nonliteral
passive clocks also belong to \(S\). Clear any later seed using the first
seeded row of its clock. This causal similarity commutes with the clock
and carries the actual word flags without changing the hidden fourth
lifts. An active raw is a passive seed-zero site with nonzero \(z\).
It need not have a seeded mate.

Let \(R\) be the first four proper seeded passive clocks, \(T\) their
first three, and \(K_U=XP_U\). At seeded sites use seed-divided reads.
The two hull inputs have only actual hidden marks through their cuts,
even if the zero-seed spare has occurred. Match those marks by the
fourth axes. Advancing and subtracting the true degree-four or
degree-five discrepancy pays \(JK_T\) on \(T\) as a fifth and \(JK_R\)
on \(R\) as a sixth, including the last physical row of each crop. The
fixed proper hull integrals are nonzero, so every \(z_x\) on \(R\) is
nonzero. Write \(c_x=JK_T(x)/P_T'(x)\), \(b_x=JK_R(x)/P_R'(x)\).

**No active raw through the fourth read.** Fit the two actual fifths \(z,Cz\)
on \(0,R\) by degree-four polynomials and compensate their hidden
inputs. Their true sixth primitives give \(Jp_j\) on \(R\).
Set \(r_x=1/z_x\). The first two hull tests give
\[
 \sum_{x\in T}c_x r_x=0,\qquad \sum_{x\in R}b_x r_x=0.
\]
Pivot at a member of \(T\) and at \(R\setminus T\), leaving two
homogeneous reciprocal coordinates. For the degree-four cardinals
\(L_y\) on \(0,R\), the two quadratic fits of \(Jp_j\) require the
homogeneous quartics
\[
 \sum_{x,y\in R}\frac{y^j(JL_y)(x)}{P_R'(x)}
              r_x\prod_{v\in R\setminus\{y\}}r_v=0,\qquad j=0,1 .
\]
The invertible homogeneous Sylvester excludes the nonzero reciprocal
pair without excluding an affine chart or dropping any factor.

**One active raw clock through the fourth read.** The genuine \(JK_R\)
sixth has zero at each earlier active raw, so its multiplier in
\(z\mathcal P_2\) vanishes at their common clock \(\tau\). If \(\tau\in R\), its seeded read contradicts the fixed hull
integral there. Otherwise \(h=(C-\tau)z\) is a true fifth nonzero on \(R\),
and \(JK_R/h\) is affine. Put \(r_x=1/h_x\). This and the earlier
\(JK_T/z\) affine fit give three fixed rows
\[
 \sum_{x\in R}x^j b_x r_x=0\quad(j=0,1),\qquad
 \sum_{x\in T}(x-\tau)c_x r_x=0 .
\]
Their signed maximal minors give a fixed projective reciprocal vector,
with all coordinates nonzero. Fit the real \(h\) on \(0,R\) by an
anchored degree-four polynomial \(P_h\). It matches all early raws:
any active one is masked and any inactive one already reads zero. Compensate the hidden
fourth inputs, advance and subtract \(\Delta P_h\). Its genuine sixth
has zero spare read, so \(JP_h/h\) must also be affine on \(R\). The fixed
reciprocal profile fails that test.

**Two or more active raw clocks before the fourth read.** Every distinct
active raw clock forces a root of the genuine quadratic multiplier of
\(JK_R\). Three distinct roots are impossible. With two, \(\tau,\rho\notin R\)
by the fixed nonzero seeded integrals, and on \(R\)
\[
       z_x\ \propto\ \frac{JK_R(x)}{(x-\tau)(x-\rho)} .
\]
The actual \(JK_T\) fifth needs an affine multiplier, so the quadratic
coefficient of \((X-\tau)(X-\rho)JK_T/JK_R\bmod P_T\) is zero.
Reduce in the finite free monic \(P_T\)-quotient at a place above \(5\),
not in a Vandermonde matrix. The proper clocks reduce to \(3\),
\(5JK_T\equiv X^5\) and \(5JK_R\equiv-(\sum_R x)X^5\), a unit
since \(\sum_R x\equiv2\) and \(X\) is invertible there. The
quadratic coefficient reduces to \(-1/\sum_R x\ne0\), a contradiction.

**Replay.** The [shared runner](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--four-passive-reads}\) checks the no-raw and one-clock configurations. For
\(1237,100279\), respectively, the late-spare case has 60 roles and
products \([421,1077,288,651]\), \([46488,51856,86282,39043]\);
the early-spare case has 120 roles and
\([860,1169,53,335,988]\), \([63351,42771,85000,89088,22900]\).
The latter products check the two fixed hull rows, nonzero signed
minors, and both forbidden affine coefficients. These are clock
guards with the §13 split-place lift, not a search in candidate fields.
The [earlier seventh and last-column arguments](https://github.com/dzhang314/RKResearch/blob/6981e20a0fd137a177d82b52a827a147ce12f72c/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1841-a-silent-old-current-at-eleven-with-two-active-proper-blocks)
and [last-old-\(a\) binary proof](https://github.com/dzhang314/RKResearch/blob/6981e20a0fd137a177d82b52a827a147ce12f72c/ai-generated/research/DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1842-the-last-passive-site-cannot-be-the-old-current)
are historical; their executable modes are unchanged.

### 18.43. The active-old-current chart at eleven cannot have exactly two varied fibres

Keep the exact six-proper live-origin mask and first proper
weighted row eleven, with \(M\ne0\) and an active old \(a\).
Suppose the only varied fibres through the actual receiver
are \(a,t\). We exclude this inventory for any \(\kappa,\delta\).
The terminal is live at physical twenty; the strict crop contains
literal origin and nine dead rows, on all six proper labels.

The true fifth \(f=(C-a)(C-t)d\) and its sixth shift have
scalar fits \(p_0,p_1\) through the actual current. The four
other cubes are fixed by their pooled \(\omega\)-taps, so the
five scalar sevenths \(f,Xf,X^2f,Jp_0,Jp_1\) use exactly the
§18.26b determinant \(G(M)\). If independent, these columns
and \(d,Cd\) would fill the seventh with reads affine in
each fibre's cube. The rooted square would force two levels
at each varied label, already giving a rank-nine sixth
state plateau. Thus \(G=0\); its old guards exclude every
proper root of \(M\) and give \(Jp_0(t)\ne0\).

**Two levels on both fibres.** The state space of clock/cube
pairs has rank nine. If all sixths read only these states and
\(p_0\) has degree six, the actual fifth \(f\) adds the seventh
scalar cardinal to \(E_5^+\), and \(d,Cd\) give the two
contrasts. Thus the fifth and sixth coincide on the crop.
If the top coefficient is zero, the §18.11 degree-five fit
and its unchanged \(Jp_0(t),R(a)\) guards give the sixth/seventh
plateau, without needing a nonzero adjoint cofactor.
Otherwise a true sixth \(z\) breaks a state. Then \(dP_4,z,Jp_0\)
give seven independent seventh reads: \(z\) breaks a state,
and any scalar read of \(dP_4\) vanishes at the varied \(t\).
The seventh lies in the nine state functions plus \(z\),
already paid at six. The rank-ten plateau is proper on eleven
physical sites.

**A third level.** Now \(d^{\odot2}\notin dP_3\), and the true
sixth is \(dP_3+\mathbb R d^{\odot2}\). The forward cube sees
all six proper labels by the \(G\) guards. The live-origin
localization of §18.13 gives \(f_5^-\le3\), and the
receiver-free §18.17 minimum gives five or six reverse cubic
labels using the original seeded clocks and true local tests.

The actual mixed sixth cofactor is nonzero: otherwise
\(F_6^-+YF_6^-\) fills the lifted six-dimensional sum of local
dead \(d_x^\perp\)'s by whole-sixth noninvariance and zero total
reverse pools. The true \(6+7\) pairing then forces the rooted
square locally proportional to \(d_x\), contrary to two
unequal nonzero cubes at a clock with a third level.
Take a reverse sixth \(w\) with this cofactor. Its six mixed
pools are a nonzero cofactor line, so \(w,Yw\) give independent
forms on \(D_0=\bigoplus_x\mathbb R d_x\).

With six opposite labels, the linear block tests require
exactly two dead sites per label. The local reverse
orthogonals are \(D_0\), cut by \(w,Yw\) to the true \(dP_3\).
Thus the actual square has nonzero mixed-square pools and
none can vanish by the same cofactor line. Every dead pair
must have two unequal nonzero cubes. But nine strict dead
sites covering all six labels then have three strict doubled
labels, all varying. This is impossible.

With five opposite labels, their five genuine seventh
components give the seven-dimensional dead orthogonal of
§18.17: five local lines and one two-dimensional block.
Cut by \(w,Yw\) to earn a true single-clock sixth \(e_\theta\)
on the latter block, not proportional to \(d_\theta\).
In \(e_\theta=dQ_3+\nu d^{\odot2}\), \(\nu\ne0\).
Two unequal nonzero cubes off \(\theta\) would force
\(\nu=0\) by the two divided zero reads. Hence the third-level
label is \(\theta\) and the other varied fibre has just
\(0,h\). The six directions \(dP_4+\mathbb R e_\theta\)
are independent. The true \(Jp_0\) adds a seventh direction:
if \(t\) has a zero cube the other six vanish there; otherwise
\(t=\theta\) has at least three distinct nonzero levels, where
a quadratic without constant cannot read the same nonzero
scalar at all three. The seventh is therefore quadratic at
\(\theta\), affine at the other varied label, constant
elsewhere. The grade-six cardinals, \(d,Cd,d^{\odot2}\)
already fill that rank-ten space, another proper plateau.

No new arithmetic is needed. The existing [runner](dirk14-six-proper-current-repeat-replay.py)
retains §18.26b's \(G\)-leader/root guards \(81980,10444\),
§18.26c's \(Jp_0(t)\) norm \(29332\), and §18.11's signed-fit
guards \(739,987\). No stage-ten second-receiver or both-six
final replay is transferred. Three or more varied fibres,
\(M=0\), and unrestricted width are unaffected.

### 18.44. A third-level, three-varied chart at eleven cannot have five opposite labels

Keep the exact six-proper live-origin width-twenty mask and first proper weighted
row \(a\) at physical eleven. Assume \(M\ne0\), all six forward cubic labels
active strictly before \(a\), and exactly three varied fibres through \(a\),
including one with a third cube level. We exclude **five** reflected cubic
labels, for all \(\kappa,\delta\), without assuming \(M(a)\ne0\) or a cyclic
forward fifth. Six reflected labels and a missing strict forward label are
not included.

**The actual reverse crop.** The third-level mixed-cofactor argument of
§18.43 uses only the six active forward labels and the independent rooted
square, not the number of varied fibres. It gives \(f_5^-\le3\),
\(F_4^-=v\mathcal P_1(Y)\), \(F_5^-=v\mathcal P_2(Y)\), and a true reverse
sixth \(w\) with \(\langle w,d_x\rangle=\rho/P_S'(x)\), \(\rho\ne0\).
In the five-label case the local orthogonal and \(w,Yw\) give
\(F_6^+=d\mathcal P_3(C)+\mathbb R e_\theta\) as there, with a true
single-clock \(e_\theta\). Only \(\theta\) can have two unequal nonzero
cube values. Thus the other varied labels have levels \(0,h\). With
\(\mu\) the omitted label, the twelve dead sites are either all doubled
(\(\theta=\mu\)), or have a selected triple at \(\theta\) and a singleton
at \(\mu\).

In the first case the third level requires \(\theta=a\) with two old
unequal nonzero cubes. In the second, an off-\(a\) triple must be entirely
strict; if the triple is at \(a\), exactly two of its dead sites are
strict (a third would leave more than nine strict dead sites). The strict
inventory in each case shows that any late copy other than a possible
third copy of \(a\) is a selected double with one active old cube. Its
late \(v\)-read cannot vanish by the local linear pairing. A late \(a\)
in the selected triple is also active: otherwise the two earlier
unequal nonzero cubes kill their two \(v\)-reads by the local linear and
square pairings, leaving zero total detection at \(a\).

Before the first reverse raw, a first zero-cube proper seed would be
fifth-clean. Use the short anchored hull with at most two earlier proper
seeds, the §15.10 840-role first-clean test with three, and the
§§15.23/16.8 all-proper 720/64359 first-unpaired test with four.
These local tests only need the real seeded rows and cyclic ratios.
In the after-two case the next third proper seed is active as well:
the degree-four hull through it and the earlier seeds has no marked
input, including through any seedless raws, and has nonzero primitive.
The first-raw gates of §18.23 now require five active proper predecessors,
without a both-six hypothesis. Thus the second forward receiver is
physical fifteen, rows 15–20 are all weighted, and the remote unit
seed is absent before the probes.

The five detected seeded clocks are \(D=S\setminus\{a\}\), hence
\(\mu=a\). If all dead fibres are doubled, \(\theta=a\) and the other two
varied labels \(t,u\) are strict pairs. Otherwise \(a\) is the omitted
singleton, and \(t,u\) are the wholly strict selected triple \(\theta\)
and the other strict pair. In both layouts \(B=S\setminus\{a,t,u\}\)
are the distinct late raw clocks at 12–14, each with its one strict active
singleton. At \(B\) the local linear and square pairings permit equal
nonzero dead cubes or a single nonzero. The former would kill the weighted
\(v\)-read by zero total pool, so the late cube is zero.

**Two homogeneous rows in \(M\).** Let \(h_x\) be the normalized
reverse seed-divided cube at forward clock \(x\), with actual proper
seed \(b_x\). Set \(p\) to the degree-six fit of the true forward sixth
\((C-a)(C-t)(C-u)d\) through the current. Its only nonzero possible
values are \(p(z)=M(z)/[\omega_{az}P_B'(z)]\) on \(B\), because
their old singleton \(\beta_a\)-taps are exactly \(\omega_{az}\).
The actual compensated seventh \(\Phi\) has reads \(Jp\) on this cut.
All dead sites at \(t,u\), including a possible strict triple, have the
same \(\Phi=Jp(x)\) on each fibre. Since \(\Phi\) is dead-supported, its
fibre pairing with \(v\) is \(-v_{i(x)}Jp(x)\) by the zero total pool
and the unique weighted mate \(i(x)\). The four \(v\mathcal P_3\)
pairings give the constant cofactor on \(D\), hence
\[
 L_1(M)=b_t h_t Jp(t)P_D'(t)-b_u h_u Jp(u)P_D'(u)=0 .
\]
Take the first two actual reverse raws at forward clocks \(\lambda,\nu\)
and their reflected quadratic hull \(Q\). The degree-five fit \(p_Q\)
of seed-divided \(Qv\) at zero and the five seeds agrees through both
raws, including each current zero input. Thus \(N(Qv)-\Delta^-p_Q\)
is a genuine sixth, zero at those raws, with weighted reads
\(b_xJp_Q(1-x)\). In \(F_6^-=v\mathcal P_3+\mathbb Rw\) the cyclic
part cancels on each raw/weighted pair; the \(w\)-pair sum equals
\(-w_{\rm old,x}\) by zero total pool. The actual old singleton satisfies
\(w_{\rm old,x}M(x)=\rho\,\omega_{ax}\). Hence
\[
 L_2(M)=\frac{b_\lambda M(\lambda)}{\omega_{a\lambda}}Jp_Q(1-\lambda)
       -\frac{b_\nu M(\nu)}{\omega_{a\nu}}Jp_Q(1-\nu)=0 .
\]
No weighted cubic model for a general reverse sixth is used. A nonzero
affine \(M\) forces the two-by-two coefficient determinant to vanish.

**The dense fifth and the exact cut.** Reuse §18.24's monic degree-twelve
algebra through the actual fourth cube, stopping before that section's
both-six fifth recovery. For the first five reflected seeded clocks
\(r,s,w_0,x,y\), leave the normalized fifth cube \(H\) free and write
\(c=r^3/6\). The actual cyclic ratios are \(\mathcal E,\mathcal Z\) for
\(\Delta^-(Y^3),Nv\) and \(\mathcal D,\mathcal K\) for
\(\Delta^-(Y^4),NYv\). With degree-four cardinals \(\ell_i\) on
\(0,r,s,w_0,x\), the earlier seed-divided taps at \(y\) are
\(B_i(H)-\delta_y\ell_i(y)\), where
\(B_i(H)=J\ell_i(y)+cH([X^2]\ell_i+\mathcal E(y)[X^3]\ell_i+
\mathcal D(y)[X^4]\ell_i)\). The two true marked equations, with
\(m_i=(1,i)^\mathsf T\), require the columns
\[
 Hm_y-\sum_i\ell_i(y)h_im_i,\qquad
 H(\mathcal Z(y),\mathcal K(y))^\mathsf T-\sum_i B_i(H)h_im_i
\]
to have zero determinant: the second is \(\delta_y\) times the first.
Both columns are affine in \(H\); no diagonal or cube is divided.
The \(L_1,L_2\) coefficient determinant has degree at most zero, one,
or two in \(H\) according as \(1-y\) is on the raw mask, the other
late label, or one of \(t,u\). Test the square of the constant or the padded
\((2,1)\), \((2,2)\) Sylvester against the actual fifth determinant.
A finite common root still annihilates the padded determinant if a
specialization loses degree.

The [shared runner](dirk14-six-proper-current-repeat-replay.py) flag
\(\texttt{--physical-eleven-reverse-five-fifteen}\) checks the inherited
720 prefix roles and gives counts \([8640,4320,8640]\), quotient norm
products \([7366,20502,41174]\) at \(100931\). The prefix and old
denominator products are exactly the corresponding §18.24 guards;
the §13 split lift is unchanged. The
[original shared verifier](https://github.com/dzhang314/RKResearch/blob/e6166a07693fae7200f9278e507895143f7a89f4/ai-generated/research/dirk14-six-proper-current-repeat-replay.py)
pins the prior mode, whose output is unchanged. This excludes the exact
five-opposite-label case above, not all physical eleven.

### 18.45. The exact strict six-label third-level chart at eleven is impossible

Retain the forward assumptions of §18.44: first proper weighted row
eleven, \(M\ne0\), six active strict forward cubic labels, exactly
three varied fibres through the current, and a third cube level.
The receiver-free §18.17 minimum leaves five or six reflected labels;
the five-label case is excluded by §18.44. We treat **six** by the
separate no-\(a\) comparison of §18.24.

The nonzero mixed sixth cofactor is as in §18.43. All six reflected
labels need two dead sites by the local linear tests. Their six dead
orthogonal lines are \(\mathbb R d_x\); the actual \(w,Yw\) forms cut
their sum to \(d\mathcal P_3\). Consequently \(d^2\notin d\mathcal P_3\)
has nonzero mixed-square cofactor against \(v\), so every dead pair
has nonzero unequal cubes. Its two raw \(v\)-reads and unique weighted
\(v\)-read are all nonzero. Nine strict dead sites make exactly three
strict doubles, and a third level through \(a\) can only be the two
old \(a\) cubes and the current zero. Thus the doubles are \(a,t,u\);
the three later dead clocks are the remaining singletons
\(B=S\setminus\{a,t,u\}\), with **no late \(a\)**. As the weighted seeds
and all raws are active, §18.23's first-raw cut again puts the second
receiver at physical fifteen.

The grade-nine rooted \(d^3\) and the actual reverse \(v,Yv\) give
the same cubic sum profile of the dead pairs as in §18.24. Its
actual sixth \(\zeta\) reads minus the product at both dead sites.
Pairing \(\zeta,C\zeta\) gives the weighted cubic reverse sixth ratio;
subtracting that part leaves the dead sum-zero line of
\(z=v\odot d\) with its nonzero mixed cofactor. Thus the same true banks
\(v\mathcal P_3+\mathbb Rz,\ v\mathcal P_4+z\mathcal P_1\) earn
§18.24's first-five seed recovery and its two actual compensations
on the first two and first three raws. No fourth raw enters either
cut; the compensated grades remain six and seven.

For the actual late cube \(D_x\) at \(x\in B\), the mixed square
pool and the true original singleton tap at \(a\) give
\[
    v_{i(x)}d_{{\rm old},x}D_x=\rho/P_S'(x),\qquad
    \omega_{ax}P_S'(x)d_{{\rm old},x}=M(x),
    \qquad \rho/D_x=v_{i(x)}M(x)/\omega_{ax}.
\]
The two mask comparisons are homogeneous linear rows in the
coefficients of the nonzero \(M\) in \(1,X-a\); their determinant
must be zero. In the existing **no-\(a\)** roles of the
\(\texttt{--physical-ten-both-six-closure}\) mode, both rows
are multiplied by the same formal quotient factor \(c_a\).
The exceptional inverse-cube entry at \(a\) is never read.
Multiplying the zero determinant by \(c_a^2\) still gives zero
in that checked quotient, contradicting the existing 21600/27871
unit norm at \(100931\). Neither \(M(a)\) nor \(c_a\) is divided;
no actual late \(a\)-value is presumed. The including-\(a\)
roles and a new replay are unnecessary.

This exhausts only the stated genuine-third-level three-varied
physical-eleven chart with all six strict cube labels. It says
nothing about four varied fibres, missing strict cubic labels,
other masks, or unrestricted width twenty.


### 18.46. One active block and a sole silent old current at eleven

In the exact six-proper, twelve-dead, live-literal-origin real ordinary
width-twenty DIRK14 mask of §18, let physical eleven be the first proper
weighted row, at clock \(a\). Suppose \(M=0\), the sole strictly old
\(a\)-site is cubic-silent, and just one strict proper label is
cubic-active. This inventory is impossible for any \(\kappa,\delta\).
It does not treat multiple strict old \(a\)'s or give an unrestricted
stage bound.

**Actual bank and hidden inputs.** Use §18.5's \(\beta,\mathfrak w\),
\(D=S\setminus\{a\}\), \(H=XP_S\), \(Jp=\int_0^X p\), and the proper
weights \(\omega_x=JL_x(a)\) on \(0,S\). The paid cubic pools and
\(\mathfrak w d=0\) make both raw rows ignore the sole active block.
Concentrate its cube on the earliest nonzero head, a genuine third
coordinate lift, and then focus \(\beta\) on the actual passive fibres.
The strict bank has \(0,S\) with unit seeds and two extra proper
\(\beta\)-zero sites off \(a\). The old \(a\)-taps are
\(\omega_a-\delta,\kappa/H'(a)-\delta^2\); the old \(a\) is a scalar
read even if one of its taps vanishes. All compensation below uses
real coordinate lifts; no rooted product is transported by a shear.
Use \(W,V\) for the passive fifth and sixth, of dimensions at most
three and four. The actual fourth is nonzero at the distinct second
original proper seed by the degree-two cardinal.

If the passive fourth has no clock eigenline and \(\dim W\le2\), the
fourth is a line: dimension two would fill \(W\) and be invariant.
It is generated by \(Z_4=Ae_u\) passively, where \(u\) denotes the dirty
coordinate, and the fifth is generated by \(Z_4,CZ_4\). After scaling
each remaining nonzero seed, the true flags \((d,Z_4),(d,Z_4,CZ_4)\)
give the typed 1260-role test of §§15.25, 16.10, 18.34 on the first
three distinct seeded nonaxis reads, with actual seed-zero and pooled
seeded repeats. Old \(a\) is just a possible proper read there.

A fourth or fifth clock eigenline has zero \(D\)-measurements by
\(\beta\), and is supported on spares or on a \(\beta\)-zero old
\(a\); both raw rows ignore it. Use a causal same-clock operation to
make it a genuine coordinate input of its grade. A fourth eigenline
gives two axes of grade at most four, one the original third. Removing
a proper spare transfers the actual six-measurement/one-spare test of
§§18.41–42. Removing old \(a\) gives the \(0,D\) two-axis/two-spare
bank of §18.34, with \(\delta=\omega_a,\ \kappa=\delta^2H'(a)\).

Otherwise a fifth-only eigenline starts with saturated \(\dim W=3\)
by the preceding lower-rank case. Remove such lines by genuine fifth
lifts, subtracting previously paid hidden marks when a new eigenline
appears after projection. If the only one removed is old \(a\), the
same \(0,D\) **full-rank** §18.34 proof applies: before advancing a
strict scalar fit, match the actual old \(a\)-coordinate and the dirty
coordinate by their genuine fifth lifts. Their advances cost at most
six. The actual passive last column and the current diagonal are
unchanged, and no scalar fit at the current is used. If two lines are
removed, three hidden fifth lifts leave the rank-one fifth/sixth
bank excluded by §16.7a on the actual surviving proper seeds.
A zero measured mode gives the fourth actual hidden fifth input,
contradicted by §18.34's hull obstruction.

**A fifth-only spare: the early-mark refund.** If the only removed
line is a proper hidden spare \(e\) at \(t\), there are six proper
seeded reads and one visible repeat at \(\tau\) (possibly \(\tau=t\)).
The remaining no-eigen spaces are \(z\mathcal P_1,z\mathcal P_2\).
Here \(z\) has a true fourth lift: the original fourth projects
injectively, is nonzero, and its clock advance stays in
\(z\mathcal P_1\), which has at least three distinct supports. Thus
its affine multiplier is constant. In fact two independent projected
fourths would fill the fifth and make it invariant. The remaining
repeat is nonaligned by §18.41's seven-node contrast argument, which
needs at most the true sixth advances of the hidden inputs. Clear
one seed on the visible pair; its zero-seed \(z\)-read is nonzero.

Let \(R,T\) be the first four and first three **visible** proper seed
labels, \(K_B=XP_B\). If the visible spare is before the fifth
visible seed, the \(K_R\) cut through it still has genuine hidden
compensation of grade at most five. The sixth \(JK_R\) forces a
\(\tau\)-root in its quadratic multiplier. A seeded \(\tau\) in \(R\)
contradicts the fixed hull primitive. Otherwise \(h=(C-\tau)z\)
has \(JK_R/h\) affine on \(R\); its degree-four fit matches the
actual spare, and advancing gives a second affine \(Jh_{\rm fit}/h\).
The first pair of affine rows leaves a reciprocal binary line; the
second gives two homogeneous quartics, checked in 15 roles.

Otherwise the \(K_R\) sixth gives one reciprocal row
\(\sum_{x\in R}JK_R(x)r_x/P_R'(x)=0\) for \(r_x=1/z_x\), all
nonzero. The genuine fifths \(z,Cz\) and their fits on \(0,R\),
using the hidden inputs through grade five, give §18.42's two
quadratic-fit quartics. If the \(e\) mark of \(K_T\) is zero
(zero seed, \(t\in T\), or \(e\) later than the cut), use the already
checked 60-role proof. If a seeded off-grid \(e\) is between the
second and third visible seed, the actual \(Q=X(X-x)(X-y)\) through
the first two gives a fourth and earns \(JQ(x)r_x=JQ(y)r_y\).
The two quartics then share an exact \(r_x\) factor; the remaining
binary cubics are checked in 90 roles. If \(e\) is earlier, the
first two distinct nonaxis seeds are \(t,x\) in some order. Their
actual fourth hull fixes the seed-divided fourth at \(e\) to
\(\chi z_x\), \(\chi=J[X(X-t)(X-x)](t)/J[X(X-t)(X-x)](x)\).
Its real fourth fit on \(0,T,t\) is
\(\sum_{y\in T}z_y(L_y+\chi\,\mathbf1_{y=x}L_t)\). Its advance
pays an affine test on \(T\), a cleared cubic in \((r_y)_{y\in T}\).
Together with the two quartics after the \(K_R\) substitution, all
forms vanish at the three projective coordinate axes before reduction:
each term keeps a zero factor on these axes. Their shifts fill this
rank-33 target in degree seven in 540 roles, so the span contains
\(r_x^6r_y\), impossible.

**The remaining saturated bank and its actual chronology.**
There is now no passive fifth eigenline. The single clock exit,
as in §18.28, earns \(W=z\mathcal P_2,\ V=z\mathcal P_3\), the first
three shifts having genuine fifth lifts. A physical row \(\ell\)
annihilating seed and \(z\) separately on each strict passive fibre,
and the hidden coordinate, kills the sixth. Its advance still
ignores the hidden input and has scalar pools \(R_0/H'\) by the
degree-five discrepancies. If at most one clock \(\nu\) has a
nonaligned repeat, the genuine \(h=(C-\nu)z,Ch\) are scalar fifths
on the strict crop, with \(h\ne0\) by \(\dim W=3\). If either scalar fit has degree six, its true
advance forces \(R_0=0\). Otherwise the first fit \(q\) has degree
at most four, and its true scalar sixth has multiplier vanishing at
\(\nu\) by the typed pair. Thus \(Jq=q q_2\) on \(0,S\), hence
identically. A nonzero anchored polynomial with primitive a
polynomial multiple of itself is monomial, not with this proper
root. If all pairs align, the same argument uses \(z,Cz,C^2z\);
the first fit has degree at most three and \(Jq=q q_3\) is
incompatible with \(\beta(C-a)z=0\). In the alternative \(R_0=0\)
the \(z,Cz\) tests also kill the remaining \(z\)-pools on at most
two repeated clocks. Thus these rows form an \(A,C\)-invariant
seed-zero space, forbidden by full \(E_{11}^+\). The two spares
are therefore at distinct clocks \(\tau,\rho\) with both actual
contrasts nonzero.

Temporarily clear one seed per pair, clearing the later whenever
the earlier is seeded. If both resulting zero-seed spares were
before the sixth seeded proper \(l\), put \(R=S\setminus\{l\}\).
The true fifth \(h_2=(C-\tau)(C-\rho)z\) fits on \(0,R\) by
a degree-five \(q\) through both spares after third-axis compensation.
Its sixth \(Jq\) has both typed roots in the cubic multiplier.
Thus \(Jq\in q\mathcal P_1\) on \(R\), and \(Jq=0\) on the
measured mask roots there. Also \(q\ne0\), since \(z\) cannot
be supported on only three clocks (which would make \(W\) invariant).
If both roots are in \(R\), the two primitive zeros fix \(q\)
projectively in \(X(X-\tau)(X-\rho)\mathcal P_2\), and its affine
cofactor on the other three reads fails. Otherwise take \(\rho=l\),
\(K_R=XP_R\), and \(p_R=q-q(l)K_R/K_R(l)\), the full strict fit.
The genuine sixth \((C-a)h_2\) fits through the current by
\((X-a)p_R-[X^6]p_R H\). Its actual \(\beta\)-test gives
\[
 J((X-a)q)(a)-(l-a)q(l)JK_R(a)/K_R(l)=0 .
\]
Together with \(Jq(\tau)=0\), this leaves a binary line in
\(X(X-\tau)\mathcal P_3\); the four cleared affine cofactors
on \(R\setminus\{\tau\}\) span degree four after linear shifts.
Thus some normalized spare follows the sixth seeded proper.

Return to the original \(\beta\)-focused coordinates. With
\(h_1=(C-\rho)z\) and \(h_2=(C-\tau)h_1\), write \(p\) for the
strict degree-six fit of \(h_2\), \(\alpha=[X^6]p\), and
\(p_1=Xp-\alpha H\). If \(\alpha=0\), the true scalar sixth with
both typed roots gives \(Jp=pq_1\) identically, impossible.
Using the actual zero current reads versus these scalar fits in
the true \(h_2,Ch_2\) tests gives
\[
 Jp(a)=\delta p(a),\qquad J((X-a)p)(a)=\alpha JH(a),\qquad
 \kappa\alpha=\delta^2p(a).
\]
In particular \(\delta=0\) implies \(\kappa=0\). If
\(\kappa=0,\delta\ne0\), the three paid \(\mathfrak w C^jz\)
separate the two contrasts and \(-\delta^2z_a\); thus old \(a\)
is sixth-clean. Write \(\ell=e_{11}^{\mathsf T}-e_{\rm old\,a}^{\mathsf T}\)
in unit-seeded coordinates. It kills the sixth, hence \(\ell A\)
kills true fifths and has seeded pools \(R_1/H'\) by the degree-five
tests. Testing \(h_2\) kills \(R_1\) because \(p(a)=0,\alpha\ne0\).
Testing \(z,Cz\) then kills the two contrast taps. The only possible
surviving taps of \(\ell A\) are opposite at the two \(a\)-sites, so
\(\mathbb R\ell\) is a nonzero invariant seed-zero line, impossible.

For \(\kappa\delta\ne0\), the last proper passive site cannot
be the original raw \(\beta\)-zero spare at \(\tau\): its actual
\(\mathfrak w\)-tap is zero by causality. Use \(Q=H/(X-\tau)\),
\(P=p/(X-\tau)\), and the true fit \(f=P+cQ\) of \(h_1\) before
that site. The genuine \(\mathfrak w h_1\) gives
\(\kappa c=\delta^2 f(a)\), hence \(c=\alpha/(a-\tau)\).
The paid fit \(U=(a-\tau)f-p\) for \((a-C)h_1\) lies in
\(X(X-a)(X-\rho)\mathcal P_2\). The actual \(\beta\)-tests give
\(JU(a)=0\); applying \(J\) at \(a\) to \((X-\tau)U=(a-X)p+\alpha H\)
gives \(J(XU)(a)=0\), equivalently \(J^2U(a)=0\). Its sixth \(JU\) through the preceding crop
has multiplier vanishing at \(\rho,a\), from the actual
\(\rho\)-contrast and \(JU(a)=0\) with \(z_a\ne0\). Thus it is
affine times \(U\) on the other proper reads. The two integral
rows fix the projective nonzero \(U\), contradicted by the affine
cofactor in all 30 roles. The nonzero supported bank ensures
\(U\ne0\), as only \(a,\tau,\rho\) could otherwise support \(z\).

**Two raw-pool leaves, one actual last-column correction.**
With \(\kappa=\delta=0\), the two genuine \(\mathfrak w z,
\mathfrak w Cz\) kill the raw contrast taps and thus all
\(\mathfrak w\). The genuine \(\beta C^jz\), \(0\le j\le3\),
give \(z_x=N(x)/[\omega_xP_S'(x)]\) on \(S\), \(N\) affine
nonzero. In the simultaneous nonzero case, the same shape on \(D\)
comes from \(\beta(C-a)C^jz,\ 0\le j\le2\). Its affine \(N\)
is again nonzero by the support cap; now \(Z=p(a)\ne0\) is free.
Then \(\delta=Jp(a)/Z,\ \kappa=Jp(a)^2/(\alpha Z)\).
The chronology just obtained leaves an original last measured
\(\tau\)-mate with earlier **seeded** spare: an original last
singleton or a measured mate of an earlier unseeded spare would
still be the sixth seeded site after both normalized spares.

In the zero-pool case one can also directly exclude those two
latter positions. For a last singleton \(l\), \(U=\alpha H/(X-l)-p\)
matches \(-h_2\) strictly earlier. Its true sixth gives
\(JU(\tau)=JU(\rho)=0\) using both prior contrasts. If the last
measured site \(l\) is at \(\tau\) with earlier unseeded spare,
use \(l=\tau\) in \(U\). That spare only gives the multiplier
root \(\tau\); by the actual last diagonal \(A_{ll}=a-\tau\),
the correct equation is
\(JU(\tau)=\alpha Q(\tau)(a-\tau)\). The earlier \(\rho\)-pair
gives \(JU(\rho)=0\). These two cases are nonsingular linear rows
in the coefficients of \(N\).

For an earlier seeded \(\tau\)-mate the strict fit before the last
site is \(f=P+cQ\), with \(Q=H/(X-\tau),P=p/(X-\tau)\).
Its mismatch from \(h_1\) is a nonzero actual last-column mark.
The genuine fifth \(\alpha h_1-ch_2\) pays \(JU\), \(U=\alpha f-cp\),
through the earlier crop. Its cubic multiplier has a \(\rho\)-root
by the earlier pair. Set \(E=\alpha JQ(\rho)-Jp(\rho)\),
\(B=JP(\rho)\); \(JU(\rho)=0\) is \(Ec=-\alpha B\).
For zero pools \(E,B\) are independent, so \(E\ne0\). For nonzero
pools use the required quadratic
\[
 \mathcal D=Jp(\tau)Jp_1(\rho)-Jp(\rho)Jp_1(\tau)=0 .
\]
Indeed \(Jp,Jp_1\) are scalar strict sevenths from the true
compensated advances. The scalar part of the passive seventh has
dimension at most four: subtract the hidden third coordinate from
\(f_7^+=7\), then two independent pair contrasts, separated by the
actual \(z,Cz\); the independent \(p,Xp,X^2p\) vanish at
both mask roots. Thus their two-root projection has rank at most
one. The fixed \(E=B=0\) projective point fails \(\mathcal D\);
in either pool case \(E\ne0\).

Write \(F=EP-\alpha BQ=Ef\), \(U_*=F+Bp=EU/\alpha\).
The genuine sixth gives \(JU_*=Fq_2\) on \(S\setminus\{\rho\}\).
Comparing the actual earlier and later \(\tau\)-reads against the
nonzero last-column mark gives \(q_2(\tau)=A_{ll}\), without dividing
\(F(\tau)\). In zero pools at a last measured mate \(A_{ll}=a-\tau\);
apply the affine cofactor to \([JU_*-(a-\tau)F]/(X-\tau)\)
and \(F\) off both mask roots. The two profile factors there share
\(E^2\); the resulting quartics give full binary degree-six span.
If the last zero-pool site is the raw spare, \(\beta h_1=0\)
instead gives \(JF(a)=0\). The five four-site quadratic-fit
cofactors on \(S\setminus\{\rho\}\) are sextics after dropping
their exact \(E^2\): each triple of profile factors contains at
least two off \(\tau\), where \(F(x)=EP(x)\). Retain \(F(\tau)\)
if present and one further \(E\) otherwise. These reduced sextics
and \(JF(a)\) span binary degree eight.

For nonzero pools use the same five sextics. Put
\(m_\tau=(\tau-\rho)z_\tau\), \(q_\tau=Q(\tau)\),
\(J_a=Jp(a)\), and
\[
 L_\tau=-\sum_{x\in D}
    \frac{(x-a)(x-\rho)z_x}{(\tau-a)(\tau-\rho)H'(x)}.
\]
The true \(\mathfrak w(C-a)(C-\rho)z\) test gives the earlier
spare term \(w_s\gamma(f(\tau)-m_\tau)/(\tau-\rho)=\kappa L_\tau\)
for its actual nonzero seed \(\gamma\).
The last measured \(\tau\)-site has
\(w_l=\omega_\tau(A_{ll}+\delta-a+\tau)\) by causality,
and \(w_l+\gamma w_s=\kappa/q_\tau\). Eliminate using
\(A_{ll}F(\tau)=JU_*(\tau)\) without dividing \(F(\tau)\):
\[
 \big[J_a^2F(\tau)/q_\tau
 -\omega_\tau\{\alpha Z\,JU_*(\tau)
       +\alpha[J_a-(a-\tau)Z]F(\tau)\}\big]\,[F(\tau)-Em_\tau]
 -J_a^2(\tau-\rho)L_\tau E F(\tau)=0 .
\]
Together with \(\mathcal D\), these six sextics have full rank
43 in an **exact** codimension-two degree-eight target.
At \((N_0,N_1,Z)=(0,0,1)\), \(p=L_a,\ p_1=ap,\ E=(\tau-a)B\),
\(F=-Bp,\ U_*=0\). All sextics vanish to second order in \(N\):
the reduced cofactors each retain at least two vanishing factors
and the last has two vanishing factors in each product.
The quadratic \(\mathcal D\) vanishes there with a checked nonzero
\(N_0\)-derivative. Thus every shifted row has zero value and
derivative proportional to that of \(\mathcal D\). The rank-43
minor fills this target over the original field, so both
\(N_0^8,N_1^8\) belong to the span, contradicting \(N\ne0\).

**Exact replay.** Use [the shared runner](dirk14-six-proper-current-repeat-replay.py)
with `--physical-eleven-one-active`; its previous version is
[pinned here](https://github.com/dzhang314/RKResearch/blob/359eb78bf257b31419da9ec4856e37946e5109e0/ai-generated/research/dirk14-six-proper-current-repeat-replay.py).
All pre-existing modes and provider bytes are unchanged. The early-visible/middle-hidden refund
roles \((15,90)\) give products \([838,769,1124],[144,867,290]\) at
\(1237\) and \([71720,511,5022],[91481,84201,17156]\) at \(100279\).
Early hidden refunds give \(540\) rank-33 roles and
\([39925,92682,50134]\) at \(100279\). The chronology roles
\((60,120,30)\) give \([1090,1220],[1096,337],[1003,606]\)
at \(1237\), and \([39478,1186],[51946,90823],[34239,81471]\)
at \(100279\). At \(100279\) the five zero-pool groups
\([240,120,120,120,120]\) give \([40206,85072,15799,87926,33826]\),
and the \(120\) nonzero-pool rank-43 roles give
\([74009,8613,1521]\). The simplex evaluations in degrees
seven and eight are coefficient-space checks by the
binomial-polynomial basis; all minors and scalar units lift by §13.

### 18.47. A missing strict cubic label does not save the third-level chart

Keep the exact six-proper live-origin width-twenty mask, first proper
weighted stage eleven at \(a\), \(M\ne0\), active old \(a\), and
exactly three varied fibres through that stage with a third level.
Sections 18.44–45 handle full strict cubic support. Otherwise the
nonzero scalar taps at \(a\) and the active old \(a\) give all six
proper clocks strictly. A missing strict cube label \(y\) must satisfy
\(M(y)=0\); it is unique and is not \(a\). The nine strict dead rows
have three repeats, all spent at the varied labels (three doubles, or
one wholly strict triple and one double). Thus \(y\) is a strict
singleton.

**Late activation.** If \(y\) becomes cubic-active, the six global
labels still give the reverse five/six split and the mixed sixth
cofactor. Six reverse labels would make both dead cubes nonzero
on every fibre by §18.45, impossible at the strict \(y\).
With five reverse labels, use the two local inventories of §18.44.
Here \(y\) is a selected double: it is not the third-level clock and
has its strict zero and a late nonzero. The local linear pairing
forces reverse cube zero on its late raw. The other two late raws
are distinct and active by the same linear/square count of §18.44.

The silent seedless raw cannot follow fewer than five proper seeds
in reverse. Its true fifth is clean, so its degree-zero through
degree-four scalar moments kill the earlier seeded taps (at most
four proper clocks and literal zero). Its actual \(Nv,N(Yv)\) reads
are zero and kill the at most two earlier active raw taps by their
distinct clocks. Neither calculation sees a marked current input.
With no earlier taps or seed, this would give a zero true word row,
contrary to full \(E_{11}^-\). Thus any first raw before five proper
seeds is active. The same pre-raw fifth-clean guards of §18.44 make
all its preceding seeds active, and the after-two anchored hull
still earns the next third seed. The §18.23 first-raw tests again
give second proper receiver fifteen. All five seeded proper cubes
are consequently active, \(\mu=a\), and the three distinct late
clocks are \(B=S\setminus\{a,t,u\}\).

The true forward seventh of §18.44 gives exactly its \(L_1\), now
with \(p(y)=0\) by \(M(y)=0\). In \(L_2\) mask the two **active**
raws \(B\setminus\{y\}\). The actual input agrees with its scalar
fit through the second active raw even if the silent raw
interleaves or comes first, because that raw has \(Qv=0\) without
masking. Only the active pair sums enter \(L_2\); the actual dense
fifth and every raw-pair role are covered by the unchanged
§18.44 norm. This excludes late activation without extra
arithmetic or division by \(M(y)\).

**The global omission.** Now \(d\) is active at exactly the other
five labels \(D\). Let \(W\) consist of the proper zero-total reverse
lifts whose dead reads kill each \(d_x\), \(x\in D\); it is a
clock-invariant space of dimension \(12-5=7\). The proper support
and total pools are §18.13, and the five paid mixed moments put
\(F_6^-\subset W\). Let \(\lambda=\langle d^2,\cdot\rangle\) on
\(W\). Its nonzero block components are exactly the fibres with
unequal nonzero cube values, so the third level makes \(\lambda\ne0\).
The paid \(6+7\) pairing and whole-sixth clock noninvariance give
\[
 F_6^-+YF_6^-=\ker_W\lambda,\qquad
 F_6^-=\ker_W(\lambda,\lambda Y).
\]
For the first equality both sides have dimension six. A one-clock
\(\lambda\) would make this sixth-to-seventh enlargement invariant,
forbidden by §3. With at least two components the second equality
follows by two independent rows and dimension; two components
would make \(F_6^-\) invariant. Thus its support size \(k\) is at
least three.

Let \(s_*\) be the number of reverse cubic labels in \(D\). Each
\(\lambda\)-clock needs an extra dead site beyond its first; each
reverse-detected clock in \(D\) needs another extra, whether or not it
is a \(\lambda\)-clock. In fact local linear pairing forces two dead
sites at a detected active clock, and local linear and square tests
force three on an unequal-nonzero detected clock (two would give zero
dead and hence zero weighted detection). The five active clocks are
isolated in these tests by true reverse cubic powers through grade
seven. Hence \(k+s_*\le6\) and there are at most \(7-k\le4\) reverse
cubic labels. The receiver-free §18.17 minimum now forces
\(f_5^-=4\). Its two true clock advances and dimension give
\(F_5^-=\ker_W(\lambda,\lambda Y,\lambda Y^2)\).

On the forward side the five live cubic-label directions \(d\mathcal
P_4\) and the two rooted directions \(d^2,Cd^2\) fill \(F_7^+\):
an affine multiple of \(d^2\) in the cyclic span has zero affine
factor at each unequal-nonzero fibre, by its two distinct nonzero
cubes. These sevenths all vanish at \(y\). Its first physical row
therefore follows all five other proper labels; otherwise the
anchored hull through zero, the preceding proper labels and \(y\)
has degree at most six, zero actual input and a nonzero pinned
length-at-most-five primitive (§13). The difference of this first
\(y\) and weighted \(y\) lies in the true \(F_5^-\) just described
(all total, linear and square block tests vanish). Their actual
forward reads through grade eight agree by the paid \(5+8\) pairing.

**One singleton retap.** Select an active strict singleton \(x\)
outside \(\{a,y\}\), possible since there are at least three strict
singleton labels and \(M\) has only the root \(y\). Its unique
physical occurrence \(i\) precedes first \(y\) and is still the sole
\(x\)-input through \(a\). Isolate the actual cube \(d_x\) by a
degree-four clock cardinal on \(D\), so \(d_x\) is a true seventh and
\(A d_x\) a true eighth. The weighted image of every forward eighth
is on the original pinned line \(G=J(XP_S)\) of §18.19: it has zero
literal origin and six homogeneous moments on eight unique nonzero
weights, and \(G\) is a true pure up to sign because \(XP_S(C)\mathbf1\)
is on the literal terminal alone and its \(A\)-column is zero.
Thus the read of \(A d_x\) at first \(y\), equal to its weighted
\(y\) read, and its weighted \(a\) read have the same \(G\)-ratio.

Both receivers are genuinely seventh-clean. Their actual pooled
scalar taps on \(x\) are \(\omega_{yx},\omega_{ax}\), where
\(\omega_{zx}=JL_x(z)\) for the degree-six cardinal on \(0,S\).
In each row this is the tap on the **same single coordinate** \(i\).
Similarly \(A d_x\) uses that tap times the same nonzero \(d_i\).
Cancel it in the grade-eight comparison to obtain
\[
                  G(a)\omega_{yx}-G(y)\omega_{ax}=0 .
\]
The [shared runner](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-eleven-global-missing-singleton-retap}\)
checks the 120 distinct roles, using only the existing scalar
cardinal/primitive bank. At \(1237,100279\) the \(G\), \(\omega\)
and determinant products are respectively \([939,33,226]\) and
\([10991,21935,90037]\). The §13 split lift excludes the comparator
zero. No individual off-clock two-step cancellation is assumed.

Together with §§18.44–45 this excludes the exact genuine-third-level
three-varied slice stated above, irrespective of strict/global cubic
support. Four varied fibres, two-level cases, zero cofactor, other
masks and the unrestricted width are not addressed.

### 18.48. Four varied fibres with unequal nonzero cubes

Keep the exact six-proper live-origin width-twenty mask, first proper
weighted row \(a\) at physical eleven, an active old \(a\), and \(M\ne0\).
Assume exactly four fibres vary through \(a\) and there are two unequal
nonzero forward cubes on some dead fibre anywhere. We exclude this
chart, for any \(\kappa,\delta\). All six proper clocks occur strictly
by the old \(a\) and the nonzero off-current \(\omega\)-taps. The three
strict repetitions are precisely the three varied off-\(a\) pairs;
\(a\) and the two other labels \(B\) are strict singletons. If a strict
cube label \(y\) is missing, it is in \(B\) and \(M(y)=0\), so it is
unique.

**A global omission.** The global part of §18.47 uses only the five
global forward cube labels and a nonzero local-square form \(\lambda\)
on the reflected proper dead annihilator. Here the unequal nonzero
pair gives \(\lambda\ne0\). The same invariant-rank test makes its
support size at least three and gives \(f_5^-=4\) by the site count
and the receiver-free minimum. Then the same exact fifth kernel and
the seven forward directions \(d\mathcal P_4,d^2,Cd^2\) make first
\(y\) seventh-clean and equal to its weighted mate at grade eight.
An active strict singleton \(x\notin\{a,y\}\) exists by the census
and the unique root of \(M\). It precedes first \(y\) and is the sole
\(x\)-input at both first \(y\) and \(a\); the unchanged §18.47
singleton retap excludes it. No third level through \(a\) is needed.

**Six global forward cube labels.** Sections 18.13, 18.17 and 18.43
give five or six reflected cubic labels, true cyclic fourth and
fifth, and a true reverse sixth \(w\) with mixed pools
\(\langle w,d_x\rangle=\rho/P'_S(x)\), \(\rho\ne0\). The mixed-sixth
proof uses the unequal nonzero pair, not a third level through \(a\).

There are three raws among the five proper seeds in the reverse
crop before reflected weighted \(a\). Before the fifth proper seed,
take the first raw which is silent or repeats an earlier raw clock.
All earlier raws are active on distinct clocks, at most two. For a
repeat, subtract the earlier same-clock raw at the true cubic ratio
by a causal shear of the reflected word flag. Both seeds are zero
and earlier rows are unchanged; no rooted product is transported.
The now fifth-clean raw has zero degree-zero through four scalar
moments, killing its earlier seeded taps (at most four proper and
literal zero), and zero \(Nv,N(Yv)\) reads, killing the earlier raw
taps. Its zero seed then gives a zero \(E_{11}^-\) row. This also
excludes an originally silent raw without any shear.

Return to the original coordinates. The first raw before five
proper seeds would be active. The seeded first-clean checks of
§18.44 and the §18.23 raw tests apply with zero, one, three or four
proper predecessors. After two, the affine-ratio test forbids a
distinct second raw before the third seed; a repeat or silence was
just excluded. The anchored hull earns the third seed's activity,
so the same after-two gate applies. Thus \(b=15\), all five proper
seeds are active before the raws at 12–14, and the remote unit
seed is absent. If exactly five opposite labels are active, the
omitted label is \(a\).

With six opposite labels §18.45 forces two unequal nonzero cubes
on each dead fibre. A missing strict \(y\) is impossible. Otherwise
the three actual late labels are \(a,B\); the paid square and
cubic banks of §§18.24/45 give the old including-\(a\) masks
(21600/93447). If \(M(a)\ne0\) use the ordinary late-\(a\)
normalization. If \(M(a)=0\), its nonzero old cube forces zero old
tap, and the genuine \(\beta_a\zeta=0\) gives
\(\sum_{x\ne a}\omega_{ax}\Pi_x=0\) for the two-dead-cube products
\(\Pi_x\). This sets the formal common cofactor \(c_a\) of the
same quotient to zero. Both mask rows have every slope entry
divisible by \(c_a\) (the \(a\)-slope is identically zero), so the
same nonzero determinant excludes it without an inverse late-\(a\)
cube.

**Five opposite labels and a shared pure mask.** Use the true
\(\theta\)-supported sixth \(e_\theta=d^2-dR_3(C)\) from §§18.43–44;
only \(\theta\) can carry unequal nonzero cubes. All dead fibres
are doubles with \(\theta=a\), or \(a\) is a singleton and
\(\theta\ne a\) a selected triple. An ordinary late selected
double with nonzero old cube is reverse-active by local linear
pairing and nonzero weighted detection. For a selected triple,
the local \(d,d^2\) pairings are paid by the five reverse clock
powers. The true rooted \(d^3\), of grade nine, pairs with \(v\)
at grade twelve (the primitive term is rooted order thirteen).
Off \(\theta\) this vanishes by the local \(d\)-pairing, so no
higher-degree localization is used. The three powers kill the sums
of \(v\) on nonzero cube levels. Nonzero weighted detection forces
the triple to be \(0,h_1,h_2\), with unequal nonzero \(h_1,h_2\);
only its forward-zero dead coordinate is reverse-active.

Write \(D^-\) for the actual five proper seed clocks, \(h_i\) for
their seed-divided reverse cubes, and \(L_i\) for the degree-five
cardinal on \(0,D^-\). If the true sixth
\(U_Q=N(Q(Y)v)-\Delta^-p_Q\), with \(p_Q\) fitting \(Qv/g_-\) on
those seeds and literal zero, has zero mixed \(d_x\) pool on any
clock, its \(w\)-coefficient is zero. Suppose \(Q\) masks the actual
active raws through the cut, so \(U_Q\) reads \(Jp_Q(Y)g_-\)
and vanishes on the raws there. Its cyclic multiplier then has a
root at every masked active clock, and \(Jp_Q\) vanishes at the
corresponding proper seeds.

* With two distinct active masks, use their quadratic hull, and
  \(u_i=Q(i)h_i\) on the other three seeds. The two vanishing
  primitive rows determine their projective ratios by signed
  minors. The condition that \(Jp_Q(i)/u_i\) be affine gives the
  failed cleared three-point test. The 60-role minor and residual
  products are [746,796] at 1237 and [40121,86921] at 100279.
* With a sole active clock \(r\), use both \(Q_j=(X-r)X^j\),
  \(j=0,1\), and \(u_i=(i-r)h_i\) on \(I=D^-\setminus\{r\}\).
  The two vanishing primitive reads impose
  \(\sum V_i u_i=\sum iV_i u_i=0\), \(V_i=JL_i(r)\ne0\).
  On this homogeneous plane the quadratic condition on
  \(Jp_j(i)/u_i\) is the binary quartic
  \[
   \sum_{i\in I}\frac{\sum_{\ell\in I}JL_\ell(i)\ell^j u_\ell}{P'_I(i)}
                       \prod_{\ell\in I\setminus\{i\}}u_\ell=0 .
  \]
  The padded Sylvester tests both projective charts, with no
  division by an actual \(u_i\) or inferred nonzero leading term.
  Over the 30 ordered omitted/active roles the \(V_i\) and
  resultant products are [532,532] at 1237 and [78608,95753] at
  100279.

**The strictly missing but late-active \(y\).** It cannot be the
omitted singleton or omitted double: it activates late and an
omitted double would have to be the unequal-nonzero \(\theta\).
If \(y\ne\theta\), it is a selected double whose late forward cube
is nonzero and whose late reverse cube is zero by local linear
pairing. With all doubles the remaining ordinary selected raw is
active, besides silent omitted \(a\). With a selected triple on a
strict pair there is again an ordinary active raw. With a selected
triple at an originally strict singleton \(\theta\ne y\), its old
cube is nonzero and its unique forward-zero site is late, giving
one active late \(\theta\). If \(y=\theta\), both late \(y\)-cubes
are unequal and nonzero (its strict singleton is zero), so both
late reverse reads vanish by the local linear and square tests;
the other, ordinary, selected double is active. Thus the active
raw clocks number one or two, and if two, they are distinct.

Use the corresponding masks above through **all three actual
raws**: every raw input \(Qv\) is zero, without assuming any
diagonal or discarding any preceding silent row. All of \(d_y\) is
on those silent late sites, so the mixed \(d_y\) pool of \(U_Q\)
vanishes. The one- or two-active test therefore excludes this chart.

**All six strict cube labels.** If a raw is truly sixth-clean,
its six scalar moments kill all preceding seeded taps; \(Nv,N(Yv)\)
kill the other at most two earlier active raws if distinct and no
silent raw precedes it. Its entire word row would be zero. In the
omitted double if \(e_a\) has zero old read it is a literal late
axis and makes that raw sixth-clean. Similarly on a selected
strict \(0,h\) pair the old \(h\)-read of \(e_\theta\) cannot
vanish, else the literal late axis is sixth-clean. In either case a
true reverse sixth with zero late read pairs with this \(e\) to
kill the old active read and hence its mixed cube pool.

For the omitted double, mask the two ordinary active raws; late
\(a\) itself is silent. For the selected strict \(0,h\) pair, mask
the two ordinary raws if late \(\theta\) is silent, or mask it and
the other early raw if it is active among the first two. The
two-active pure mask excludes each possibility. Thus on the
selected strict \(0,h\) pair, late \(\theta\) is active and last
in reverse (physical twelve). Its diagonal is nonzero; otherwise
mask both ordinary raws and the actual diagonal zero gives
zero compensated read through the late \(\theta\) too, allowing
the same pure mask.

For this last placement write \(t,u\) for the two other strict
varied clocks. The true sixth \((C-a)(C-t)(C-u)d+\nu e_\theta\)
fits a scalar \(p\) through eleven by cancelling its old \(h\)-read.
As \(\beta_a e_\theta=0\), this earns \(M(\theta)=0\); normalize
\(M=X-\theta\), giving \(p(z)=1/[\omega_{az}P'_B(z)]\) on \(B\)
and zero elsewhere. The true compensated seventh gives §18.44's
\(L_1\) on the wholly strict \(t,u\). The first two reverse raws
are the two \(B\), with zero late forward cubes and actual old
singleton taps, so the same \(L_2\) uses \(M(z)=z-\theta\).
No late-\(\theta\) tap is reconstructed. In the monic §18.24
quotient through the fourth seed these rows are constant in the
free fifth cube \(H\) if its clock is in \(B\), otherwise affine.
The unit of one constant, or of their two-by-two determinant,
has products [90884,85488,55317] on [8640,4320,8640] roles at
100931, in the order fifth at \(B,\theta,\{t,u\}\).

If both strict \(\theta\)-cubes are nonzero, write \(s,\Pi\) for
their sum and product and \(L=B\cup\{\theta\}\) for the three late
labels. The actual old \(\beta_a\) sum is \(\omega_{a\theta}\), and
\(\beta_a e_\theta=0\) gives
\((s-R_3(\theta))M(\theta)/P'_S(\theta)=\Pi\omega_{a\theta}\ne0\).
Adjust the same true sixth by \(e_\theta\) to cancel its nonzero
contrast. The actual \(\beta_a\) sum fixes the common old read, so
the scalar fit is \(p(z)=M(z)/[\omega_{az}P'_L(z)]\) on \(L\), zero
elsewhere. This gives the ordinary \(L_1\). The true
\(w\cdot e_\theta=0\) and the same \(\beta_a\) identity give the old
**aggregate** \(w_1+w_2=\rho\omega_{a\theta}/M(\theta)\), so the
actual first-two raw mask gives the ordinary \(L_2\) on whatever
two late labels it masks. The unchanged §18.44 norm covers these
profiles and every projective \(M\).

Finally, if a selected triple is on an originally strict singleton,
its old tap \(\omega_{a\theta}\ne0\) and \(\beta_a e_\theta=0\)
give zero old \(e_\theta\)-read. The forward-zero late site also
has zero \(e_\theta\)-read, so \(e_\theta\) is the literal other
late axis and makes that raw sixth-clean. The two other raws are
active at distinct clocks, contradiction.

The [shared runner](dirk14-six-proper-current-repeat-replay.py)
flag \(\texttt{--physical-eleven-four-varied-unequal}\) adds the
30/60 pure masks and the one new constant/affine comparison, using
the same monic rank-twelve provider and §13 split lift as §§18.24/44.
Its historical flags and receipts are unchanged. No uniformly
nonzero-level, zero-cofactor, other-mask or unrestricted conclusion
follows.
The [unchanged prior replay](https://github.com/dzhang314/RKResearch/blob/97bc942e4c3c2a7f08b43293bc947a5bc255bba0/ai-generated/research/dirk14-six-proper-current-repeat-replay.py) pins the pre-extension source.


### 18.49. At eleven, passive excess cannot all be at the current clock

In the exact real ordinary width-twenty DIRK14 chart of §18 (six proper
labels, twelve dead weights, live literal origin), let the first proper
weighted row be physical eleven at \(a\), with \(M=0\) and \(m\) strict
old \(a\)-sites, \(2\le m\le4\). Suppose every other strict proper fibre
is a singleton or a cubic-active double. Then this inventory is
impossible. No cubic-silent off-current double, proper triple, other
mask or unrestricted bound is covered.

**Actual carrier.** Use §18.5's actual \(\beta,\mathfrak w,d\), with
\(D=S\setminus\{a\}\), \(H=XP_S\), and \(\omega_x=JL_x(a)\) for the
scalar cardinals on \(0,S\). There are \(4-m\) doubles on \(D\); all \(D\)-singletons
are cubic-silent by the zero cubic pools and nonzero scalar taps.
There are \(1\le k\le3\) active blocks, since \(d_2\ne0\). The zero
\(\beta\)-pools and the genuine tests \(\mathfrak w C^j d=0\),
\(0\le j<k\), make both raw rows ignore each block's cube. Causally
concentrate each at its first nonzero read, carrying the seed and
conjugating the word flags, not rooted products. The \(k\) actual
coordinate lifts from \(d\mathcal P_{k-1}(C)\) cost at most \(k+2\).
The one passive site on each \(D\)-fibre has nonzero seed since its
scalar pool is \(\omega_x\ne0\) and the dirty tap is zero. Normalize
these seeds. The remaining strict passive carrier is \(0,D\) and
\(4-k\) physical \(a\)-sites with arbitrary seeds. The current and
its diagonal are untouched.

**Which banks survive the rank tests?** The fifth trace \(W_D\) on
\(D\) contains no clock eigenline by the paid \(\beta(C-a)\) test.
For one dirty axis the first two distinct seeded nonaxis proper
labels \(x,y\) include a \(D\)-label. The actual cubic hull
\(X(X-x)(X-y)\) through that cut needs only the true third lift;
its fourth primitive is nonzero at both labels by §18.29's
short-hull guard. Its \(D\)-read and advance give \(\dim W_D\ge2\).
For two dirty axes, §16.9's two-read floor gives passive fifth rank
at least two; at least one of the two distinct seeded proper
reads is on \(D\), giving \(\dim W_D\ge1\).

Any further invisible fifth, after subtracting the dirty coordinates,
is supported at \(a\). Concentrate it there as a true fifth coordinate
lift and remove it only by actual compensation. For \(k=1\) and
\(\dim W_D=2\) without such a lift, the fourth trace on \(D\) is a line
(otherwise it fills the fifth and is invariant). The true fourth
\(Ad\) detects the distinct second original proper seed by its
degree-two cardinal. The strict flags are \((d,Ad),(d,Ad,CAd)\),
so the actual typed 1260 test of §§15.25, 16.10 and 18.34 applies:
normalize the remaining nonzero seeds, use the first three distinct
seeded nonaxis labels, and pool repeated donors. It does not require
a bound on the number of passive \(a\)-copies.

For \(k=3\) a zero fifth trace on \(D\) cannot have an \(a\)-only fifth:
four hidden fifth lifts would pay the two-hull sixth rank of two
against the cap of one, as in §18.34. If the whole passive fifth
is zero, the fourth cannot fill all three dirty axes, since three
fourth lifts would pay §16.9's fifth rank on the passive sites.
Thus the strict fourth/fifth are \(d\mathcal P_1,d\mathcal P_2\).
At the first seeded passive proper row the actual degree-four
short hull forces three distinct earlier seeded dirty heads,
all off that row's clock. The first-clean gate of §§18.33, 18.37
(840 roles, product 90187) excludes this bank.

In every other row of the census let \(r=\dim W_D\). The hidden
fifth coordinates have number \(4-r\): for \(k=1,r=2\) there is
the extra lift already described; for \(k=2,r=1\) it is forced
by the passive fifth rank floor. For \(r=3,2,1\) there remain,
respectively, \(3,2,1\) passive \(a\)-sites. As \(W_D+CW_D\)
grows and the sixth rank is at most five, its dimension is \(r+1\),
with precisely the hidden axes as the sixth kernel on \(D\).
The one-exit staircase of §18.28 therefore gives the actual passive
fifth/sixth banks \(z\mathcal P_{r-1}(C),z\mathcal P_r(C)\);
the first \(r\) shifts have true fifth lifts after the hidden
corrections. The \(r=1\) case is §16.7a: the five \(D\)-seeds are
available, and the remaining \(a\) is either seeded or an allowed
seed-zero raw site.

**A common row comparison for ranks three and two.** If \(\ell\)
is supported on clock \(a\) and kills the seed and true sixth reads
there, \(\ell A\) kills fifths and its seeded scalar pools are
\(K/H'(x)\) on \(0,S\). Indeed \(\ell A p(C)g=0\) for
\(\deg p\le5\) by the true discrepancies and \(\ell g=0\).
Its hidden-coordinate taps vanish by the genuine sixth advances
of the hidden fifth lifts. All comparisons below are within the
same causal cut, possibly including the true sixth-clean current.
For \(r=3,2\), the \(r\) masked \(\beta(C-a)C^jz\) moments give
\[
 z_x=\frac{N(x)}{\omega_xP_S'(x)}\quad(x\in D),\qquad
 0\ne N\in\mathcal P_{4-r}.
\]

For \(r=3\), the three passive \(a\)-sites have a nonzero joint
left annihilator \(L\) of seed and \(z\). Every \(\ell\in L\)
kills the sixth. Its advance tested on the true fifths
\((C-a)C^jz\), \(j=0,1\), gives
\[
 K\sum_{x\in D}\frac{x^j N(x)}
                    {\omega_x P_D'(x)H'(x)}=0 .
\]
The signed affine pair of §18.1 forces \(K=0\).
Thus \(\ell A\) is zero off the passive \(a\)-sites and still kills
seed and \(z\) there. This nonzero \(A,C\)-invariant seed annihilator
contradicts full \(E_{11}^+\).

For \(r=2\), first suppose seed and \(z\) on the two passive
\(a\)-sites have joint rank at most one. Use the same nonzero
annihilator \(L\). If both seeds vanish, the \(a\)-pool forces \(K=0\).
Otherwise fit \(z,Cz\) on \(0,S\) by polynomials \(p,p_1\) of
degree at most six, correcting the hidden coordinates by their
actual lifts on the strict cut. If \(K\ne0\), the true fifth tests
against \(\ell A\) kill both top coefficients, so \(p_1=Xp\),
\(\deg p\le4\). The genuine compensated sixth \(Jp\) then satisfies
\(Jp=pq_2\) on every scalar node with \(\deg q_2\le2\), hence
identically. This makes the anchored nonzero \(p\) a monomial
(compare the lowest and highest powers). But the matched
\(\beta(C-a)z\) test integrates \((X-a)p\) from \(0\) to \(a\)
and cannot vanish. Its current read is zero, and hidden taps
are zero. Thus \(K=0\) and \(L\) is invariant as before.

Otherwise causally clear the later \(z\)-read using the earlier
one if necessary. The resulting old \(a\)-site \(c\) with zero
\(z\)-read is genuinely sixth-clean and has nonzero seed by
nonalignment; normalize it. Use \(\ell=(e_{11}-e_c)^{\mathsf T}\).
The true fifth \((C-a)z\) fits \(p_a\) of degree at most six on
\(0,S\), with \(p_a(0)=p_a(a)=0\) and \(p_a(x)=(x-a)z_x\) on
\(D\). Match the whole cut through the current, restoring any
hidden input off \(a\) by its actual fifth lift, not by the mask.
If \(K\ne0\) the top coefficient is zero, and the genuine
compensated sixth puts \(Jp_a|_D\) in \(z\mathcal P_2\).
These are exactly §18.29's binary \(D\)-only top condition and
five cleared four-site cofactors, with the same \(\omega_x\).
That check excludes every nonzero quadratic numerator \(N\)
(six roles; pivot/rank products \(1197,344\) at \(1237\) and
\(69288,97884\) at \(100279\)). It needs neither the ternary
last-column branch nor \(K=\kappa\). Hence \(K=0\).
The true \(z\)-test kills the remaining nonclean passive \(a\)-tap,
so \(\ell A\) is proportional to \(\ell\) by its zero seeded pool.
This again contradicts full \(E_{11}^+\). No new replay is needed.

### 18.50. Completion of the four-varied chart for uniform nonzero values

Keep the exact hypotheses of §18.48 except that each proper dead
fibre has **at most one nonzero** forward cube value; a fibre can
be globally zero. This finishes the four-varied, active-old-\(a\),
\(M\ne0\) chart at physical eleven. In particular it asserts
nothing about the other variation counts or the unrestricted width.

**The scalar cyclic test.** Suppose the true forward fourth/fifth
are \(d\mathcal P_1,d\mathcal P_2\), and a fixed cubic \(h\) gives the
nonzero forward cube at each active label. The first five proper
rows are distinct and active. Before them a new first silent row
fails the seeded short/840/720 checks used in §18.44. If the first
silent row repeats an active label, subtract its earlier unit-seed
mate in the causal word flag. It becomes an active seedless raw
tied to an earlier seed, excluded by the actual §18.23 ingress tests.
This is a word similarity only. The strict census in this chart
prevents two active old rows on any clock, so no earlier active
repeat is concealed here.

Use §18.24's monic degree-twelve first-four quotient
\(\mathcal P(U)\), at the actual first five clocks \(r,s,w,x,y\).
The fifth normalized cube \(H\) is the degree-three interpolation
of the first four cubes. The current-diagonal column of the
\(ACd\) comparison is zero: \(Xh(X)/c\), \(c=r^3/6\), is the
degree-four fit on \(0,r,s,w,x\). Thus the second actual marked
residual of §18.44 itself vanishes at \(H\).

For \(m=1,2,3\) put \(U_m=(s/r)^m\). The exact factor of
\(\mathcal P\) at \(U_m\) has order at least \(m\). Indeed use
\(h_\epsilon(X)=c((X-\epsilon)/(r-\epsilon))^m\) in the actual
first-four moment solves. Modulo \(\epsilon^m\) its origin value
vanishes, so the true \(d,Cd\) inputs on this cut match
\(h_\epsilon, Xh_\epsilon\). The constructed scalar discrepancies
through degree four are \(0,0,d,E(C)d,D(C)d\), with \(E,D\) affine
and quadratic. The primitive ratios \(Jh_\epsilon/h_\epsilon\)
and \(J(Xh_\epsilon)/h_\epsilon\) are affine and quadratic modulo
\(\epsilon^m\) (the constant endpoint terms have higher order).
Thus the calibrated \(Ad/d,ACd/d\) comparisons are actually
satisfied modulo \(\epsilon^m\), giving
\(F,R_1,R_2=0\bmod\epsilon^m\). The physically removed
\(h_rh_sh_w\) is a unit there, so the padded \(F,G^\flat\)
resultant vanishes to that order. The derivative of
\(U(\epsilon)=((s-\epsilon)/(r-\epsilon))^m\) at zero is nonzero.
The old \(U^3,F_2(U)\) factors are units at these parameters
(the \(F_2\)-guard is checked). Hence divide exactly by
\(\prod_{m=1}^3(U-U_m)^m\) before reducing the algebra. The
degree-six quotient has unit fifth marked norm.

For a removed parameter the actual \(V,W\) recoveries are the
corresponding monomial ones, by the zero-shift profile and the
same unit recoveries. Thus \(h\) is a nonzero multiple of \(X^m\).
Let \(s_0\) mark the cubic-zero sites. At the first proper silent
row of clock \(z\), the actual cyclic fourth/fifth and scalar
discrepancies give the primitive reads \(Jh(z),J(Xh)(z)\) of
\(h(C)s_0=h(C)\mathbf1-d\) and its clock shift. Both inputs
vanish strictly before that row, including at literal zero.
Their genuine diagonals would be both \(z/(m+1)\) and \(z/(m+2)\).
This rejects all removed monomial parameters.

**Six global forward cubic labels.** By §§18.13/17 the reverse
fifth is cyclic, there are five or six reverse labels, and the
grade-six mixed \(d\)-cofactor is nonzero. Earn \(b=15\) and the
five active seeded proper predecessors by the same actual ingress
of §18.48.

With six reverse labels all dead fibres double. On the five
actual preceding proper seeds, the weighted reverse detection
forces one forward-active and one forward-silent dead site, with
the reverse dead cube solely on the latter. This does not
require weighted detection at \(a\). Put
\(D_0=\bigoplus_x\mathbb R d_x\). The true forward sixth is dead,
and its six local pairings with \(v\) lie on the constant
cofactor line by \(v\mathcal P_4\). Its local-zero kernel on dead
coordinates is \(D_0\). If \(F_6^+\subset D_0\), its dimension
and first advance give rank at least six with zero silent
trace, and the §15.37 compensation gives two independent
seventh reads at the first three proper silent labels,
contradicting the sole remaining direction. Thus
\(F_6^+=d\mathcal P_3+\mathbb R z\) with \(z\) nonzero on the
five silent sites just detected. Since the rooted square is
in \(D_0\), it is in \(d\mathcal P_3\), giving the cubic \(h\).
A true fifth with a \(z\)-coefficient could not clock-advance
inside the sixth's one-dimensional silent trace (five distinct
clocks); a degree-three cubic multiplier cannot advance there
either. This gives the cyclic fifth and, by one more backward
grade comparison, the cyclic fourth. Apply the scalar test.

With five reverse labels, use the genuine one-clock sixth
\(e_\theta\) of §18.17, not a representation of it by the
rooted square. It cannot be strictly invisible: then \(Ae_\theta\)
would also be invisible strictly, but independent of \(e_\theta\)
since a common \(A,C\) invariant dead line annihilates the full
reverse flag. The seven directions \(d\mathcal P_4,e_\theta,
Ae_\theta\) would then leave just \(d\mathcal P_4\) strictly
(the five cubic powers are independent on the at least five
strict active labels). The true sixth masking the three strict
varied labels \(T\) fits \(p\) through the strict crop, nonzero at
old \(a\), zero at \(0,T\). Its real compensated seventh \(Jp\)
would vanish at the three strict zero cube sites in \(T\);
four double roots in degree at most seven forbid this. Thus a
selected triple cannot be on a strict singleton: its actual
\(\omega_{a\theta}\ne0\) and \(\beta_a e_\theta=0\) would make it
strictly invisible.

If a strictly missing \(y\) is later active, it is therefore
a selected double, with zero late reverse cube by its actual
linear pairing. One of the other raws belongs to an ordinary
selected double with nonzero old cube, and is active. The last
is either silent omitted \(a\) or on the distinct selected triple.
Use the §18.48 one- or two-active mask through all three raws.
It kills the mixed \(d_y\) pool and the already checked pure
mask is impossible.

Now all six labels are active strictly. In the omitted double
\(e_a\) has nonzero old read, since otherwise its literal late
axis kills the true reverse seventh (and sixth) by the paid
\(6+7\) pair. A sixth-clean raw with at most two earlier active
distinct raws is impossible by the scalar and marked taps of
§18.48. Mask both ordinary active raws and the late \(a\) is
already silent. Its actual compensated zero read and the
\(e_a\)-pairing kill the old active read, giving the old pure mask.

Otherwise the selected triple has a strict \(0,h\) pair. If
its late forward cube is \(h\), the two active dead sites'
reverse cubes sum to zero. The paid rooted \(de_\theta\)
(grade nine, paired to \(v\) at grade twelve) kills the active
part of \(v\cdot e_\theta\), so the old-zero \(e_\theta\)-read
is zero. A nonzero late reverse cubic would then make the two
active \(e_\theta\)-reads equal, hence \(e_\theta\parallel
d_\theta\), impossible. If instead both the late forward cube
and the old-zero \(e_\theta\)-read vanish, the late \(e_\theta\)
read is nonzero and again the late reverse cubic is zero.
In either silent branch the old active \(e_\theta\)-read is
nonzero (else a literal sixth-clean axis). The mask of both
ordinary raws then kills the mixed pool via \(e_\theta\),
giving the same pure veto.

In the remaining triple case the late forward cube is zero
and the old-zero \(e_\theta\)-read is nonzero. The two old
\(e_\theta\)-reads differ by \(\beta_a e_\theta=0\) and the actual
nonzero tap sum. The old active tap is nonzero too, so
\(M(\theta)\ne0\). Adjust the true sixth masking \(a\) and the
two other varied clocks by \(e_\theta\) to cancel the strict
contrast. Its scalar fit on the three late labels \(L\) is
\(p(z)=M(z)/[\omega_{az}P'_L(z)]\), zero elsewhere, by the actual
tap sums; the compensated seventh gives the ordinary \(L_1\).
Mask the first two active raws, with any interspersed silent
input zero. At a masked \(\theta\) its compensated read is
zero, so the two actual old reads annihilate the old
\(e_\theta\)-pair, just like the two true \(\beta_a\) taps.
Their proportionality is \(\gamma\rho/M(\theta)\) from their
actual mixed pool. The old aggregate is
\(\gamma\rho\omega_{a\theta}/M(\theta)\), and by total zero its
weighted read is the negative of that. This gives the old
\(L_2\) on the chosen pair, without claiming separate cyclic
cancellation at \(\theta\). The unchanged §18.44 norm excludes
these ordinary \(L_1,L_2\) profiles.

**One global omission \(y\).** Apply §18.50a's position-free
uniform five-label exclusion.

The [shared runner](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-eleven-four-varied-uniform}\) reuses
both §18.24's first-four profile and §18.44's actual fifth
marked columns. At 100931 all 720 roles give products
[13439,37925,40197] for the \(F_2\) guards, distinct/nonzero
monomial roots and degree-six quotient norm. All old modes
are unchanged. The analytic factor orders above precede the
§13 split lift; no real chart is inferred from a modular gcd.

### 18.50a. Five global cubic labels force the cyclic fifth

Keep the exact six-proper live-origin mask of §18 and suppose the
forward cubic \(d\) has exactly five global numerical labels. Put
\(D_0=\bigoplus_x\mathbb R d_x\) on those five labels. By §3 the true
sixth cannot equal this clock-invariant space, so
\(F_6^+\cap D_0=d\mathcal P_3\). A fifth in \(D_0\) and its clock
advance are both in \(d\mathcal P_3\), hence its multiplier has
degree at most two on the five active labels.

If a true fifth \(f\notin D_0\) exists, then
\(F_6^+=d\mathcal P_3+\mathbb R f\) and
\((C-\theta)f=dq_3(C)\). Use §18.47's actual proper zero-total reverse
space \(W\) whose dead reads kill the five \(d_x\). Its dimension is
seven, it is clock-invariant, and it contains \(F_6^-\) by the five
genuine mixed moments. All forward fifths are dead, so a fifth
annihilates \(W\) precisely when it lies in \(D_0\). Off \(\theta\)
the clock equation makes every block of \(f\) proportional to
\(d_x\). Thus \(f|_W\) is a nonzero **one-clock functional**, though
its original vector need not be clock-local. Its kernel in \(W\)
is invariant of dimension six. The actual \(5+6\) and \(5+7\)
pairings put \(F_6^-+YF_6^-\) in this kernel. Section 3 forces
equality and forbids this invariant enlargement. Therefore
\(F_5^+=d\mathcal P_2,\ F_4^+=d\mathcal P_1\).

If every fibre has at most one nonzero cube value, the original
square lies in \(D_0\), so \(d^2=d h(C)\) with \(\deg h\le3\).
The first five proper rows are distinct and active. Before them
a first silent new clock fails the §18.50 seeded first-clean tests;
a silent repeat can be sheared to the first active seedless tied raw
of §18.23. An equal active repeat instead gives a fifth-clean
zero-seed row. Its genuine moments through degree four kill all
earlier taps, since there are at most four prior distinct proper
seeds and literal zero, and its own diagonal multiplies zero seed.
This contradicts the full word rank. These are causal changes of
the actual word flag, not new rooted assertions.

Section 18.50's scalar cyclic test now applies at the first five
actual proper rows, using the same 720-role monomial-deflated norm.
The only removed parameters have \(h\) a nonzero multiple of
\(X^m\), \(m=1,2,3\). At the first proper silent row, the true
fourth/fifth reads of the discrepancies vanish, and the inputs
\(h(C)\mathbf1-d\) and its clock mark vanish strictly earlier.
The actual diagonal would have to be both \(x/(m+1)\) and
\(x/(m+2)\). Thus the uniform global-five slice is impossible,
without a receiver-position, repetition, \(M\), or \(\kappa\)
assumption in this exact mask.

### 18.50b. The first globally omitted cubic clock is late

Keep the exact six-proper live-origin mask of §18 and exactly five
global forward cubic labels, with \(y\) the sole omitted proper label.
The uniform case is excluded by §18.50a. Otherwise the actual rooted
square and §18.47's block argument give
\(F_7^+=d\mathcal P_4+d^2\mathcal P_1\). In particular every
physical \(y\)-site is genuinely seventh-clean.

Suppose its first occurrence is at physical \(j\le11\), weighted or
not. Its actual primitive row is exact through degree six. The
nonzero proper cardinal integrals force all five labels
\(D=S\setminus\{y\}\) strictly before it. The sole \(y\)-input is its
own current, giving the nonzero unique-current diagonal and adjoint
cofactor. Before \(j\), the genuine seventh \(\Delta(XP_D)\) reads
\(-J(XP_D)\), nonzero at every \(D\)-label. Its true seventh
expression is quadratic in the physical cube, hence there is no zero
strict cube and each strict fibre has at most two values. At most
nine strict proper sites on five labels leave a singleton, so its
nonzero cube and real cardinal tap force the local pool
\(M_j=\eta(X-y)\), \(\eta\ne0\).

The same actual signed mask and three-/four-label projection of
§18.32 now apply at \(j\). The genuine fourth-through-seventh
payments are available by seventh cleanliness at this row, and the
strict sixth/seventh difference ranks are exactly the number of
varied labels: \(d\mathcal P_3\) sees each contrast and the square
directions are blockwise proportional on at most two levels. The
scalar fits, balance and compensated strict sevenths take place on
\(0,D\) with the actual row \(j\), not on a substituted weighted row.
There are at most four excess sites, so the same no-new-replay
comparison is impossible. The first physical \(y\) is at least twelve.

In particular if the first proper weighted row is physical twelve
at \(a\ne y\), its genuine nonzero \(y\)-cardinal forces \(y\) to
occur strictly earlier, a contradiction. If \(a=y\) and has a strict
copy, that also contradicts the first occurrence bound. Thus exactly
five global forward cubic labels cannot occur in the repeated-current
physical-twelve case of this mask, regardless of its \(M\).
No other global cubic count is excluded here.

### 18.51. The physical-eleven cubic cofactor must vanish

Keep the exact six-proper live-origin width-twenty mask and first
proper weighted row \(a\) at physical eleven. We finish the
\(M\ne0\) case. Sections 18.38–39, 18.43 and 18.48/50 already handle
the silent-old-current case and the one-, two- and four-varied
active-old cases. For three varied fibres \(a,t,u\), §§18.44–45/47
handle a third level through the current, and §18.40 handles the
two-level cyclic fifth. Below the three varied fibres have two
levels through \(a\), an old \(a\)-cube is active, and the true
fifth is noncyclic.

All six proper clocks occur strictly by old \(a\) and the
nonzero off-current scalar taps. At least five are strictly
cubic-active, since a missing strict cube clock is a root of
the nonzero affine \(M\). Let \(D_0=\bigoplus_{d_x\ne0}\mathbb R
d_x\) on the proper dead mask. The genuine \(F_6^+,F_7^+\)
are entirely dead by §1.

**A globally unequal nonzero pair.** Then \(d^2\notin D_0\) and
\(F_6^+=d\mathcal P_3+\mathbb R d^2\). A noncyclic true fifth
\(f\) can be chosen outside \(D_0\): a degree-three multiplier
in \(D_0\) cannot clock-advance into the sixth intersection
\(d\mathcal P_3\) on at least five active labels. Therefore
\((C-\theta)f=dQ_3(C)\) for some proper \(\theta\), the sole
possible unequal-nonzero clock by the diagonal clock quotient
by \(D_0\). Its active cube gives \(Q_3(\theta)=0\). Subtract
\(d[Q_3(X)/(X-\theta)](C)\) to obtain a true single-clock
fifth \(e\), proportional to \(d^2-dR_3(C)\) in that sixth
basis. Its actual reads respect equal cube states.

If \(e\) vanished through \(a\), so would \(Ae\), and both
would be independent modulo \(d\mathcal P_4\). Those five
cyclic directions are prefix-injective, and \(Ae\parallel e\)
would make a common dead \(A,C\) line annihilating every actual
reverse word by transposition, contradicting full rank. Thus
the seventh prefix would just be \(d\mathcal P_4\). But the
true sixth masking \(a,t,u\) has a scalar degree-six fit \(p_0\)
through \(a\), nonzero by the unmasked pools and zero at
\(0,a,t,u\). Its genuine compensated seventh gives \(Jp_0\).
This vanishes at weighted \(a\), and as a scalar read of
\(d\mathcal P_4\) would vanish at both varied \(t,u\). Four
double roots in degree at most seven give a contradiction.

Hence \(e\) has a genuine contrast at one varied clock:
a constant read on any off-current fibre is zero by its
nonzero \(\beta_a\) tap sum, and at \(a\) the current pure read
is zero. Mask the other two varied clocks by a quadratic
multiple of \(d\), and add a multiple of \(e\) cancelling the
remaining two-level contrast. This is a true scalar **fifth**
through \(a\). Its degree-at-most-six fit \(p\) has
\(p(0)=p(a)=0\) and at least two nonzero reads on the other
three proper labels, by the affine pools.

If \(\deg p=6\), this fifth adds the seventh numerical
cardinal to \(E_5^+\), and \(d,Cd,C^2d\) add three independent
contrasts. Those ten directions already fill all functions
of the ten actual clock/cube states (seven labels and three
extra levels). \(E_6^+\) still has only these states, since
its pures lie in \(d\mathcal P_3+\mathbb R d^2\). The causal
\(E_5^+/E_6^+\) plateau on eleven physical rows contradicts
full \(E_{11}^+\). Otherwise \(Jp\) is a genuine scalar sixth
by its compensated primitive through the actual current.
The scalar sixth prefix has dimension at most two by the
three contrasts, so the independent reads \(p,Xp\) span it.
The polynomial identity \(Jp=(\alpha+\beta X)p\) follows on
the seven labels in degree at most six. Its lowest term
forces \(\alpha=0\), then \(p\) is a monomial, impossible at
\(a\ne0\).

**Uniform nonzero levels, six global forward cube labels.**
With six reverse labels the rank argument of §18.50 (not its
monomial check) forces the cyclic forward fifth, already
excluded by §18.40. With five reverse labels the shared
ingress gives \(b=15\), active proper seeds before all three
raws, and omitted label \(a\). The strict extras are
\(a^2t^2u^2,\ t^3u^2\) (up to interchange), or \(t^2u^2\sigma^2\)
with a dormant equal pair at \(\sigma\). In the first two,
\(t,u\) are wholly strict and the three late labels \(L\)
are ordinary selected doubles with singleton donors. In the
dormant case \(\sigma\) must be the selected triple: two
equal strict cubes at a selected double would be zero by
weighted reverse detection, contrary to global activity.
Here \(L\) consists of \(\sigma\) and the two ordinary donors,
with \(t,u\) again wholly strict.

The actual sixth masking \(a,t,u\) has fit
\(p_0(z)=M(z)/[\omega_{az}P_L'(z)]\) on \(L\), zero elsewhere,
using the true pair sum at a dormant \(\sigma\). The real
compensated seventh gives §18.44's \(L_1\) at \(t,u\).
Mask the first two active raws for \(L_2\). If an ordinary
donor clock is strictly missing, its late raw is reverse-silent
by the local linear pairing; every other ordinary raw is
active. At the dormant triple, \(M(\sigma)=0\) exactly when
\(\sigma\) is the strictly missing label: both old cubes are
zero and its late raw is silent, leaving two active ordinary
raws. Otherwise its two old cubes are the same \(h\ne0\),
and the late one is forward-zero and reverse-active (by
weighted detection and the linear pairing). Thus at least
two distinct raws are active, and an interspersed silent
raw has zero marked input.

At a masked ordinary raw the usual singleton aggregate
gives \(L_2\). At a masked dormant \(\sigma\) the actual
mixed pool is \(h(U_1+U_2)=\gamma\rho/P'_S(\sigma)\) on the
two old copies, since the late forward cube is zero. The
actual tap sum gives \(h\omega_{a\sigma}=M(\sigma)/P'_S(\sigma)\).
By total zero and the zero masked read, its weighted
compensated read is therefore the negative of the usual
aggregate \(\gamma\rho\omega_{a\sigma}/M(\sigma)\). This is
the ordinary \(L_2\) without assuming a singleton.
The unchanged §18.44 norm covers both equations, the true
dense fifth and every first pair in \(L\).

**Uniform nonzero levels, a global omission \(y\).** The
five-dimensional \(D_0\) is not the whole sixth by the
invariant guard. Again a noncyclic true fifth \(f\notin D_0\)
satisfies \((C-\theta)f\in d\mathcal P_3\), and
\(F_6^++CF_6^+=d\mathcal P_4+\mathbb Rf\) has dimension six.
Off \(\theta\) its silent reads are zero. There are at least
four distinct proper silent clocks through \(a\), namely
\(a,t,u,y\).

An off-\(\theta\) silent clock is eligible when first read.
At \(\theta\), eligibility requires a silent read \(s\) with
\(f_s=0\), or a silent read \(s\) and two actual equal-state
sites \(i,j\) there with \(f_i\ne f_j\). In the latter case use
\(e_s^{\mathsf T}-f_s(e_i^{\mathsf T}-e_j^{\mathsf T})/(f_i-f_j)\).
Each eligible row test kills the six known seventh directions
and reads the corresponding scalar value on a clock-scalar
column. Stop at the first crop with three eligible clocks,
so they have genuine seventh trace rank at most one.

Use the three-dimensional degree-six hull family vanishing
at zero and those three clocks. If \(\theta\) is eligible,
all encountered silent clocks are selected, so use no \(f\)
correction. If it is ineligible but a silent row at \(\theta\)
already occurs, all those silent rows have the same nonzero
\(f\)-read, and equal active states there have equal reads.
One actual \(f\) multiple fits the exceptional silent inputs
and leaves consistent targets at any equal active state.
With no exceptional silent input use zero correction.
Matching the remaining active inputs by \(d\mathcal P_3\)
costs at most one condition on at most five numerical
active labels. This fits the entire real crop, including
any final diagonal and duplicate slots. The compensated
seventh reads \(Jp\); the three eligible tests recover the
three integral reads, injective by double roots. Their rank
is at least two, impossible. This uses no new replay.

This completes the \(M\ne0\) physical-eleven case: the old
active \(a\) makes one varied clock and the three strict
repetitions permit at most three others. Together with
§18.34 the remaining physical-eleven chart in this exact
mask requires a repeated \(a\) and \(M=0\), subject to the
separate zero-pool exclusions. No unrestricted bound or
existence assertion follows.


<a id="physical-twelve-a-unique-globally-active-current-clock"></a>

### Physical twelve: a unique current needs zero cubic pools

In the exact twelve-dead, six-proper, live-literal-origin real
ordinary DIRK14 mask of §18, suppose the first proper weighted row
is physical twelve at \(a\), with no earlier occurrence of its
clock. We show \(M=0\) at this receiver.

Suppose \(M\ne0\), using the actual \(\beta,\mathfrak w,d\) of §18.5.
The ten strict dead sites are on \(D=S\setminus\{a\}\), all five
labels present by their nonzero scalar taps. The current cube is
zero and \(a\) has no strict site, so \(M=\eta(X-a)\), \(\eta\ne0\).
The other five clocks have active strict cubes.

#### Globally active current

The globally active late \(a\) makes six global forward cubic labels. Thus §§18.13/17 give genuine cyclic reverse fourth/fifth, five or six reverse cubic labels, and a sixth \(w\) with nonzero local mixed \(d\)-cofactor \(\rho/P'_S(x)\). This latter assertion uses the six global labels and real three-silent compensation if the cofactor vanished, not a rooted-square hypothesis.

There are exactly **two** reverse raws in the reflected window between literal terminal and the weighted \(a\). The silent-or-repeat ingress of §18.48 applies, with fewer raw slots. Before a fifth proper seed any first silent or repeated raw is impossible by its actual fifth-clean word proof (at most one earlier raw here, and the same-clock shear is used only on zero seeds). The §18.23 first-raw gates then force \(b=15\), and the two raws are exactly physical 13–14 with five active proper seeded predecessors and the literal reflected zero. No remote unit seed is in this cut. In the five-opposite case the omitted label is therefore \(a\).

##### Five opposite labels

Their true \(v\mathcal P_4\) individual block reads require two dead sites per selected label, since the nonzero forward cube and the local linear mixed pairing would otherwise force zero reverse detection. The twelve-site census is either all doubles, with an omitted double at \(a\), or a singleton at \(a\) and one selected triple. In **both** cases \(F_6^-=v\mathcal P_3+\mathbb Rw\) and \(F_7^-=v\mathcal P_4+\mathbb Rw+\mathbb RYw\): the latter's five cyclic directions are independent, and the two additional cofactor profiles are independent since \(d\) sees all six proper labels. These are actual paid advances.

* **Omitted double.** Both late raws are at \(a\), both have zero \(v\), and their sixth and seventh restrictions are each the same one-clock \(w\) line. The earlier raw must have nonzero \(w\); otherwise it is sixth-clean and its six scalar moments kill all preceding seed taps, giving a zero word row. Subtract that raw causally from the later at the actual \(w\)-ratio, in the same-clock reflected word flag with both seeds zero. The latter is now genuinely seventh-clean. Its six scalar moments erase the preceding seed taps, and its true zero \(Nw\) read kills the sole remaining tap to the earlier active \(w\)-raw. Full \(E_{11}^-\) is impossible. No rooted assertion is made in sheared coordinates.
* **Omitted singleton and an active other raw.** All of \(d_a\) is supported on the sole late \(a\), whose \(v\)-read is zero. Mask the other actual raw by \(Q_j=(Y-\nu)Y^j\), \(j=0,1\), for its clock \(\nu\). The degree-five fits of the seed-divided masked \(v\) agree throughout the window, including both actual zero raw inputs. The genuine compensated sixths are zero at \(a\), so their mixed \(d_a\) pools kill their \(w\)-coefficients. The already verified §18.48 one-active gate then excludes this case, with no new roles.
* **Omitted singleton and both raws silent.** At the first raw the zero scalar moments of degrees zero through four leave a cofactor on the six distinct earlier seeded sites (five proper and literal zero). Its coefficient is nonzero, otherwise full word rank fails at this seedless row. Its actual \(Nv,N(Yv)\) reads vanish, so the seed-divided \(v\)-profile on those six labels is an anchored polynomial \(h\) of degree at most three: the two extra cofactor tests remove the fifth and fourth coefficients, and \(h(0)=0\). On the five leading proper seeds \(Nv-N[h(Y)g_-]=0\) by actual matching. Cyclic fourths therefore make \(Jh+hL_1=0\) on those five nodes for an affine \(L_1\). This is a polynomial identity in degree at most four, so anchored nonzero \(h\) is a monomial (order at zero makes \(L_1\) proportional to \(X\), then compare coefficients). Now the actual inputs \(h(Y)g_--v,\ Yh(Y)g_--Yv\) vanish strictly before the weighted \(a\): the two interposed raws are both silent. At that genuine weighted site the two current inputs are nonzero, since it is omitted (\(v=0\)) but its seed is nonzero. The primitive reads there are \(Jh(Y)g_-\) and \(J(Xh)(Y)g_-\) respectively, since the required cyclic fourth/fifth discrepancies and \(Nv,N(Yv)\) are zero at this clock. Thus its one actual diagonal would equal both \((1-a)/(m+1)\) and \((1-a)/(m+2)\) for the monomial degree \(m\), impossible.

##### Six opposite labels

Every dead fibre is doubled by the two nonzero local \(d,v\) tests and the twelve-site count. Thus **both late raws are at \(a\)** (none at \(a\) was strict). On each of the five other clocks both dead sites are strict.

If there are only uniform nonzero levels, the rank argument of §18.50 supplies \(d^2\in d\mathcal P_3\) and the genuine cyclic forward fourth/fifth. Indeed the five actual preceding proper weighted reverse cubes are nonzero, so each of the five other dead pairs has exactly one active forward cube and one zero; these five silent sites have nonzero trace in the noncyclic sixth, forcing the cyclic fifth. This makes no claim about the weighted reverse read at \(a\). Thus a polynomial \(h\) of degree at most three gives all nonzero cube values. The five first proper forward reads must be active and distinct: each of the five strict pairs has only one active cube, so before five active labels a first silent at a new clock fails the short/840/720 first-clean tests, or a silent repeat may be sheared against its earlier active unit-seed mate into a first active seedless raw, failing §18.23. Use the same scalar cyclic test of §18.50, including its actual first-silent monomial veto. The proof there needs no older active copy of the eventual weighted receiver in its cyclic consumer.

If a globally unequal nonzero pair exists, the same mixed-square reasoning of §§18.24/45 forces two unequal nonzero dead cubes in **every** fibre:
\[
 \langle v,d\rangle_x=0,\qquad
 \langle v,d^2\rangle_x=v_{i(x)}\Pi_x=\rho_2/P'_S(x)\ne0
\]
with \(\Pi_x\) their product and \(i(x)\) the weighted stage. A zero mixed-square cofactor would make the true square proportional to \(d\) in each local dead line, impossible. The rooted \(d^3\) pairings with \(v,Yv\), at total grades twelve and thirteen, make the sum of the two dead cubes a cubic function \(\chi(x)\), by the same cofactor moments. Thus the real sixth \(d^2-\chi(C)d\) has equal reads \(-\Pi_x\) on both dead sites. Its pairing and clock advance force the actual proper-weighted cubic ratio for every reverse sixth. Subtracting its appropriate \(v\mathcal P_3\) part leaves two opposite dead reads on each fibre, identified by the nonzero mixed \(d\)-cofactor as a multiple of the true \(v\odot d\). Hence the same actual both-six basis \(F_6^-=v\mathcal P_3+\mathbb R(v\odot d)\) and the same first-five seeded recovery of §18.24 hold. No normalization by \(M(a)\) or division by an old \(a\)-cube is used: only that section's **weighted** recovery from the actual \(Y-y_5\) sixth and actual leading four, where \(y_5\) is the fifth seed.

Let \(\tau=1-a\), distinct from the five proper seeded clocks \(I\). Mask both actual raws by the single factor \(Q(Y)=Y-\tau\). The genuine sixth \(U_Q=N(Qv)-\Delta^-p_Q\), with its degree-five scalar fit on \(0,I\), has zero read at both actual raws. Their two physical \(v\)-reads are nonzero and their \(d\)-values unequal; the two zero ratios at the same clock force the \(v\odot d\) coefficient zero and its cubic multiplier zero at \(\tau\). Its actual values on the weighted seeds are \(Jp_Q(i)/h_i\), where \(h\) is the already recovered seed-divided normalized \(v\). Evaluating their cubic interpolation from the first four at \(\tau\) is thus a necessary zero. The [shared replay](dirk14-six-proper-current-repeat-replay.py) mode \(\texttt{--physical-twelve-unique-global-active}\) reuses the accepted first-four and both-six weighted-fifth code verbatim and adds just this one evaluation. At the same split 100931 every one of the 720 monic degree-twelve quotient norms is nonzero, product **67527**. The inherited degree, pivot and denominator receipts are unchanged. The §13 split lift excludes the actual zero.

#### Globally omitted current

Now \(d_a=0\) globally and the cubic has exactly five active labels \(D\).
Use §18.47's proper zero-total block space \(W\): no endpoints, and the
dead reads annihilate every \(d_x\). It has dimension seven and contains
the true \(F_6^-\) by the five actual mixed moments. It is
clock-invariant.

**Unequal nonzero cubes.** The original rooted square gives a nonzero
form \(\lambda=\langle d^2,\cdot\rangle\) on \(W\). Section 18.47 gives
\[
 F_6^-+YF_6^-=\ker_W\lambda,\qquad
 F_6^-=\ker_W(\lambda,\lambda Y),
\]
with at least three nonzero clock components of \(\lambda\). Thus
\(F_7^+=d\mathcal P_4+d^2\mathcal P_1\): an affine square coefficient
in a dependence would have to vanish at every unequal-nonzero fibre.

On the strict crop \(\Phi=\Delta(XP_D)\) reads \(-J(XP_D)\), nonzero
at each \(D\). Its genuine seventh expression is quadratic in the
physical cube at each clock. Thus no strict cube is zero and at most
two distinct strict values occur on a fibre. Every strict difference
read of \(d^2,Cd^2\) is consequently proportional, blockwise, to that
of \(d\). If three or four labels vary, the actual sixth and seventh
difference ranks equal that count even with five extras: \(d\mathcal
P_3\) already sees those contrasts. The §18.32 scalar-sixth projection
proof applies without assuming a physical singleton at an unvaried
label. Its \(d\mathcal P_4,\Phi\) strict rank, sixth injectivity, true
balance and compensated primitives are unchanged. The unique current has
\(\delta=\omega_a,\ \kappa=\delta^2(XP_S)'(a)\ne0\), so the signed
quadratic mask covers at most two varied labels. Hence the ten
strict dead sites are five unequal nonzero doubles.

The paid linear and rooted-square tests of §18.47 against
\(v\mathcal P_4\) kill the reverse cubic on any such double without
a third dead site (including its weighted read, by total zero).
The original nonzero reverse cube at physical 19 therefore uses
one late dead slot at its clock \(x\in D\). The other slot is at
\(a\), since \(a\) is a dead label in this exact mask. The reverse
cubic is supported on at most \(x,a\). The receiver-free minimum
of §18.17 now gives \(f_5^-=4\), and its true shifts give
\(F_5^-=\ker_W(\lambda,\lambda Y,\lambda Y^2)\).
In particular the original zero-total \(a\)-pair line is a true
fifth. Add the raw \(a\)-read to its later weighted mate in the
reflected order: all genuine sevenths have zero total on this
pair, so the weighted current is now seventh-clean, with its
seed unchanged. The pair line becomes the actual raw fifth axis.
Concentrate the \(x\)-part of \(v\) at physical 19 (grade at most
four by one clock mask). Both causal same-clock operations carry
the full word data, not separate rooted products.

The two actual axes have zero raw taps in both receiver rows
\(\beta^-,\mathfrak w^-\) by their grades and the seventh-clean
current. The cardinal pool at \(x\) forces the other \(x\)-site's
carried seed to be nonzero. The current diagonal is its nonzero
cardinal weight, so the adjoint cofactor is nonzero as well. The
five passive proper measurements therefore have the aligned
fourth Gram of §§16–16.7: the two adjoint tests put an anchored
fourth profile in \(X(X-r)\mathcal P_2\), \(r=1-a\), and the three
scalar tests integrate it against every quadratic with the
definite signed weight \(X(X-r)\) on \([0,r]\). All passive fourth
reads vanish. Yet physical 18 is a passive seeded label distinct
from \(x,a\). Its cube is zero and its actual \(Nv\)-read is nonzero
by the degree-two cardinal tap into physical 19. Both changes
preserve those original early reads. This is a contradiction.

**Uniform nonzero values.** Section 18.50a excludes the uniform
five-label case, without using any current-clock copy or pool.

Together these omissions and the globally active case exclude a
unique-through-twelve \(a\) with \(M\ne0\) in this exact mask only.
Repeated-current or zero-pool configurations at physical twelve
are not excluded here.


### Physical twelve: zero pools also require an earlier copy

Keep the exact §18 mask and first proper weighted physical twelve
at \(a\), with no earlier \(a\). Now suppose \(M=0\). The actual
strict crop has ten proper sites on \(D=S\setminus\{a\}\), five
extras beyond its five nonzero cardinal pools. A singleton is
cubic-silent, while \(d_2\ne0\). Causally focus \(\beta\), then
concentrate each active cubic away from its zero-cube measurement.
There are \(k\) original seeded dirty heads, each a genuine strict
coordinate of cost at most \(k+2\) from \(d\mathcal P_{k-1}\),
where \(1\le k\le5\). All transfers concern actual word profiles.

**Two, three and four blocks.** For two, the §18.55 two-fourth-axis
hull and eigenline proof still gives the passive rank-two bank
or the §16.7a contradiction. Its no-eigenline clause uses the
generalized §18.42: three spare coordinates cause no change, since
the four-passive-read test counts actual early raw clock roots.
For three and four use §18.55a's actual shared axis arguments.

**One block.** The typed 1260 transfer treats the low fifth without
a fourth eigenline. Removing actual fourth/fifth eigenlines gives
the §18.56 rank-one or four-hidden contradiction, or the rank-two
passive \(z\mathcal P_1,z\mathcal P_2\). Two fourth lifts permit
§18.42. A fifth-only lift uses §18.56's first-four refunds with
its actual fourth lift of \(z\): every early active raw clock lies
off those four seeded labels, so only one distinct such clock can
occur in \(D\). The no-raw and one-clock refunds require no bound
on later spares.

It remains the saturated passive \(z\mathcal P_2,z\mathcal P_3\)
without an eigenline. The three lower shifts have genuine fifth
lifts. A row annihilating seed and \(z\) on each passive fibre and
the hidden input kills the sixth. Its advance ignores the dirty
input and its degree-five scalar moments separate the six seeded
pools \(0,D\). The three true \(z,Cz,C^2z\) tests then isolate all
remaining \(z\)-sums if at most three fibres are nonaligned; the
other fibres have \(z\) proportional to seed. Such rows would form
a nonzero invariant annihilator on the nine passive sites (at most
eight constraints). Thus the four extras are four distinct
nonaligned pairs.

Clear one seed per pair causally. Through the cut before the fifth
seeded label, the hull of zero and the first four seeded labels
marks only the genuine dirty third. Its true scalar sixth has
nonzero fixed reads at those four sites, so \(z\) is nonzero there.
Each earlier active raw forces a multiplier root off these four
labels. There is only one such clock in \(D\), so at most one raw
precedes the fifth seed. Mask the first two actual raws
\(\tau,\rho\) by the genuine fifth \((C-\tau)(C-\rho)z\).
Through the second raw its anchored degree-five fit \(p\) uses all
five actual seeds, with the dirty input restored. At least two of
the four earned nonzero seed reads are not masked, so \(p\ne0\).
Its actual sixth gives \(Jp(\tau)=Jp(\rho)=0\) and \(Jp\in
p\mathcal P_1\) on the other three labels, from the two cubic
multiplier roots. This is exactly §18.46's 60-role comparison with
both roots in the fit set \(D\) (the omitted label is \(a\)).
It leaves all three unmasked values free and divides by none.
No earlier retained seed is identified with a later \(\beta\)-read.

**Five blocks.** All \(D\)-fibres are strict doubles. Four genuine
dirty sixth directions leave at most one measured sixth direction,
so a nonzero measured fifth and its clock shift would give an
invariant measured line forbidden by the actual \(\beta\)-weights.
Five dirty-supported sixths are also impossible: they would pay the
degree-six hull family through the first three measured labels,
giving seventh rank three against \(7-5=2\). The dirty-supported
sixth image is therefore \(d\mathcal P_3\), so the strict fifth and
fourth are \(d\mathcal P_2,d\mathcal P_1\).

If each pair has one zero cube, the original measurements were
already at the zero cubes by the actual zero pools. The original
square then lies in that dirty-supported sixth image and gives a
cubic \(h\) on the five nonzero values. The first-silent guards and
§18.50 scalar cyclic test apply to the true strict flags, including
the actual first-silent diagonal. Otherwise a strict pair has
unequal nonzero cubes. When \(a\) is globally omitted, the preceding
omission proof gives the true seventh quadratic in the cube and
the nonzero strict \(\Delta(XP_D)\) reads, so all five strict doubles
are unequal and nonzero. Use its reverse two-slot and aligned
fourth argument starting from those doubles, with no signed mask
or nonzero \(M\) required. When \(a\) activates later, the preceding
globally active proof needs only the five strict active \(D\)-labels
and the latter activation: its actual mixed sixth, two-raw ingress,
five-label masks and same-clock six-label comparison do not use
\(M\). Thus it also applies here.

Together with the nonzero-pool argument, an actual physical-twelve
receiver in this exact mask must have an earlier copy of its clock.
No repeated-current configuration is excluded by this union.
There is no new replay.


<a id="physical-twelve-repeated-both-six"></a>

### Physical twelve: six cubic labels in both orientations

Keep the exact §18 six-proper live-origin mask and suppose both actual
cubics see all six proper labels.

**Uniform nonzero cubes, at any position.** The true cyclic reverse
fourth/fifth of §18.13 give nonzero cubes at physical nineteen and
eighteen. Their clocks \(u,y\) are distinct proper reflected clocks:
the actual eight weighted labels include both literal endpoints.
The first cube is its seed times \(u^3/6\). If the second cube
vanished, its actual normalized degree-two scalar tap into nineteen
would be \(-y^3/[6u(u-y)]\) by the cardinal on \(0,u,y\).
Its true \(Nv\) would not vanish, contrary to cyclic fourths.

All dead fibres double by the local linear tests. With at most one
nonzero forward cube value per fibre, each of those two detected
weighted clocks has one silent dead forward site: equality of two
active cubes would force weighted reverse zero by the total pool.
The forward sixth is \(d\mathcal P_3+\mathbb R w\) with
\(w\notin D_0=\bigoplus_z\mathbb R d_z\), since otherwise its clock
advance fills invariant \(D_0\), forbidden by §3. The five true
\(v\mathcal P_4\) tests put its local \(w,v\) pairings on the nonzero
constant cofactor (zero would put \(w\) in \(D_0\)). In particular
\(w\) is nonzero at both earned silent sites. For a true fifth and its
clock advance the \(w\)-coefficients \(\alpha,\gamma\) satisfy
\(\alpha x_1=\gamma=\alpha x_2\) there, so both vanish. The six
active labels force the remaining fifth multiplier to have degree
at most two; the fourth is cyclic as well. The rooted square in
\(D_0\) now gives \(d^2=dh(C)\), \(\deg h\le3\).
The position-free §18.50a cyclic scalar consumer excludes this
uniform profile, with no first-receiver premise or new replay.

**Unequal nonzero cubes at twelve.** Suppose some dead fibre has two
unequal nonzero forward cubes. If \(a\) has no strict copy, both late
raws are at \(a\) and the preceding same-clock pure-sixth check
applies. For a repeated \(a\) we use a separate distinct-raw test,
without a premise on \(M,\kappa\) or the actual diagonal \(\delta\).

The preceding two-raw ingress and both-six unequal bank apply without
uniqueness of \(a\). Every dead fibre doubles, with unequal nonzero
forward cubes and both reverse raws active. All six labels occur
strictly before \(a\) by the proper cardinal taps and its old copy.
Thus the two actual late raws (physical fourteen then thirteen) have
distinct reflected clocks \(\tau,\sigma\). The true seventh is
\(v\mathcal P_4+(v\odot d)\mathcal P_1\) by §§18.24/45. Its five
weighted predecessor reads detect the cyclic five directions,
since \(v\odot d\) has weighted zero; those two raw reads then detect
the other two directions, since the raw products are nonzero.

Write \(r=1-a,\ Q=(Y-\tau)(Y-\sigma)\), and let \(h_i\) be the
normalized seed-divided cube on the actual five proper seeds. The
degree-five fit \(p\) of \(Qh\) there and zero at literal zero makes
\(e=Q(Y)v/c-p(Y)g_-\) vanish through both raws, with \(c\) the
nonzero normalizing cube. The true sixth
\(U=Ne+(Jp)(Y)g_-\) has weighted ratio \(P_3\), the cubic interpolating
\((Jp)(i)/h_i\) at the first four proper seeds.

* If \(\delta\ne0\), the actual commutator
  \((YN-NY-N^2)e\) is a seventh, zero through both raws and hence
  identically zero. Its current read \(-\delta^2e_a\) forces \(e_a=0\).
  For \(r\in\{\tau,\sigma\}\) this gives \(p(r)=0\).
  Otherwise \(Q(r)h_r=p(r)\) and \(h_rP_3(r)=Jp(r)\), giving
  \(Q(r)Jp(r)-p(r)P_3(r)=0\) without a division at \(r\).
* If \(\delta=0\), actual causality gives \(h_rP_3(r)=Jp(r)\)
  without making \(e_a=0\). The true \(\beta_a\zeta=0\) for the
  preceding sixth \(\zeta=d^2-d\chi(C)\) uses equal dead reads
  \(-\Pi_z\) on each pair and the full old tap sum at \(a\).
  The paid mixed-square cofactor gives
  \(K h_r=-\omega_a/(b_a P'_S(a))\), with
  \(K=\sum_{z\ne a}\omega_z/(b_z P'_S(z)h_{1-z})\).
  Thus \(K\,Jp(r)+\omega_a P_3(r)/(b_aP'_S(a))=0\).
  Here \(b_z\) denotes the weight at the unique weighted \(z\).

Use §18.50's exact monomial deflation of the §18.24 profile, with
the same degree-six quotient. At a removed parameter the actual
weighted fifth recovery gives the same monomial \(H\) as the first
four: \(J((X-y_5)H)/H\) is quadratic and so satisfies its checked
unique fifth comparison. The real fourth/fifth identities on these five anchored reads give
\(Nu=Yu/(m+1),\ N(Yu)=Y^2u/(m+2)\) globally for
\(u=H(Y)g_--v\), as in §18.50a. It is nonzero on the active raws,
so its first nonzero actual diagonal would have to give both
\(Y/(m+1)\) and \(Y/(m+2)\). No removed parameter is feasible.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-twelve-repeated-both-six-unequal}\)
uses the preceding leading-four and true weighted-fifth bank.
At 100931 the inherited guards are \([79110,79110,38942,79110,79110]\)
and \([4609,20377,33433,39154,1,1,99990,65470]\).
For nonzero diagonal with \(r\) masked/unmasked, then zero diagonal
with \(r\) masked/unmasked, the exact counts and norm products are
\([3600,7200,3600,7200]\) and \([17216,70690,80096,71384]\).
With the preceding same-clock case and the uniform argument, this
excludes six cubic labels in both orientations at physical twelve.
Five or fewer labels in either orientation are not covered here.

<a id="physical-twelve-six-forward-five-reflected"></a>

### Physical twelve: six forward and five reflected cubic labels

Keep the exact physical-twelve §18 mask, with six actual global forward
cubic labels and five reflected. The receiver-free bank of §§18.13/17
and the two-raw ingress just used again give five active proper seeds
followed by the two actual raws in reverse; the omitted reflected
clock is \(r=1-a\). There is no remote unit seed in this cut. The true
mixed sixth \(w\) has cofactor \(\rho/P'_S\), \(\rho\ne0\), and
\[
 F_6^-=v\mathcal P_3+\mathbb Rw,\qquad
 F_7^-=v\mathcal P_4+w\mathcal P_1 .
\]
The genuine ranks are five and seven. The corresponding true forward
sixth is \(d\mathcal P_3+\mathbb R e_\theta\) by the actual two \(w\)
tests of §18.17. All fibres are doubled with \(\theta=a\), or \(a\)
is a singleton and \(\theta\) a selected triple. The true rooted
square makes all nonzero cubes outside \(\theta\) uniform.

**Actual distinct active raws.** If the first raw is \(v\)-silent,
its five scalar moments leave a nonzero cofactor on the six earlier
seeded slots \(0,I\). Its zero \(Nv,N(Yv)\) reads make the actual
seed-divided fit \(h\) an anchored cubic. The five leading read ratios
make \(Jh\) an affine multiple of \(h\) as a polynomial, hence \(h\)
is a monomial. As in the preceding scalar veto, the true fourth and
fifth give incompatible diagonals at the first nonzero read of
\(h(Y)g_--v\); this column is nonzero at the omitted weighted \(r\).
If the second raw is silent, it has nonzero \(w\): otherwise sixth
cleanliness kills the six seed taps and \(Nv\) kills the first raw
tap. If two active raws share a clock, their \((v,w)\) reads must
have rank two, else a causal same-clock raw subtraction gives the
same sixth-clean contradiction. In either case the two masks
\(Q_j=(Y-t)Y^j\), \(j=0,1\), of the sole active raw clock \(t\)
have true compensated sixths zero on both actual raws. This kills
their \(w\)-coefficient and the §18.48 sole-active pure mask excludes
them. Only distinct active raw clocks \(\tau,\sigma\in I\) remain.

At each of these clocks the actual weighted and raw \(w/v\) ratios
differ. On an ordinary double, the late raw is forward-cubic-silent
and the actual strict active cube gives a nonzero old \(w\)-read.
Equal ratios would kill that read by the total reverse pool. For a
selected triple with one late raw, its two old \(e_\theta\)-reads
cannot agree: their nonzero \(\beta_a\)-tap sum would make both
zero, so its literal late axis would kill the actual active \(v\).
Equal \(w/v\) ratios would let the difference \(w-\lambda v\) vanish
at raw and weighted sites. Its old two reads then sum to zero and
kill the nonzero old \(e_\theta\) contrast; both vanish, contrary to
the mixed cofactor. Thus the five weighted seeds and the two
distinct active raws detect the entire seventh: the ratio
differences kill the affine \(w\)-coefficient at two clocks and the
five weighted seeds then kill the cyclic polynomial.

**Actual diagonal tests.** Use \(Q=(Y-\tau)(Y-\sigma)\), its
degree-five fit \(p\) on \(0,I\) and the true sixth
\(U=N(Qv/c)-\Delta^-p\) as in the preceding proof. It is zero on
both masked raws. Its \(w\)-coefficient \(\lambda\) is nonzero by
the §18.48 two-active pure mask. If \(\delta\ne0\), the actual
commutator kills the \(E_5^-\) input \(Qv/c-p(Y)g_-\) at \(r\)
by true seventh detection and the actual diagonal square.
Since \(v(r)=0\), this gives \(p(r)=0\).

If \(\delta=0\), the actual current \(U\)-read is \(b_a(Jp)(r)\),
independently of any current input mismatch. At each of the three
forward clocks \(j=a,1-\tau,1-\sigma\), the old reads of \(U\) are
proportional to the real old \(\beta_a\)-taps. This is automatic
for a singleton; on a two-site old block both kill the nonzero old
\(e_\theta\) (the late \(U\)-read, if present, is zero).
The old tap sum is \(\omega_{aj}\), including \(a\) because
\(\delta=0\). The old \(U\)-sum is minus its weighted read by the
true zero total pool. Thus \(M(j)T_j=-\lambda\rho\ne0\), where
\(T_j=b_j(Jp)(1-j)/\omega_{aj}\) by the actual mixed cofactor.
For \(x=1-\tau,z=1-\sigma\), the two homogeneous affine-\(M\)
equations give
\[
 (z-x)T_xT_z+(x-a)T_xT_a+(a-z)T_zT_a=0 .
\]
Neither test assumes a nonzero \(M\)-value or divides by a raw tap.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode \(\texttt{--physical-twelve-reverse-five}\) uses the unchanged
degree-twelve first-four bank and the actual dense fifth quadratic
of §18.44 with free fifth cube \(H\). If its clock is masked, the
two tests are constant in \(H\). Otherwise \(p(r)=0\) fixes \(H\)
with nonzero cardinal leader \(Q(y_5)L_{y_5}(r)\); check the norm
of the dense fifth at that forced value. For zero diagonal use
the constant norm or the padded quadratic Sylvester with the dense
fifth. At 100931 the two role counts are \([2880,4320]\), the norm
products are \([21140,56988]\) (zero diagonal) and \([35397,37592]\)
(nonzero), and the affine leader product is \(50106\). The
inherited §18.44 guards are unchanged.

Consequently six global forward cubic labels are impossible at
physical twelve in this exact mask: the receiver-free minimum
leaves only five or six reflected labels, both now excluded.
The unique-current union above forces a repeated current, and
§18.50b excludes exactly five global forward labels then. Thus
a physical-twelve survivor must have at most four global forward
cubic labels and \(M=0\) (a nonzero affine \(M\) has at least five
nonzero proper pools). The lower-support cases are separate.

### 18.52. A saturated seedless old current is fourth-clean and late

Keep the exact twelve-dead, six-proper, live-literal-origin width-twenty
ordinary DIRK14 mask. Let \(a\) be the first proper weighted row,
physical eleven, with \(M=0\), a repeated \(a\), and just one active
strict cubic label. After its causal cubic concentration, suppose all
remaining old \(a\)-seeds are zero and the genuine passive fifth/sixth
are \(z\mathcal P_2,z\mathcal P_3\), with no fifth clock eigenline.
We show that the sole passive old \(a\)-site is fourth-clean and
follows four distinct proper labels in \(D=S\setminus\{a\}\).
This does not exclude the remaining late positions or other banks.

**The real carrier.** The ignored dirty head must be at \(a\), physically
second: an invertible transformation on a passive \(a\)-fibre could
not erase its whole seed. In the original coordinates its old
\(a\)-cubes are all \(d_2\ne0\), because their cubic and seed now lie
on the same head. Focus the actual \(\beta\)-taps on \(D\) and normalize
their nonzero measurement seeds as in §18.49; the current is unchanged.
The fourth/fifth/sixth arguments below concern actual word flags.
The fifth and sixth ranks on this crop are four and five, including
the dirty lift. The latter restriction is injective, so the chosen
true \(z\) and its first two clock shifts are genuine fifths: each
advance agrees on the crop with its fifth lift after dirty correction.
The next two shifts are genuine sixth and seventh.

A strict row ignoring the dirty input and annihilating seed and \(z\)
on each passive fibre kills the sixth. Its advance ignores the dirty
tap and has zero degree-five scalar moments by the true discrepancies.
There is no passive seeded pool at \(a\), leaving six scalar nodes
\(0,D\); all their pools vanish. The three genuine \(z,Cz,C^2z\)
tests then separate the \(z\)-sums on the at most three repeated or
seedless clocks. As in §18.49 these rows form an invariant seed
annihilator, so they are zero by full \(E_{11}^+\). Thus the eight
strict passive proper sites are five \(D\)-measurements, two nonaligned
\(D\)-extras at distinct \(t,\rho\), and one seedless \(a\)-site \(s\)
with \(z_s\ne0\). The three paid \(\beta(C-a)C^jz\) moments give
\(z_x=N(x)/(\omega_xP_S'(x))\) on measured \(D\), with \(N\) affine
nonzero (otherwise the fifth is supported on at most three clocks
and invariant). Hence \(d,z\mathcal P_4\) have rank six on the crop.

**One strict seventh.** For \(K=XP_D\), match the strict input
\(K(C)g\) by a true multiple \(v\) of the dirty third. The seventh
\(\Phi=Av-\Delta K\) reads \(JK(C)g\) **strictly**. Its reads at
\(t,\rho\) are nonzero proper cardinals from §18.1. On a nonaligned
pair any scalar \(zQ(C)\) read must vanish, so \(\Phi\) completes
\(d,z\mathcal P_4\) to a true seventh basis.

The true sixth \((C-a)(C-t)(C-\rho)z\) fits \(p\) of degree at most
six through the actual current, restoring the dirty input. Its
compensated seventh reads \(Jp\). If a singleton \(y\in D\) had
\(z_y=0\), the seventh basis gives \(J(p-\lambda K)=0\) at
\(0,t,\rho,y\): the typed contrasts remove the cyclic multiplier
at the two pairs, and the singleton read removes it at \(y\).
The derivative also vanishes at those nodes, so \(p=\lambda K\)
by double roots in degree at most seven. But \(p\) is nonzero at
an unmasked \(D\)-measurement where \(K=0\). Thus every \(D\)-clock
has a nonzero \(z\)-read.

For a true fourth \(Z\), form the genuine rooted seventh
\(d_{\rm orig}\odot Z_{\rm orig}\) before carrying the column by the
similarity, as in §3. Strictly it vanishes off \(a\) and reads
\(d_2 Z_s\) at \(s\), by the equal original old \(a\)-cubes.
In the seventh basis its zero \(t\)-pair makes the cyclic multiplier
zero at \(t\), then \(JK(t)\ne0\) kills the \(\Phi\)-coefficient.
The multiplier vanishes at all five \(D\)-clocks and is zero.
The dirty lift has no \(s\)-read, so \(Z_s=0\). Nothing was assumed
about later \(a\)-copies or about transporting rooted products.

**The early cut.** Undo the \(D\)-only normalizations, so the original
\(D\)-seeds are one. If \(s\) has at most three distinct earlier \(D\)
clocks, its genuine zero discrepancies through degree three kill
all earlier seeded pools, using \((Ad)_s=0\) to erase the dirty tap.
Its \(\Delta X^4\) read is then also zero. The passive fourth must
lie in \(z\mathcal P_1\) by clock advance into the fifth. Its zero
ghost read gives the line of \((C-a)z\), generated by \(H=Ad\)
passively (the degree-two cardinal at the distinct second proper
seed is nonzero). Thus \(\Delta X^3=\alpha H\) on \(D\) and
\(\Delta X^4=L(C)H\) there for affine \(L\), by the zero ghost read
of the latter fifth.

Choose a three-set \(R\subset D\) including the earlier \(D\)-clocks
and put \(P=XP_R\). Through every earlier proper \(D\)-site this
input marks only the dirty head. For an earlier site \(i\) of clock
\(x\), the genuine discrepancy gives
\[
 [P(a)/d_2-L(x)+\alpha\textstyle\sum_{r\in R}r]H_i=JP(x).
\]
The short-hull value is nonzero (modulo \(5\), \(5JP(x)\) gives
\(x^5\) at the proper residue \(3\)). Hence any completed \(D\)-pair
before \(s\) would be aligned, contrary to the two actual contrasts.
The killed pools are therefore all actual earlier taps; its zero
seed gives an impossible zero word row. This proves the after-four
cut without a new replay.


### 18.53. The saturated seedless bank has no last slot

Keep exactly §18.52's actual carrier, with one seedless \(a\)-site and
two nonaligned \(D\)-pairs. Restore the original \(D\)-seeds when
reading their order. Neither pair can complete before the fifth
distinct \(D\)-seed: take four proper \(D\)-labels containing the
seeded clocks through that pair, and match their anchored hull by
the genuine dirty third. The seedless \(a\) contributes no input.
The compensated sixth reads the hull primitive there. Nonalignment
in \(z\mathcal P_3\) would force that primitive to vanish at the
paired clock, contrary to §18.42's fixed four-hull guard.

If the last strict site is the second \(t\)-mate, let \(\rho\) be
the other repeated clock. Fit the true fifth \((C-a)(C-\rho)z\)
on \(0,D\) using the earlier \(t\)-seed and restoring the dirty
input. It matches the entire strict cut **before** that last mate,
including the ghost and both \(\rho\)-sites. The actual compensated
sixth has zero read at the seedless \(a\) and equal seeded reads at
the \(\rho\)-pair. Its cubic multiplier therefore has roots \(a,\rho\).
For the degree-five fit \(p\) this gives \(Jp(\rho)=0\) and
\(Jp\in p\mathcal P_1\) on \(D\setminus\{\rho\}\). The measured inputs
are \((x-\rho)N(x)/(\omega_xP'_D(x))\) for \(x\ne t\), with \(p(t)\)
free and \(p(0)=0\). These are exactly §18.34's existing \(m=2\)
binary last-column equations and weights. Its guard excludes this
cut without reconstructing the last diagonal.

If the seedless \(a\) itself is last, use the true fifth
\((C-t)(C-\rho)z\) and its fit on \(0,D\) before that site. The two
actual earlier contrasts force \(Jp(t)=Jp(\rho)=0\). For \(j=0,1\),
let \(p_j\) be the degree-five fit with \(p_j(0)=0\) and
\[
 p_j(x)=\frac{(x-t)(x-\rho)x^j}{\omega_xP'_S(x)},\qquad x\in D .
\]
Then the nonzero affine numerator \(N\) lies in the kernel of
\((Jp_j(v))_{v=t,\rho;\,j=0,1}\). The
[shared runner](dirk14-six-proper-current-repeat-replay.py)
option `--physical-eleven-seedless-a-last` checks its 60 unordered
pair/receiver roles at each split prime: denominator/determinant
products \([157,567]\) at \(1237\) and \([76850,34469]\) at
\(100279\). The units lift by §13. The older \(m=3\) bank would
have a constant numerator over \(P'_D\); here the corresponding
numerator is \(N(X)/(X-a)\), so that bank only covers \(N(a)=0\).

This excludes the exact saturated seedless carrier of §18.52,
not other fifth ranks, seeded old-current reads or unrestricted
width twenty.


### 18.54. The one-active seedless old-current chart is impossible

Use §18.52's exact first-proper-eleven mask, with \(M=0\), just one
active strict cubic block, and all remaining old \(a\)-seeds zero
after the actual cubic concentration. The saturated no-eigenline
case is §18.53; we treat the lower and extra-axis cases. A seeded
passive old \(a\) is not covered.

**Remove real eigenlines.** The sole dirty head is at \(a\), with
its original old seed proportional to its cube. Thus
\(\delta=\omega_a,\ \kappa=\delta^2H'(a)\). The five focused
\(D\)-seeds are nonzero. If there is no passive fourth eigenline
and the passive fifth has rank at most two, the fourth is a line
(a two-dimensional fourth would be invariant). The actual \(Ad\)
at the distinct second proper seed is nonzero, giving the strict
flags \((d,Ad),(d,Ad,CAd)\) of the typed 1260 test.

Otherwise remove a genuine fourth eigenline, or a fifth-only
eigenline from the saturated fifth. Its \(D\)-measurements vanish
by \(\beta\), so it is a real extra coordinate lift, ignored by
both raw rows. With the original dirty third, this leaves a
rank-two passive fifth (for two fourth lifts use the §16.9 floor).
Any further fifth eigenline can again be made a coordinate
after correcting the already paid hidden marks. Three hidden
fifth axes give the rank-one §16.7a veto or the four-hidden-axis
hull obstruction. Thus the surviving passive fifth/sixth are
\(z\mathcal P_1,z\mathcal P_2\) by the one clock exit, giving
actual sixth injectivity on this crop. Write \(e\) for the extra
paid axis.

If no passive \(a\) survives, the strict \(0,D\) bank, with the
actual current constants above and two compensated hidden inputs,
is the full-rank \(m=2\) bank of §§18.34, 18.46. Otherwise the
fibrewise seed/\(z\) annihilator argument of §18.52 gives exactly
one remaining \(a\)-ghost with nonzero \(z\), and one nonaligned
\(D\)-pair at \(\tau\). Indeed the advances ignore both hidden
taps, zero degree-five scalar pools separate \(0,D\), and the
two true \(z,Cz\) tests separate the remaining at-most-two
\(z\)-pools. The annihilator is invariant, hence zero.

**Two fourth lifts.** Use the shared §18.42 test on the five seeded
proper measurements and the actual extras, including the seedless
old (a). It does not require a seeded mate at a raw clock.

**A fifth-only extra.** The genuine fourth projects nontrivially
after both hidden coordinates are removed: otherwise the distinct
second proper \(Ad\)-read would give a fourth lift of \(e\).
Its passive multiplier is constant since its advance stays in
\(z\mathcal P_1\). Thus some true fourth \(Z\) has passive profile
\(z\), with its hidden inputs left actual. The two
\(\beta(C-a)C^jz\) moments give
\(z_x=N(x)/(\omega_xP'_S(x))\) on measured \(D\), for a nonzero
quadratic-or-lower numerator (a zero numerator would make the
fifth invariant on at most two extra clocks). At least three
\(D\)-clocks and the ghost support \(z\).

Match \(K=XP_D\) strictly by the two hidden inputs. Its true
compensated seventh \(\Phi\) reads \(JK\), whose nonzero
\(\tau\)-cardinal and real pair contrast give the seventh basis
\(d,e,z\mathcal P_3,\Phi\), as in §18.52. If four or more
\(D\)-labels have a nonzero **actual passive physical** \(z\)-read,
form the genuine rooted seventh \(d_{\rm orig}\odot Z_{\rm orig}\)
before the shear. Off \(a\) its strict reads vanish, and at the
ghost its read is \(d_2 Z_s\ne0\). The real \(\tau\)-pair kills
its \(\Phi\)-coefficient; its cubic multiplier must vanish on
four actual supporting clocks. Thus only the two hidden axes
could remain, with zero ghost read, a contradiction.

If exactly three \(D\)-labels support \(z\), the two missing ones
are singletons \(y_1,y_2\): nonalignment makes some physical
\(\tau\)-read nonzero even if the focused measurement there is
zero. The true sixth \((C-a)(C-\tau)Z\) fits scalar \(p\) of degree
at most six through the actual current after restoring both hidden
inputs. Its genuine \(Jp\) seventh, compared with the displayed
basis, gives \(J(p-\lambda K)=0\) at \(0,\tau,y_1,y_2\), by the
pair contrast and two zero singleton reads. The derivative vanishes
there too, hence \(p=\lambda K\). This contradicts the unmasked
supporting reads of \(p\) on \(D\), where \(K\) vanishes.

Together with §18.53 this excludes exactly the one-active
seedless old-current branch. No new replay or broader \(M=0\)
claim is made.


<a id="1855-zero-cubic-pools-at-eleven-cannot-have-two-active-blocks"></a>

### 18.55. Zero cubic pools cannot have two active blocks

Keep the exact six-proper, twelve-dead, live-literal-origin
ordinary DIRK14 width-twenty mask. Suppose the first proper
weighted row is at \(a\), \(M=0\), and exactly two strict proper
numerical blocks have nonzero cubic reads. This is impossible,
with no restriction on the receiver position, the old \(a\)-scalar
pool, or the number of old \(a\)-copies. This includes the previous
repeated-eleven case; no other active count is excluded here.

Both raw rows ignore each active block: use the zero cubic
pools for \(\beta\) and the true \(\mathfrak w d,\mathfrak w Cd\)
tests for \(\mathfrak w\). Causally concentrate the two cubes on
their first nonzero heads. Their real coordinate lifts from
\(d,Cd\) cost at most four. Focus the remaining actual \(\beta\)
taps on \(D=S\setminus\{a\}\); the nonzero \(\omega_x\) give five
seeded measurements there. The current is unchanged, regardless
of which old \(a\)-seeds survive.

The first two seeded passive proper labels and the two true
fourth lifts pay the hull pair of §16.9, so the passive fifth
has rank exactly two. A clock eigenline in it vanishes at every
\(D\)-measurement by the true \(\beta(C-a)\) test. Concentrate it
causally and compensate its true fifth lift. If the remaining fifth
is invariant, it supplies a fourth hidden fifth and the §18.34
hull obstruction; otherwise its independent clock advance
gives the exact rank-one fifth/sixth test of §16.7a. The five
seeded \(D\)-measurements survive both comparisons.

Without an eigenline the one-dimensional clock exit gives the
actual passive \(z\mathcal P_1,z\mathcal P_2\), with true fifth
lifts after restoring the two paid fourth inputs. Its extra
sites, including an unmeasured or seed-zero old \(a\), are exactly
the proper raw roles of §18.42. That shared test excludes the
bank: its compensated cuts use the first four seeded proper
labels, with no bound on later extras. No new arithmetic.


### 18.55a. Three zero-pool blocks, and four at physical twelve

Keep the exact §18 mask and \(M=0\) at the first proper weighted
receiver. Three active strict cubic blocks are impossible,
independently of its position. Four are impossible at physical
twelve, with either a unique or repeated current.

Concentrate the actual cubes and focus \(\beta\) on the five
\(D=S\setminus\{a\}\) measurements. Each retains its nonzero
seed by \(\omega_x\ne0\); the dirty heads retain original seeds.
The strict dirty coordinates are genuinely lifted by the
marked cubics, and every primitive below restores all hidden
inputs on its actual cut.

**Three blocks.** Three hidden fifths give passive fifth rank at
most one. A noninvariant line and its clock advance give §16.7a;
an invariant line vanishes on the \(D\)-measurements by the true
\(\beta(C-a)\) test. Removing that true fifth would give four
hidden fifth inputs, contradicted by the two-hull sixth rank of
§18.34. If the passive fifth is zero, its first passive proper
site is seeded: otherwise five true scalar moments kill all
earlier taps to the at most three dirty heads and literal zero,
giving a zero word row. The fourth cannot fill all three heads,
since then the marked \(X(X-x)\) at this first passive \(x\)
would give a nonzero actual fifth read. Thus the fourth and fifth
are \(d\mathcal P_1,d\mathcal P_2\). The short scalar hull forces
all three heads earlier and off \(x\); the actual first-clean
§15.10 comparison (840/90187) excludes the bank. No later
passive census enters the argument.

**Four blocks at twelve.** After four sixth heads and five
\(D\)-measurements, the ten strict proper sites leave exactly one
passive spare. This can be an old \(a\). The measured sixth has
rank at most one. A nonzero measured fifth would make this line
invariant under the clock, forbidden by \(\beta(C-a)\) on the
distinct \(D\)-measurements. If a fifth reads the sole spare,
the actual sixth has all five hidden coordinate lifts. Match
\(XP_R\mathcal P_2\) through the first three distinct \(D\)-reads
\(R\), including any actual seeded hidden marks. The compensated
sevenths have rank three there by the four-double-root test of
§2, against the cap \(7-5=2\). Thus the passive fifth is zero.
Four hidden fifths would already fail the two-hull sixth rank
test, so \(F_5,F_4\) are \(d\mathcal P_2,d\mathcal P_1\) on the
crop. The first passive site must be seeded by its five true
moments (at most four seeded heads plus zero before it). The
actual §16.8 first-clean/first-copy/unpaired checks now apply,
including the all-proper \(720/64359\) roles. No replay changes.

### 18.56. In the six-proper live-origin chart, the first proper weighted row is at least twelve

**Scope.** Keep the exact real ordinary DIRK14 width-twenty mask of
§18: twelve dead weights on the six proper clocks and a live literal
forward origin. We finish physical eleven. This does not improve the
unrestricted 20–21 interval.

By §§18.34, 18.51 the current \(a\) repeats and \(M=0\). First suppose
there is exactly one active strict cubic block. Concentrate it on the
true third head \(d\), physically second, and focus the actual
\(\beta\)-taps on \(D=S\setminus\{a\}\). Both raw rows ignore the head;
the five \(D\)-seeds survive by \(\omega_x\ne0\). All changes carry the
actual word flags and leave the current unchanged. If no passive
old-\(a\) seed survives, use §§18.52–54. Otherwise there are six seeded
proper labels and two passive extras. No assumption on the strict
old-\(a\) scalar pool \(B_a\) is needed.

**Lower ranks and the fifth-only lift.** The rank and eigen-axis
reductions of §18.46 use the true physical-three \(Ad\)-read, the
two-hull floor and the three-hidden rank-one veto of §16.7a. They work
here with the five actual \(D\)-seeds: a passive eigenline is zero at
every \(D\)-measurement by \(\beta\), so removing it uses a true
coordinate lift and does not discard a \(D\)-seed. Without a fourth
axis, passive fifth rank at most two gives the actual typed 1260 flags
\((d,Ad),(d,Ad,CAd)\). Removing one eigenline leaves fifth rank two
(by the two-hull floor for a fourth removal, by saturation otherwise).
A further eigenline gives the three-hidden §16.7a or four-hidden
§18.34 veto. With no further eigenline the bank is
\(z\mathcal P_1,z\mathcal P_2\) at grades five and six. Two fourth
lifts give §18.42. If the extra lift \(e\) is fifth-only, the genuine
fourth projects to a nonzero constant multiple of \(z\) (its clock
advance is still in \(z\mathcal P_1\)); choose such a fourth \(Z\).
The kernel on fourths after removing \(d,e\) is just the dirty line.

Clear later passive seeds as in §18.42 and let \(R\) be the first four
proper seeded passive clocks, \(T\) their first three. The sixth
\(JK_R\), \(K_U=XP_U\), is paid by the two genuine hidden inputs.
If one active raw clock occurs through the fourth read, mask it
in \(Z\); its true fifth fits degree four on the whole cut and the
two affine ratios give §18.46's 15-role refund. If none occurs, the
true \(z,Cz\) fits give the two quadratic-fit quartics and the same
60/90/540 tests according to the actual \(e\)-mark. Neither case uses
later raw reads or requires a seeded mate.

**Two active raws at the fourth cut.** Their clocks are off \(R\),
by the nonzero \(JK_R\) reads and the two roots in its multiplier.
There are seven passive proper sites after the two hidden removals.
If all six proper seeds survive there is only one extra; if both
raw clocks were in \(D\), at most one could be outside \(R\).
Thus the two clocks are \(a,\tau\), with
\[
 z_x=\frac{JK_R(x)}{(x-a)(x-\tau)}\quad(x\in R)
\]
up to scale, and the hidden \(e\) at \(a\) carries the entire old
passive \(a\)-seed.

If a raw \(\eta\) precedes the third passive seed, take
\(K_{\{a,x,y\}}\) through the cut just before that seed, where \(x,y\)
are the first two passive labels. The hidden \(e\)-mark vanishes;
matching the true dirty input pays its fifth. The affine multiplier
has root \(\eta\), so \((X-\eta')JK_{\{a,x,y\}}/JK_R\bmod P_{\{x,y\}}\)
is constant, with \(\eta'\) the other raw. As in §18.42, the scaled
primitives reduce to \(X^5\) and \(- (\sum R)X^5\) in the monic
quotient modulo 5; the coefficient of \(X\)
is \(-1/\sum R\ne0\). Both raws are therefore after \(T\). If \(e\)
is also after \(T\), the paid \(JK_T\) fifth gives the same prohibited
quadratic coefficient as §18.42.

If \(e\) is between the second and third seeds, their first-two
cubic hull \(Q=X(X-x)(X-y)\) gives the actual fourth ratio
\(JQ(x)z_y-JQ(y)z_x=0\). If \(e\) precedes the second seed, the
first two distinct seeded nonaxis clocks are \(a,x\).
Their true cubic-hull fourth fixes the actual seed-divided read
\(Z_e=z_x J[X(X-a)(X-x)](a)/J[X(X-a)(X-x)](x)\):
a fourth with the same passive projection differs only by \(d\).
Fit \(Z\) on \(0,a,T\) with that read, matching only the true dirty
input; both raws are later. The true degree-four fit \(p\) must give
\(Jp/z\) affine on \(T\). The [shared replay](dirk14-six-proper-current-repeat-replay.py)
mode `--physical-eleven-fifth-only-two-raws` checks these two 360-role
conditions, respectively products \(86886,72881\) at \(100279\),
with short-cubic guards \(62866,62866\) and \(JK_R\) guard \(22445\).
All earlier replay modes are unchanged.

**Saturated without an eigenline.** In \(z\mathcal P_2,z\mathcal P_3\),
§18.46's scalar-pool annihilator forces two nonaligned pairs, using
\(\beta(C-a)\) rather than any division by \(B_a\). If both are on
\(D\), its remaining chronology and last-column tests have the
same seeded old \(a\), with actual taps \(B_a,\kappa/H'(a)-\delta^2\),
and the same true dirty compensation even if the dirty clock is \(a\).
Otherwise one pair is at \(a\) and the other at \(\tau\). Clear the
later \(a\)-read of \(z\) by the earlier one, or use the earlier
read if already zero. Nonalignment leaves this sixth-clean site
\(c\) with nonzero seed. Normalize and take
\(\ell=e_{11}^{\mathsf T}-e_c^{\mathsf T}\). Its advance kills
fifths and has scalar pools \(L/H'\) with scalar \(L\), by the
actual degree-five tests. The true fifth \((C-a)(C-\tau)z\) fits
\(p\) through the current by restoring the dirty mark. If
\(\deg p\le5\), its real sixth forces \(Jp=pq_1\) on \(0,S\) and
hence identically, by the two contrast roots. The nonzero anchored
\(p\) would be monomial despite its proper roots. Its nonzero
degree-six coefficient therefore makes \(L=0\). The two true
\(\ell A z,\ell A Cz\) tests then kill the paired \(z\)-sums,
leaving only opposite taps at the two clean \(a\)-sites.
The resulting invariant seed-zero row contradicts full \(E_{11}^+\).

**Census.** There is an active strict block by \(d_2\ne0\).
This proves the one-active case; two are §18.55. Let \(m\ge1\)
be the number of strict old-current copies. The five labels on
\(D\) have \(4-m\) extras; every \(D\)-singleton is silent by the
zero cubic pool. With \(m=1\), an active old \(a\) is §18.35;
a silent old \(a\) with at least three active blocks has exactly
three active \(D\)-doubles, §18.37. With \(m\ge2\), at least three
requires \(m=2\), active \(a\) and two active \(D\)-doubles, §18.49.
Earlier rows are already excluded in §18.31. Thus twelve is
the bound on the first proper weighted row in this exact mask.


### 18.57. The saturated seedless old current at twelve

Keep the exact §18 mask, first proper weighted row at physical twelve,
\(M=0\), one strict active block, at least two old \(a\)'s and no
passive old-\(a\) seed after its cubic concentration. Exclude the
saturated no-eigen passive \(z\mathcal P_2,z\mathcal P_3\) only.
The other repeated-current inventories are separate.

The dirty head is \(a\), with original unit seeds on \(D\).
There are nine passive sites and five \(D\)-measurements. The actual
seed/\(z\) annihilator of §18.52 advances with zero scalar pools,
since only \(0,D\) are seeded after removing the dirty input.
The three true \(z,Cz,C^2z\) tests kill its remaining pools if at
most three clocks have a nonaligned pair or active seedless read.
In that case there is a nonzero invariant annihilator. Therefore
there are exactly three distinct nonaligned \(D\)-pairs and one
active seedless \(a\)-site, the ghost.

The paid \(\beta(C-a)C^jz\), \(j=0,1,2\), give the measured
\(D\)-profile \(\widehat z_x=(n_0+n_1x)/(\omega_xP'_S(x))\).
If the numerator were zero, \(z\mathcal P_3,d\) would give five
hidden actual sixth coordinates; the three seeded hulls of §2
give rank three against \(7-5=2\). Thus there are at least four
supporting \(D\)-clocks and the ghost. Hence \(d,z\mathcal P_4\)
are six actual sevenths, and the true compensated
\(\Phi\) reading \(JK_D(C)g\), \(K_D=XP_D\), completes their basis:
on a nonaligned \(D\)-pair its nonzero scalar read is independent.

Restore the original \(D\)-seeds, then clear the later seed in each
pair causally. A pair cannot complete before the fifth distinct
\(D\)-seed: the degree-five hull of four labels containing its
earlier seeded clocks marks only the dirty head; its genuine
sixth forces a root at the raw clock but gives a nonzero earlier
seeded read there. Denote the three completing \(D\)-mates in order
by \(u,v,t\), and write \(I[f]\) for the degree-five fit of samples
on \(D\), zero at literal zero, and \(\phi=JK_D\). The true early
sample on a still uncompleted pair is free, not the focused
\(\widehat z_x\). Every fit below compensates the genuine dirty
input on the entire indicated cut.

* **Ghost last.** Mask \(u,v,t\) in a genuine sixth and fit before
  the ghost. The scalar seventh must satisfy \(Jp|_{\{u,v,t\}}\sim
  \phi|_{\{u,v,t\}}\) by the three contrasts, a nonsingular test
  on the two numerator coefficients and the \(\Phi\)-scale.
* **Ghost between \(v,t\).** Through \(v\) before the ghost, fit the
  true fifth masking \(u,v\) by \(f\), leaving the earlier
  \(t\)-sample free. Its sixth gives \(Jf(u)=Jf(v)=0\).
  Add the \(a\)-mask through the ghost before \(t\); the true sixth
  fits \(p=I[(X-a)f]\). Its seventh requires
  \(\phi(v)Jp(u)-\phi(u)Jp(v)=0\). The three linear rows are
  nonsingular in the numerator and free sample.
* **Ghost between \(u,v\).** Through \(u\) before the ghost fit the
  two true fifths with \(u\)-mask by \(f,I[Xf]\); their primitives
  vanish at \(u\). Through \(v\) before \(t\) the true
  \(a,u,v\)-masked sixth fits \(p=I[(X-a)(X-v)f]\), giving the same
  \(\phi\)-ratio equation at \(u,v\). These three linear rows
  determine the projective profile with the earlier \(v,t\)
  samples free before solving. Its seventh fails the affine
  comparison of \(Jp-\lambda\phi\) against \(p\) on the three
  unmasked \(D\)-reads: the ghost and two contrasts force the
  three roots of the fourth-degree multiplier.
* **Ghost before \(u\).** Fit the genuine \(a\)-masked fifth and
  its clock mark through the five \(D\)-seeds before \(u\).
  Their primitives must be quadratic times the five samples
  \(f_x\), by the genuine ghost root. Through \(u\), the true fifth
  further masked at \(u\) gives \(J I[(X-u)f](u)=0\). Through \(v\),
  adding its mask gives the true sixth with
  \(p=I[(X-u)(X-v)f]\) and the same \(\phi\)-ratio and affine pair
  of conditions as above. The two linear rows have zero
  \(f_u\)-column. In their projective plane the four-site
  quadratic-fit determinants vanish to order two at the
  \(f_u\)-only point (each term uses three distinct sample
  factors); the affine comparison vanishes to order three by
  its \(u\)-mask. Their degree-six shifts fill this exact
  codimension-three target, hence force the two transverse
  coordinates to vanish. The \(f_u\)-only profile is impossible
  at the two singleton labels, at least one of which has
  nonzero affine numerator.

The [shared replay](dirk14-six-proper-current-repeat-replay.py)
option `--physical-twelve-saturated-seedless-old-current` checks
\([60,180,360,120]\) roles, with main products
\([68,873,207,793]\) at \(1237\) and \([4202,20285,33817,16029]\)
at \(100279\), alongside all pivot/read guards and rank 25 of
the early degree-six target. No old selector or receipt changes.


### 18.58. The first proper weighted row is at least thirteen

Keep the exact §18 six-proper, twelve-dead, live-literal-origin real
ordinary DIRK14 width-twenty mask. Section 18.56 excludes earlier
rows, and the [physical-twelve cubic census](#physical-twelve-six-forward-five-reflected)
forces repeated \(a\), \(M=0\), and at most four global active forward
labels. The actual \(d_2\ne0\) gives at least one strict active block.
Sections 18.55–55a exclude two, three and four. It remains to rule
out one at physical twelve.

**The fifth-only refund.** Concentrate the dirty third and focus the
five \(D\)-seeds as in §18.56. Its lower-rank and extra-axis dispatch
is unchanged: the typed 1260 flags, §18.42 with two fourth lifts, and
the three-/four-hidden tests use no upper count on later extras.
For a fifth-only extra \(e\), the remaining fifth/sixth are
\(z\mathcal P_1,z\mathcal P_2\); a true fourth projects to \(z\),
with only the dirty third as fourth kernel. Clear later same-clock
seeds causally. Let \(R\) be the first four distinct proper passive
seeds and \(T\) their first three. The actual \(K_R=XP_R\) sixth
restores both hidden inputs and permits at most two active raw
clocks through the fourth seed, outside \(R\). Zero or one uses the
old §18.46 refunds. Two fixes the profile on \(R\) as
\(JK_R(x)/[(x-r)(x-s)]\), \(\{r,s\}=S\setminus R\).

An active raw before the third seed is impossible: through that raw
and the second seed, use a three-label hull containing the first two
seeds and the hidden \(e\)-clock if seeded on the cut, padded as needed. Its genuine
fifth has an affine multiplier vanishing at the raw, violating
§18.56's two-read mod-five linear coefficient. The \(K_T\) fifth and
the same quadratic coefficient exclude a zero or later \(e\)-mark.
Otherwise its seeded clock \(t\notin T\) occurs before the third read.
Between the second and third use §18.56's first-two fourth ratio.
Before the second, its actual short fourth through \(t,x\) fixes the
hidden mark by \(J[X(X-t)(X-x)](t)/J[X(X-t)(X-x)](x)\) times the
\(x\)-profile, for \(x\in T\). Fit on \(0,t,T\); its genuine fifth
must have affine ratio on \(T\). The prior 360 roles cover
\(t\in\{r,s\}\); only \(t=R\setminus T\) is new. The
[shared replay](dirk14-six-proper-current-repeat-replay.py) option
`--fifth-only-fourth-seed` checks its 180 roles at each split prime:
four-hull and residual/short-hull products \(330;680,830\) and
\(22445;28802,83101\), respectively. This refund uses only the
actual indicated cuts, not the receiver's position.

**The saturated seeded bank.** The no-passive-\(a\) carrier uses
the first-two-raw proof of the unique-twelve zero-pool continuation,
and §18.57 covers no passive \(a\)-seed. Otherwise there are nine
strict passive proper sites and six seeded proper labels. Unless
three distinct pairs are nonaligned, a nonzero strict row killing
both seed and \(z\) on each fibre (and ignoring \(d\)) exists.
It kills the sixth. Its advance has scalar pools \(K/(XP_S)'\)
for a scalar \(K\), by the degree-five tests. If the \(b\le2\)
nonaligned labels form \(B\), use the genuine fifths
\(C^jP_B(C)z\), \(0\le j\le2-b\). Restore the dirty input in their
strict fits on \(0,S\); the first is nonzero since \(z\mathcal P_3\)
has rank four. A degree-six fit forces \(K=0\). Otherwise
the fits are \(p,Xp,\ldots\), with \(\deg p\le3+b\), and the
compensated sixth and actual contrasts give \(Jp=pq\) in degree
at most six, \(\deg q\le3-b\). Anchored \(p\ne0\) would be
monomial, impossible at a proper root if \(b>0\), or by the paid
\(\beta(C-a)z=0\) if \(b=0\). Hence \(K=0\). The three true
\(z,Cz,C^2z\) tests then separate all remaining pair sums, making
the annihilator invariant, contrary to full \(E_{11}^+\).

If one of the three pairs is at \(a\), clear its later \(z\)-read
causally, or keep the earlier zero read. Nonalignment leaves a
seeded sixth-clean old \(a\)-site \(c\). The affine \(\beta(C-a)\)
profile and the noninvariance guard give at least four \(D\)
supports and the \(a\)-support. Thus \(d,z\mathcal P_4\) have rank
six. Mask all three pairs in the actual sixth \(P_B(C)z\). Its
nonzero degree-six fit matches the **actual current** too, since
\(p(a)=0\), after restoring \(d\). Its primitive seventh is
independent of those six directions: otherwise all three pair
contrasts give \(Jp=0\) at the masked clocks, and the four double
roots including zero are impossible. Current cleanliness gives
\(Jp(a)=0\), so \(c\) is seventh-clean. In normalized seed
coordinates \(\ell=e_{12}^{\mathsf T}-e_c^{\mathsf T}\) has
\(\ell A\) annihilating the sixth. Degree-six scalar tests kill
all seven pools and \(z,Cz,C^2z\) kill all three pair sums.
Only opposite taps at the two clean \(a\)-sites remain, making
\(\ell\) an invariant seed-zero row, impossible.

**Earn the reflected crop.** There is one dirty third \(d\) at
clock \(u\), six passive seeded clocks, and three pairs on \(T\subset D\).
The strict sixth is injective; it makes \(Cd=ud\) and carries
\(z,Cz,C^2z\) globally as genuine fifths by their strict lifts.
Thus \(F_6^+=\mathbb R d+z\mathcal P_3\). The sixth and seventh
forward pures are all dead. Use the contragredient reflected
flags after the dead-coordinate changes, so a zero total
pool at clock \(x\) is \(\langle f,g\rangle_x=0\) with the
actual carried forward seed \(g\).

On the twelve-dimensional proper reverse zero-total space the
sixth kills \(d\) and its mixed \(z\)-pools have zero moments
through degree four (the fourth shift of \(z\) is genuine seventh).
If \(z\) sees at most four labels, the forward sixth is invariant.
With five labels, if \(z_u\) is a nonzero multiple of \(d\),
subtract it and reduce to four. Otherwise the five separate
\(z\)-tests and the \(d\)-test give an invariant six-dimensional
kernel containing the whole sixth-to-seventh reverse enlargement,
forbidden by §3. With six labels a proportional \(z_u\) again
reduces to five. Hence all six \(z_x\) occur and \(z_u,d\) are
independent. The mixed sixth cofactor \(\rho/P'_S\) is nonzero
for some true \(w\): otherwise the reverse sixth would equal
the invariant five-dimensional kernel of all seven local tests.
The genuine fifth pays the extra moment via \(C^5z\) of grade
eight, so the fifth and its advance are in the four-dimensional
zero-cofactor kernel in the sixth. Rank four would be invariant.
The receiver-free minimum of §18.17 therefore gives at least
five reverse cubic labels, the actual cyclic fourth/fifth
\(v\mathcal P_1,v\mathcal P_2\), and the sixth is
\(v\mathcal P_3+\mathbb R w\).

The actual two-raw ingress of §§18.23, 18.48 applies to this
cyclic bank: a first silent/repeated raw before the fifth seed
loses its earlier scalar and cyclic taps, and the short and
first-raw tests exclude any earlier active raw. The five
preceding seeds are active; the raw rows are physical 14 and
13, with no remote unit seed in the cut. At an unpaired clock
without a late raw the individual \(v,z_x\) and \(v,d\) tests
kill its dead reads (using independence at \(u\)); its total
pool kills the weighted read. Thus the actual two late slots
must be \(x,y\) for \(\{x,y\}=D\setminus T\), and the whole
\(a\)-fibre is reverse-cubic-silent.

If one late raw is silent, its strict passive \(z\)-read is
zero by the \(v,z_x\) test and nonzero weighted \(v\). The
§18.48 two fifth inputs \((Y-\nu)Y^j v\), \(j=0,1\), masking
the other raw, actually match the scalar fits through both.
Their compensated sixths vanish there; the \(d\)-test kills
any remaining dirty read at the silent fibre. Its zero mixed
\(z\)-pool forces both sixths into \(v\mathcal P_3\), the old
30-role pure veto. If both raws are silent, the first raw's
nonzero scalar cofactor on the six preceding seeds and its
zero \(Nv,N(Yv)\) give the monomial test of the unique-twelve
proof. The omitted weighted \(a\) is the first mismatch of
that monomial, with two incompatible actual diagonals.
Thus both actual raws at \(x,y\) are active.

**One crossed primitive.** Put \(r=1-a\). The true sixth
\(h=P_T(C)z\) has a strict fit \(p(C)g+\gamma d\) with
\(p\in XP_T\mathcal P_2\). There is no late \(a\), so
\(p(a)\ne0\) by the seeded old \(a\)-read (independence from
\(d\) if \(u=a\)). Its discrepancy
\(e=h-p(C)g-\gamma d\in E_6^+\) vanishes strictly and
reads \(-p(a)\) at the actual receiver. The true seventh
\(\phi=Ae+Jp(C)g\) is scalar on the strict crop and zero at
weighted \(a\), hence \(Jp(a)=\delta p(a)\).
The three contrast roots in a strict-vanishing sixth
force its \(z\)-multiplier proportional to \(P_T\), and
the seven seeded scalar nodes and dirty read then force
the remaining coefficients. Thus \(e\) generates the
strict \(E_6^+\) kernel. Its nonzero current read gives full
rank on physical 1–12, so by the seam the reflected crop
through both raws detects the true seventh.

Normalize \(v\) by its first seed-divided cube. Write \(H_t\)
for its seed-divided weighted read at forward \(t\in D\),
and \(b_t\) for that seed. Put \(Q=(Y-(1-x))(Y-(1-y))\),
and fit \(p_Q\) in degree five on zero and \(1-D\) from
the actual \(Q(1-t)H_t\). Then \(f=Q(Y)v-p_Q(Y)g_-\)
is a true reverse fifth input, zero through both raws.
Its commutator \((YN-NY-N^2)f\) is a true seventh, zero on
the detecting crop, and its actual diagonal gives
\(\delta^2 p_Q(r)=0\). The two advanced columns \(Ae,Nf\)
can intersect only at physical twelve. Their actual
diagonal product there is zero, while their scalar models
pair at grade \(7+6=13\). Consequently
\[
                    \int_0^1 Jp(s)Jp_Q(1-s)\,ds=0 .
\]
The actual \(\phi,v\mathcal P_3\) pairs give a single cofactor
on \(D\). A \(T\)-fibre has no late dead site, and \(\phi\)
is weighted-zero, so its zero-total \(v\)-pool gives
\(b_t H_t P'_D(t)Jp(t)=\lambda\), \(t\in T\).
Here \(\lambda\ne0\): otherwise \(Jp\) has four double
roots at zero and \(T\) in degree at most seven.

Scale \(\lambda=1\) and let \(J_t\) be the primitive
cardinal on \(T\) in \(J(XP_T\mathcal P_2)\), divided by
\(b_tP'_D(t)\). Put \(K_t=Q(1-t)J L_{1-t}^{\,0,1-D}\).
Then \(Jp=\sum J_t/H_t\), \(Jp_Q=\sum H_tK_t\).
The crossed integral, cleared by \(\prod H_t\), is the
homogeneous cubic
\[
 \sum_{i,j\in T}\left(\sum_{s\in S}b_sJ_i(s)K_j(1-s)\right)
                 H_j\prod_{\ell\ne i}H_\ell=0 .
\]
The sum is true degree-13 quadrature; the endpoints contribute
zero. Additionally \(\delta=0\) gives \(\sum J_t(a)/H_t=0\);
\(\delta\ne0\) gives \(\sum K_t(r)H_t=0\). Use the old **full**
monic first-four profile of §18.24, with no additional removed
factor. If the fifth seed is outside \(1-T\), the diagonal
norm already excludes it. Otherwise the corresponding diagonal
equation determines its projective value: for zero diagonal
multiply the known \(H_i\) by \(c=\sum_{i\ne j}J_i(a)/H_i\)
and use \(-J_j(a)\) for the unknown; for nonzero diagonal multiply
by \(K_j(r)\) and use \(-\sum_{i\ne j}K_i(r)H_i\). The displayed
coefficients are nonzero; no unknown cube is inverted.
The resulting crossed cubic is a unit in the same quotient.

In the [shared runner](dirk14-six-proper-current-repeat-replay.py),
`--physical-twelve-one-active-crossed-primitives` uses the
existing first-four solver. At \(100931\) the map/weight/diagonal
guards are \([56823,40558,92269,23550]\), the inherited profile
guards are \([79110,79110,38942,79110,79110]\) and
\([4609,20377,33433,1,1,99990]\), and the direct/projected
norms have counts \([2880,4320,2880,4320]\) and products
\([68018,96856,4098,49442]\) (zero then nonzero diagonal,
each with fifth outside then inside \(1-T\)). The monic
finite-free lift of §13 proves the exclusion. All older replay
modes retain their exact outputs.

The one-active case is now exhausted; the initial census covers
every physical-twelve configuration in this exact §18 mask.
Thus the first proper weighted row is at least thirteen here,
not for arbitrary real width-twenty tableaux.

### Six global forward cubic labels are impossible in the exact §18 mask

#### Both-six positional unification: five actual weighted reads suffice

**Scope.** Real ordinary width-twenty DIRK14 in the exact §18 mask: twelve zero weights, all at the six shared **proper** Lobatto labels, live literal origin, no dead copy at either endpoint. Both actual global cubics have six proper labels. First proper weighted row at physical \(i_a=12,13\), or \(14\). These positions are impossible. This proof uses the position-free uniform companion and the single released physical-twelve both-six unequal selector, with no new arithmetic or raw-index premise.

For at most one nonzero forward cube value per label, use the exact position-free uniform argument in the [existing physical-twelve both-six section](#physical-twelve-repeated-both-six), rather than a positional transfer. Otherwise a genuine unequal nonzero pair gives the global both-six unequal bank of §§18.24/45: each of the six dead fibres doubles with two unequal nonzero forward cubes, and the true reverse \(F_6^-=v\mathcal P_3+\mathbb R z,\ F_7^-=v\mathcal P_4+z\mathcal P_1\), \(z=v\odot d\), with \(z\) zero on every weighted site. All proper reverse cubic reads are nonzero.

There are exactly \(14-i_a\) late dead stages: after \(a\) are five proper weights, the literal weighted terminal, and those dead sites. In reverse there are consequently five proper measured seeds besides the literal zero before the actual weighted \(a\), and zero, one, or two seed-zero rows. Every such real row has a clock in the **admissible proper** reflected set \(S^-=1-S\), since its actual seed is its original weight and by the exact mask no endpoint can be dead. The remote unit seed is the literal forward origin at the end of reverse order, absent throughout the cut. The already paid §18.23 two-raw ingress (including its after-two tied or distinct comparison) puts all five measured seeds before any actual intervening raw. With no intervening raw the five are simply the five contiguous proper seeds. All are active.

Take **any two distinct proper numerical roots** \(\tau,\sigma\in S^-\) covering the set of actual preceding raw clocks. There are at most two; if there are fewer distinct raw clocks, choose the unused root(s) arbitrarily from \(S^-\). In particular both actual raws may be at one clock; additional roots impose no actual stage or read. Put \(Q=(Y-\tau)(Y-\sigma)\), let \(p\) be the degree-five fit of \(Qh\) on the five actual proper seeds and zero at literal zero with the old normalized cube profile \(h\), and let \(e=Q(Y)v/c-p(Y)g_-\) as in the released proof. This true \(E_5^-\) input vanishes on **every actual row** strictly before the weighted \(a\), by the seed fit and those factors at real raw rows.

The genuine seventh \((YN-NY-N^2)e\) vanishes on the five actual weighted seeds. Its cyclic coefficient of degree at most four is therefore zero there (the cubic reads are nonzero and \(z\) has weighted zero), and so identically. Thus this commutator is in \(z\mathcal P_1\), and its actual current weighted read is zero whether or not raw reads detect it. By triangularity this current read is exactly \(-\delta^2 e_a\). At nonzero \(\delta\) we get \(e_a=0\), with the same respective mask necessities \(p(r)=0\) when \(Q(r)=0\) and \(Q(r)Jp(r)-p(r)P_3(r)=0\) otherwise, \(r=1-a\). At zero \(\delta\) actual current matching of the sixth compensated primitive and the original true \(\beta_a\zeta=0\) instead give the same \(KJp(r)+\omega_a P_3(r)/(b_aP'_S(a))=0\) used in that release. The full old \(a\)-tap sum used there is \(\omega_a\) precisely because \(\delta=0\). None of these steps uses an inverse actual raw tap, distinct physical raws, a prior \(a\)-copy, or nonzero \(M\).

The selected numerical pair is always included in the old fifteen unordered pairs for each of the actual 720 chronological seed tuples: the two roots are distinct and proper, irrespective of whether either coincides with the unused seeded \(r\). The genuine removed monomial model is still impossible, including with **zero** actual preceding raw: after the same paid first-five recovery, \(u=H(Y)g_--v/c\) satisfies the two global cyclic diagonal equations, and \(u\ne0\) at any actual dead with nonzero \(v\) (there are twelve). This \(u\) vanishes at literal reflected zero and there is no other numerical zero stage. Its single diagonal at its first nonzero row gives the same contradiction. The existing p100931 [3600,7200,3600,7200]/[17216,70690,80096,71384] unit products exclude all masked/unmasked and zero/nonzero diagonal roles with no additional selector. The historical unique/same-clock proof stays valid; no broader dead-endpoint or fewer-cubic-label scope follows.

#### Six forward and five reflected cubic labels: first-raw and no-raw exact comparison

**Scope.** Exact real ordinary width-twenty DIRK14 §18 mask: twelve dead stages on the six proper Lobatto clocks, live literal origin, both endpoint clocks without dead copies. The actual forward cubic has all six global proper labels and the actual reverse cubic exactly five. No receiver, diagonal, pool, repeat or level-uniformity assumption is needed. In particular this excludes exactly this reverse-five branch at first proper physical thirteen or fourteen. Other reverse support counts are separate.

##### Actual earliest raw and distinct proper seeds

By §§18.13/17, with forward support six, the reverse fifth rank is at most three, hence \(F_4^-=v\mathcal P_1(Y),\ F_5^-=v\mathcal P_2(Y)\) by the genuine clock powers and strict growth. Section 18.17 also gives \(F_6^-=v\mathcal P_3+\mathbb Rw\) with \(\langle w,d_x\rangle=\rho/P'_S(x)\), \(\rho\ne0\), using the real proper zero-total cut and the actual three-silent compensation if the cofactor vanished. Write \(N=A^{\mathsf T}\) in reverse, \(g_-=b\). There are six actual proper seeded stages, with distinct nonzero clocks, and literal seeded zero first. The remote unit seed is literal forward origin, last in reverse; it is absent from every probe below.

Before the **first actual raw**, any first \(v\)-silent seeded proper read among the first five is genuinely fifth-clean. The §18.44 anchored short hull, three-predecessor 840 check, and four-predecessor 720/64359 check apply to just these actual proper seeded inputs and the cyclic word bank. Thus every earlier proper seed among the first five is active. A first raw after at most four proper seeds cannot itself be silent: genuine scalar moments through input degree four kill all its taps to those seeded sites and literal zero, giving a zero actual word row. The active first-raw gates of §18.23 with zero, one, three, or four proper predecessors now apply unchanged.

For exactly two prior seeded proper clocks \(u,s\), the §18.23 after-two test only needs that all *active* raws before the third proper seed have the first raw clock \(\tau\). Each such raw has the same genuine affine \(\Delta^-(Y^3)/v=u+s\) by its scalar positive moments on just \(u,s\). Two distinct active raw clocks would make this affine ratio constant, in conflict with its first-seed value \(3u/2\) and the guarded \(s\ne u/2\). Silent interspersed raws contribute zero to \((Y-\tau)v\) without any transformation. The genuine degree-four hull on zero, the first two seeds and the next third seed has zero input through that third seed (all earlier raws have zero seed); its checked nonzero primitive makes that seed active. Thus the original tied and distinct after-two tests, including the actual masked comparison through the third seed, apply even with several later raws. This proves first raw after at least five proper seeds, without a bound on their number or a word-flag shear.

The first five seeds have set \(I\), all active; by the exact five-label hypothesis the remaining proper seeded clock \(r\) is omitted by \(v\). There are only two situations. The first raw immediately follows the five proper seeds, before \(r\); or the first raw follows all six proper seeds, so the actual seeded \(r\) is immediately after the five with **no interposed raw**. The latter puts the first proper forward receiver at physical fourteen. At physical thirteen the former must hold. If the first raw of the former situation is silent, the six earlier seeds \(0,I\) have one nonzero scalar tap cofactor by the actual degree-zero through four moments. Otherwise a zero word row results. Its true \(Nv,N(Yv)\) reads remove the two leading degrees of the seed-divided fit \(h\), making it anchored cubic. On the five proper seeds \(Nv-\Delta^-h\) has ratios \(Jh/h\) affine, so \(Jh=(\alpha+\gamma Y)h\) identically, forcing a nonzero monomial. The unmasked true fourth/fifth on their five matching seeds then give the actual globally incompatible diagonal relations described next, since \(v(r)=0\) and the seed there is nonzero. Thus this sole first raw is active, irrespective of future raw status.

##### One calibrated profile and the paid terminal comparisons

Normalize \(v/c\) by the nonzero first seed-divided cube, set its actual seed-divided values \(h_i\), and let \(H=h_{y_5}\ne0\) at the fifth seed \(y_5\). Use the same monic degree-twelve first-four quotient as §§18.23/24, and the §18.44 dense actual fifth determinant \(s(H)\) of degree at most two. Section 18.50's exact rising-order monomial deflation applies to this first-four quotient. At a removed parameter the uniquely recovered **first four** ordinary seed-divided cubes already match the same anchored monomial \(h(Y)\) of degree \(m=1,2,3\). In fact this is enough: the true \(N(v/c)-\Delta^-h\in F_4^-\) and \(N(Yv/c)-\Delta^-(Yh)\in F_5^-\) have their \(J\)-ratios on those four matching sites, hence globally the exact ratios \(Y/(m+1)\) and \(Y^2/(m+2)\), respectively. Thus \(u=h(Y)g_- -v/c\) satisfies \(Nu=Yu/(m+1)\), \(N(Yu)=Y^2u/(m+2)\) globally. The actual \(r\)-seed makes \(u\ne0\) there, and \(u\) vanishes at literal zero, so its first nonzero actual diagonal would equal both different ratios. This also proves the monomial veto in the preceding silent-raw cut. No recovery or division of the free fifth cube at a removed parameter is used.

For \(Q\in\mathcal P_2\), put \(p_Q\) for the true fit of \(Qh\) on \(I\) and zero at literal zero. Then \(U_Q=N(Qv/c)-\Delta^-p_Q\in F_6^-\). At the five actual weighted seeds its seed-divided reads are \(Jp_Q\), by matching all inputs through each. Write \(L_Q\) for **\(H\) times** the degree-four coefficient of the interpolation of their ratios \(Jp_Q(i)/h_i\) on \(I\). This is a degree-at-most-two polynomial in the free fifth cube (does not divide \(H\)): each of the first four terms has factor \(H/h_i\), the fifth has factor one. By the true cyclic cubic part of \(F_6^-\), \(L_Q\) is a common fixed scalar times the \(w\)-coefficient of \(U_Q\).

* **First raw after five proper seeds.** Use the sole actual first raw \(\tau\in I\) and the two masks \(Q_j=(Y-\tau)Y^j,\ j=0,1\). Each \(U_{Q_j}\) is zero there, since the masked input matches on the whole actual cut through the raw. Thus \(Jp_{Q_j}(\tau)/h_\tau\) at its earlier measured mate is the common raw/weighted \(w/v\) ratio difference times the \(w\)-coefficient, with the appropriate common normalization. It follows that the determinant of the two rows \((Jp_{Q_j}(\tau))_j,(L_{Q_j})_j\) is zero. Its degree in \(H\) is at most three. Neither the ratio difference nor a sixth coefficient is divided, and no second raw or retap is invoked.
* **Six proper seeds before first raw.** Here \(r\) is the actual next weighted read with \(v(r)=0\). Use the three \(Q_j=Y^j,\ j=0,1,2\). At \(r\) the actual seed-divided \(U_{Q_j}\) is \((Jp_{Q_j})(r)-\delta p_{Q_j}(r)\), with the actual diagonal and no earlier raw mismatches. These three reads and the row \(L\) are proportional to the same three \(w\)-coefficients. Therefore the determinant of the three rows \(L,\ ((Jp_{Q_j})(r))_j,\ (p_{Q_j}(r))_j\) is zero, eliminating \(\delta\) by a row subtraction only. Its degree in \(H\) is at most four. No raw read is used in this observation space.

Both polynomials are evaluated against the actual dense fifth \(s(H)\) by the padded \((2,3)\), \((2,4)\) Sylvesters (which preserve necessity at all finite common roots). Check their units in the preceding monic degree-six quotient. The companion uses the old shared sampler at b404fe0 and computes the common three fit profiles only once per role; the first-raw columns are their exact masked differences. At split \(100931\), the inherited 720 guard arrays are \([79110,79110,38942,79110,79110]\), \([4609,20377,33433,1,1,99990]\), and the old exact-deflation products are \(13439,37925\). The respective \([3600,720]\) first-raw and weighted-only norm products are \([28671,41868]\). All follow the same exact §13 split lifts as the accepted degree-twelve prefix, with no new deflation or degree argument taken from finite field alone.

Replay the reverse-five case with `python -B dirk14-six-proper-current-repeat-replay.py --six-proper-reverse-five-ingress`. Together with the minimum of five reverse labels when the forward support has six (§18.13), the two results cap the forward cubic support at five in this mask. They do not exclude arbitrary real width-twenty tableaux.
