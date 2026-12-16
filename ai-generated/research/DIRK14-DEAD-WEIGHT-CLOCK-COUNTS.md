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
