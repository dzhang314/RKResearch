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
