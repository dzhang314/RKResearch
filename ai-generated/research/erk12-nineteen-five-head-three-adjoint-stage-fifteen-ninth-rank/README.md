# A rank-seventeen ninth room removes the earlier and same-clock redundancies

**Result.** In protected real strict width-nineteen ordinary
rooted ERK12 with the original aligned full-spread \((5,7)\)
flags, genuine \((\dim L_4,\dim L_5)=(4,5)\), \(r=5,q=3\),
\(d=Ac-c^2/2\in U\), and actual \(\dim E_8=16\), the fourth
positive fixed failure is at physical15. Suppose further
that \(\dim E_9=17\). The fifth failure must then be at
physical16, and redundant stages 17 and 18 must have
different numerical clocks. Moreover the physical stage17
is individually scored and has \(A_{17,16}\ne0\).
This excludes the fifth-at-17 branch and the same-clock
fifth-at-16 branch. In particular no hypothesis that
the original late relations are literal, or that the ordinary
weights are nonnegative, is used. Actual \(\dim E_9=18\) and
the different-clock scored case stated above remain open.

Use actual rooted grades, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\).
The aligned full spread here means \(bA=bY\),
\((bA)_{18}\ne0\), \(f_5=5,\ f_6=7,\ F_6=F_5+CF_5\).
The actual pure core is \(U=\langle d,u\rangle\);
\(K\subset W=\operatorname{Ann}(E_6)\) is the invariant
dual core. Let \(\mathcal G\) be the invariant local pure
feature carrier and \(\mathcal H=K^\perp\) the full local
sixth-grade feature carrier as in the
[neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md).
In particular \(BF_6\subset K,\ B\mathcal G\subset K,\)
\(W=K+sP_2(C)\), \(L_4=K+sP_1(C)\),
and \(\operatorname{Ann}(E_8)=K+\mathbb R s\).
The third genuine clock spread of \(E_6\) is \(\mathcal H\)
at \(q=3\) by head polynomial comparison. Hence
\(E_9=\mathcal H\) whenever its actual rank is seventeen.

By the
[original chronology](../erk12-nineteen-five-head-solitary-failure-chronology/README.md#2-exact-late-index-consequences-for-the-solitary-case)
and the
[stage-sixteen exit](../erk12-nineteen-five-head-three-adjoint-stage-sixteen-exit/README.md),
the first fourteen actual local feature restrictions have
full rank, fourth failure is at 15, and the fifth is at
16 or 17. The other of those two rows and original 18
are redundant, and actual19 is the literal unit failure.
Write \(j\in\{16,17\}\) for the redundant row besides 18.
For \(i=4,5\) write \(a_i\) for the numerical clock at
the corresponding physical failure. Let \(z_i\) be the
actual \(\mathcal H\) column on that clock with constant
coefficient one modulo \(\mathcal G^{a_i}\), cleared on
the preceding same-clock prefix. Its support begins at
the actual failure and its value there is nonzero.
The [reflected material](../erk12-nineteen-neutral-reverse-failure-detector/README.md)
gives \(s z_i\ne0\); no assertion of ordinary scoring at
its first failure is needed for this fact.

## 1. The redundant sixteenth row becomes stationary

Suppose \(j=16\), so the fifth failure is at physical17.
The kernel of the actual \(\mathcal H\) restriction to
the first fifteen rows is spanned by \(z_5,e_{19}\):
these independent columns vanish on that prefix, whose
\(\mathcal H\) rank is fifteen. The true \(E_8\) kernel
there is just the unit line, since \(s z_5\ne0,\ se_{19}=0\).
Its projected rank is therefore \(16-1=15\), i.e. the
actual \(E_8\) is onto the first fifteen coordinates.

The redundancy at 16 supplies
\(r_{16}=e_{16}^{\mathsf T}-\sum_{i<16}\alpha_i e_i^{\mathsf T}\)
in \(K\), with earlier reads from its own numerical
clock, and \(\sum_i\alpha_i=1\).
Since \(K\) annihilates \(E_9\) and \(AE_8\subset E_9\)
is genuine, \(r_{16}A\) annihilates \(E_8\).
That row is supported only on the first fifteen,
by actual strictness, so the just-proved surjection
forces \(r_{16}A=0\).

Use the [local block classification](../erk12-nineteen-five-head-three-adjoint-stage-sixteen-exit/README.md#2-the-only-nonconstant-local-blocks),
which depends on the true eighth rank and the solitary
first-five geometry, not on the position of the fourth
failure. If \(r_{16}\) is a repeated-feature contrast,
its zero product with \(A\) gives literal equal padded
rows. Otherwise it is the unique earlier-prefix
relation on a nonconstant block with numerical features
\(1,m\), where \(m=A(CAd)\). There are exactly three
distinct \(m\) amplitudes through the redundant row 16:
the prefix through physical15 had no redundancy and
the prefix through16 has just one.
This is the stationary affine triple of the
[proved surgery](../erk12-nineteen-five-head-three-adjoint-stage-sixteen-exit/README.md#3-the-stationary-relation-can-be-removed-without-losing-order).
Its proof uses a strict prefix through the last triple
member; its length here is sixteen rather than fifteen.
The only later potential member is still 18: the
different-amplitude triple already fails its own
constant match by 16, so its fixed clock cannot be
the fifth failure at 17, or the literal unit.
On this block the true \(E_4\) reads are common,
true \(E_5,E_6\) affine in \(m\), and its original mass
and moments in (2) of that proof are unchanged.
Thus the same raw-latest or scored-latest surgery applies
with all actual hypotheses in place, giving a literal
duplicate in an order-twelve tableau. Its deletion
contradicts the real width-eighteen exclusion.

## 2. The same-clock seventeenth redundancy can be made raw

Now let \(j=17\) and \(c_{17}=c_{18}\). The local
carrier restriction to the first sixteen is full rank,
while through seventeen it has one dependence.
Any originally raw 17 already deletes by the
[one-refund window](../erk-late-raw-affine-two-advance-pruning/README.md#2-original-aligned-order-twelve-consequence):
its actual earlier proxy annihilates \(E_9=\mathcal H\),
and \(bA=bY\) kills its weighted outgoing column.
Thus consider \(b_{17}\ne0\).

First suppose physical17 has a same-clock earlier peer
\(i\) with identical actual \(E_9\) reads. Put
\(r=e_{17}^{\mathsf T}-e_i^{\mathsf T}\). The lower
operator
\[
                  S=I+\alpha e_{18}r,\qquad
                        \alpha=b_{17}/b_{18}
\]
is invertible and fixes the constant. Its inverse has
the minus sign because \(r e_{18}=0\). Since \(i,17,18\)
have the same numerical clock, \(S\) commutes with \(C\).
The strict conjugate \(A'=SAS^{-1}\), \(b'=bS^{-1}\)
retains alignment and gives \(b'_{17}=0\).
Stage18 need not be an equal-feature peer of \(i,17\).

For the true grade-through-eleven product rule, the
only changed \(S\) coordinate is at 18. On two factors
of grade at most nine, \(r\) kills each factor and
their product because their separate reads at \(i,17\)
agree. If a factor has grade ten, the other factor
has grade at most one. A grade-one factor is the actual
clock, identical at \(i,17,18\), so
\(r(Cx)=c_{18}r x\) and multiplication by that factor
commutes with the new row. A grade-zero factor is
the constant; it also covers the grade-eleven limit.
These exhaust every product split. Unary extension
always commutes by conjugation. Consequently every
actual rooted profile through grade eleven is exactly
transported by \(S\), preserving the elementary weights
with \(b'S=b\). The earlier \(i,17\) reads are
unchanged by \(S\), so they still agree through \(E_9\).
The new raw stage17 can now be deleted using the
one-refund window and the transported alignment.

It remains to earn this situation if the seventeenth
relation is not a repeated-feature contrast. The
same local block proof as above gives three distinct
\(m\)-amplitudes on actual \(i<k<17\) and 17, with
the common \(E_4\) reads and \(E_5,E_6\) trace
\(\langle1,m\rangle\). This block is at a fixed
nonunit clock with original pool \(\omega\ne0\);
its actual first and second \(m\) moments are zero,
as proved by \(B\mathcal G\subset K\) in the local
block proof. Its only possible other physical member
is 18. If 18 is in this block, it is scored by
protection and the
[exact quadratic pooling at the latest score](../erk12-nineteen-five-head-three-adjoint-stage-sixteen-exit/README.md#3-the-stationary-relation-can-be-removed-without-losing-order)
puts the whole mass there and makes 17 raw.
This pooling proof does not use stationarity:
it uses exactly mean and second moment zero,
common through-four, and affine fifth and sixth
profiles, to transport every rooted tree through
grade eleven. Since only row18 is altered in the
transport, the original earlier-proxy relation
at 17 still kills the new \(E_9\). The one-refund
deletion applies.

If 18 is on the same clock but in a different block,
pool the three actual amplitudes at the scored 17
using the same quadratic proof. It preserves exact
rooted profiles through grade eleven and alignment,
moves all block weight to 17, makes both \(i,k\) raw,
and gives the 17 profile equal to evaluation at
\(m=0\) on the block's actual affine feature space.
Crucially *every* \(E_9\) profile on the original
block was affine in \(m\), since \(E_9=\mathcal H\).
Therefore the pooled grade-nine readings really are
the evaluation at zero, not just their fifth and
sixth truncations. The earlier \(i,k\) retained
their old amplitude parameters.

If \(m_i=0\), it is already the desired literal
\(E_9\) peer. Otherwise use the
[order-through-\(2k+4\) refunded raw shear](../erk-lagged-zero-score-same-clock-shear/README.md)
on raw physical \(k\) with earlier \(i\), putting
\(\beta=-m_i/(m_k-m_i)\ne0\) on the old \(k\) read
and \(1-\beta\) on the old \(i\) read.
The actual common grade is four and the weighted
outgoing column is zero by transported alignment,
so the operation preserves order twelve and
transports all genuine vectors exactly through
grade nine. Its new physical \(k\) evaluates the
same affine reads at zero, while read 17 is unchanged
in that exact transport. Thus physical \(k\) and
physical17 are now literal \(E_9\) feature peers.
None of the earlier transformations altered the
ordinary coefficient at 18, and the numerical
clocks remain unchanged. The preceding \(S\)-shear
(and then the one-refund deletion) now applies.
This closes the same-clock case regardless of
the location of 18 within the genuine local blocks.

## 3. The last tap in the remaining case is nonzero

For the remaining \(j=17\), consider its actual
earlier-proxy row \(r_{17}\in K\), normalized at 17.
As \(E_9=\mathcal H\), \(r_{17}A\) kills \(E_8\),
so has the form \(k_1+\mu s\) in the actual
annihilator, and is supported on the first sixteen.
Its read on \(z_5\), whose first supported row is
the fifth failure at 16, is exactly
\(A_{17,16}(z_5)_{16}\).
If that tap were zero, \(s z_5\ne0\) would force
\(\mu=0\). No nonzero \(K\) row is supported on
the first sixteen, whose \(\mathcal H\) rank is
sixteen. Thus \(r_{17}A=0\), and the same stationary
pair/triple argument in §1 applies, now with the
latest redundant row at 17 and only physical18 a
possible later member. This would again give an
actual order-preserving duplicate deletion, a
contradiction. Hence \(A_{17,16}\ne0\).

All shortened tableaux are ruled out by the
[actual real width-eighteen floor](../erk12-eighteen-real-coverage-join/PROOF.md).
This packet is written rooted and rank algebra, with
no new scalar arithmetic or native theorem. It does
not cover actual eighth rank seventeen or ninth rank
eighteen and does not change the unrestricted real
**19–21** interval.
