# Four zeros, stable rank three, actual nonalignment

**Result.** No strict real width-eighteen ordinary order-twelve ERK
tableau with exactly four zero output weights can have the remaining
[stable four-zero chart](../erk12-eighteen-four-zero-stable-first/README.md):
\(f_5=5,f_6=6\), invariant forward raw rank \(k=3\), a nonzero
actual first residual \(\ell=bA-b(I-C)\), and noninvariant \(L_2\).
The three genuine raw masks here are literal independent axes
and \(c_{18}\ne1\). The fourth original zero weight is retained;
it may be the physical origin. This covers both cyclic and
eigenrow \(\ell\), and completes the exactly-four-zero dispatch
with the other four-zero packets.

Grades are rooted sizes minus one. Put \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\).
Use \(K=F_5\cap G=F_6\cap G\), spanned by the three literal pure
raw axes. The actual bands and degree-four deduction in the
[stable-four proof](../erk12-eighteen-four-zero-stable-first/README.md#1-actual-nonalignment-with-k2-and-the-invariant-two-room-with-k3)
give
\[
 \begin{gathered}
 F_4=K+\mathbb Rw,\quad F_5=K+wP_1,\quad F_6=K+wP_2,\\
 E_j=P_j(c)+K+wP_{j-4}(c),\quad
 \operatorname{Ann}(E_j)=L_{11-j}\quad(6\le j\le9).
 \end{gathered}
\]
In particular \(E_9=E_6+CE_6+C^2E_6+C^3E_6\).
Here \(P_j\) denotes scalar polynomials of degree at most \(j\).
Gauge \(w\) zero on the three mask axes only.
The actual tight band and \(w^2\in E_8\) ensure at most two
different \(w\)-amplitudes at any one clock outside these
masks (include the fourth raw stage in this statement).
Indeed the square lies in the local span of \(1,w\)
there. All degree-four deductions use the original
three-mask rank-one primitive proof on **off-mask** rows;
no raw tap at the fourth row is omitted.

## 1. A pivot with one additional zero weight

We use the unnormalized reverse operator \(N\), a strict transpose
in reverse physical order, in two settings below. Use \(d\) for
its nonzero residual column and \(v\) for its ordinary weight
column. Its exact paid scalar rows are
\[
 N(vy^j)=vy^{j+1}/(j+1)+dP_j(y),\qquad
 N(dy^i)=dL_{i+1}(y),\qquad P_0=1 ,
\]
with the individual polynomials bounded by their subscripts.
The cyclic setting uses \(j\le4,\ i\le3\); the eigenrow compression
uses only \(j\le3,\ i\le2\) and has no weaker degree bounds.
The first reverse row has \(y=t\ne0\), nonzero \(v\) and
\(d=-vt\). All queried clocks in a putative distinct
suffix have nonzero \(d\). The paid first moment is
\(dY\mathbf1=0\), with the true transported constant
after a quotient. The ordinary \(vY^j\) moments on
that column likewise remain exact.

The proofs of the first and second pivots in the
[three-zero cyclic calculation](../erk12-eighteen-three-zero-f6six-nonaligned-cyclic/README.md#1-four-actual-pivot-advances-are-nonzero)
use no inverse on any \(v\) except the nonzero first one.
In the first null-pivot case strictness kills the first tap
and forces the second active read to be \(-vy\), hence
living and at a nonzero clock. In the second null-pivot case
the one-donor determinant divides by \(d\) only. Their
global strict propagation uses the true transported moment.
Thus the affine and quadratic leading coefficients remain
nonzero. The original third pivot also applies when the first
two donors are living: its interpolation divides by their
two weights only, and the subsequent determinant and strict
propagation require only active \(d\) on queried rows.

Here is the additional third-pivot test when the second donor
is raw at \(a\ne t\). A null third pivot makes the first four
queried rows see only donors \(t,a\) on the tested columns:
their marked input vanishes at those two donors and is nonzero
at the third active donor, so its sole additional tap to the
fourth vanishes. For \(j=1,2\) the only ordinary weight donor
is \(t\), giving
\[
 d(P_j-t^j)=vy\bigl(t^j-y^j/(j+1)\bigr)
\]
on those four rows. Eliminate \(vy/d\). The resulting cubic
vanishes at four distinct clocks, so it is identically zero.
At \(Y=2t\) the second scalar factor is \(-t^2/3\ne0\), so
\(P_1(2t)=t\). Since \(P_1(t)=t/2\), this gives \(P_1=Y/2\).
The raw second row then gives \(a=2t\). On all other queried
rows \(vy=-d\); in particular the third and fourth have no
tap from first donor \(t\), since \(Nv=vy+d=0\) there.
They see only the second donor on the \(d\)-columns, so
\(L_2-aL_1\) vanishes at both clocks and also at \(t\); it is
identically zero. But at the second row
\(L_1(a)=-t\ne0\) and \(L_2(a)=tL_1(a)\), contradiction.
This proves the nonzero cubic coefficient including a raw
second donor.

In the cyclic branch only, the fourth pivot may need to
handle one raw at \(a\) among its first three donors
(the first donor is living). Name the two living donor clocks
\(t,u\). A null fourth pivot makes the first five queried
rows see only these three donors. Interpolate \(d(y-a)\) and
\(dy(y-a)\) there by \(vQ_0,vQ_1\), respectively, with
\(Q_i\in P_1\): on the two living donors use their actual
weight ratios, and on the raw donor both readings are zero.
Set
\[
 A_i=(JQ_i)/Y,\quad
 V_i=L_{i+2}-aL_{i+1}-[Y^0]Q_i P_0-[Y^1]Q_i P_1,
 \qquad i=0,1 .
\]
Here \(J\) is primitive from zero. The next true identities
on the five queried rows are \(dV_i=vy A_i\). The determinant
\(A_0 V_1-A_1 V_0\) vanishes at five distinct clocks and has
degree at most four. Its fourth coefficient is
\([Y^1]Q_0[Y^3]L_3/2\), so \(Q_0\) is constant, with value
\(\kappa=-t(t-a)\ne0\) read on donor \(t\).
Consequently \(vy/d=V_0/\kappa\) at all five queried clocks.
Now \(v(Y-t)(Y-u)\) vanishes at the three donors, hence its
true advance is zero on those five rows. Its paid scalar
identity, divided by \(d\), therefore gives the five roots of
\[
 \frac{V_0}{\kappa}\,
       \frac{J[(Y-t)(Y-u)]}{Y}
       +P_2-(t+u)P_1+tu P_0 .
\]
Its fourth coefficient is \([Y^2]L_2/(3\kappa)\ne0\).
This is impossible. If all three donors are living, the
published three-donor interpolation applies; all subsequent
target evaluations again divide only by \(d\).
Thus all needed pivot leading coefficients are nonzero
with up to one raw donor in the cyclic case and up to two
raw targets in the compressed case.

## 2. Original support and the common final forward cut

Write \(W=\operatorname{Ann}(E_6)\). In the cyclic case
\(W=\ell P_4(C)\) with at least six \(\ell\)-active
labels, and it has no nonzero localized row. In the
eigenrow case its only localized direction is \(\ell\),
which contains physical terminal. Indeed any localized
row of \(W\) kills all three \(C\)-marks of \(E_6\) and
therefore belongs to \(L_2\). A second localized row
independent of the eigenrow would make \(L_2\) invariant.

Let \(N_h\) be the number of distinct original living
nonzero-\(w\) labels. The living head rank gives \(N_h\ge3\).
The actual \(w,Cw\in F_5\) pay the ordinary first moments
through degree seven and square moments through degree
three, as in the
[aligned raw-core proof](../erk12-eighteen-four-zero-aligned-raw-tail/README.md#1-living-support-without-a-distinct-clock-hypothesis).
If \(N_h\le4\), each localized \(Bw\) belongs to \(W\)
by vanishing of both pools. At most one of these labels
can support a localized row in either case. This is
impossible, giving \(N_h\ge5\). A nonzero original living
pure in \(F_6\) needs at least three active living labels.

In the two cases below we construct a true original late
marker \(T\in E_6\) with nonzero living projection only at
clock one. It cannot be pure by the last bound. Thus its
model normalizes to \(XD\), by the original origin anchor
and the five ordinary \(Y P_4\) moments, as in the aligned
proof. It gives
\[
                      XD(c)=T+g+wQ(c),\qquad g\in K,\ \deg Q\le2,
 \qquad D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
The original cut before \(T\) has six retained suffix
rows in the cyclic case. In the eigenrow case it has
five retained suffix rows plus the removed original
terminal (later than every retained representative).
All other removals in either case are true literal
mask axes in \(K\). If \(m\) such removals lie after the
original cut, there are \(12-m\) original earlier
rows and the rank of \(K\) on them is at most \(3-m\).
The earlier fibres have no localized annihilator
(the possible eigenrow includes original terminal).
Their same-clock quotient detectors give at least
\((12-m)-(3-m)-1=8\) effective nonorigin reveals.
These are **original** physical primal tests before
the first support of \(T\).

The final [delayed fixed comparison](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks)
excludes nonzero \(Q\). If \(Q=0\), the
[length-two delayed zero-numerator proof](../erk12-eighteen-four-zero-aligned-raw-tail/README.md#4-zero-numerator)
only uses the rank-one raw quotient, actual early relation
above and eight early effective reveals. In particular it
first forces five genuine mixed openings even if a later
model constant detector had been missing. Its two required
nonzero foreign marks at \(1,7/12\) cannot be paid by
\(\dim(G/K)=1\). No advance assumption for the late marker
is made, and no weighted reverse is used as ordinary order.

## 3. Cyclic residual: the six-site physical tail

Here \(L_j=\ell P_{j-1}\) through \(j=5\), with the exact
paid scalar and pure rows of §1 with \(d=\ell,v=b\).
At any current width \(s\), look at the last six slots.
Remove only the subspace spanned by true literal pure
raw axes of \(K\) in this suffix. It is \(C\)-invariant.
Its true \(A\)-advance is in grade-six \(F_6\),
has at most five possibly nonzero successor reads,
and its genuine \(bP_5\) moments kill the living pools
separately. Then at most two living labels can have
nonzero pure reads, contradicting \(N_h\ge5\) and the
degree of the living head unless there are none.
The remaining pure part is in the same late mask
subspace by strictness. This is an invariant kernel.
Drop those raw axes by a strict coordinate quotient.
Repeat on the new suffix; only three actual axes may
be removed. As with the
[paid raw quotient](../erk12-eighteen-paid-h-tail/README.md#3-what-exactly-passes-to-a-late-same-clock-quotient),
all \(A,C,b\) and residual word tests, actual transported
grades and constant descend, and \(W\) remains exactly
the projected \(E_6\) annihilator. This quotient is
paid linear data, not a tableau order claim.

At most one raw now occurs in the six-site suffix, the
unmatched ghost. If there, its \(\ell\)-read is nonzero:
otherwise its literal axis is grade six, origin-zero,
and its ordinary b-moments are zero, making it a
literal \(F_6\) raw axis contrary to its definition.
The original origin could not occur in this suffix.
The scalar form \(\lambda=Bw=\ell R\), \(R\in P_4\),
pays distinct \(b/\ell\) ratios for any two active
same-clock living peers, because their \(1,w\) features
are distinct. This follows from no localized row of
\(W\) and the actual \(K\) being raw. A raw-active
peer has zero \(b/\ell\), different from a living one.

A silent living row at a nonendpoint has literal axis
in true projected \(E_6\) with nonzero fourth and fifth
ordinary taps. An active repeated nonendpoint gives
the same taps on the \(\ell\)-balanced contrast, since
the ratios \(b/\ell\) differ. Both contradict the paid
budget-five penultimate theorem. If all six are
active and distinct, use the
[actual Newton path](../erk12-eighteen-three-zero-f6six-nonaligned-cyclic/README.md#2-distinct-six-site-newton-path-is-impossible):
§1 now supplies all four leading pivots without
requiring living weights on the remaining sites.
Its first-shift moment test needs only the nonzero
terminal weight and its last divided-difference
test either forces the first three to be living with
common ratio or contradicts a raw immediately.
All original paid word and commutator hypotheses
hold on the six-site support.

Consequently a silent living axis or an active
repeated fibre must occur at clock one. Its axis
or \(\ell\)-balanced pair gives the desired actual
\(E_6\) marker with nonzero living support there.
Lift it by putting zero in the removed axes and
use the original cut of §2.

## 4. Eigenrow residual: two actual scalar measures

The unique localized direction \(\ell\) has
\(\ell_{18}=-b_{18}Y_{18}\ne0\). It kills the three
pure raw axes and is supported at the terminal
clock. At most two distinct \(w\)-amplitudes occur
in that exterior fibre by the actual grade-eight
square. Thus a same-feature duplicate is necessary
for this local dependence, and its contrast belongs
to \(\mathbb R\ell\). There is just one pair, with no
third copy, and it includes original terminal. Its
earlier member may be a living row or the unmatched
raw. Their full profiles agree through \(E_{10}\)
by the actual \(\ell\)-annihilation.

Compress this pair exactly as in the
[three-zero eigenrow proof](../erk12-eighteen-three-zero-f6six-nonaligned-eigen/README.md#1-the-duplicate-is-literal-at-all-grades-through-ten):
retain the earlier member, sum the weights, and copy
the earlier read into removed physical 18 on insertion.
The compressed tableau is genuinely ordinary order
at least eleven, with separate exact scalar measure
\(v y=bA S\) on inputs through size eleven, where \(v\)
is its ordinary pooled output row. No order-twelve
claim is made for this compression. The last retained
row is old 17 and its \(vy\) is nonzero by the original
weighted width floor, even if it was the duplicate's
earlier member. It is not a pure axis.

The true compressed \(E_6\) annihilator is \(dP_3\),
where \(d\) is the projection of \(\ell A/Y_{18}\)
(the nonzero \(\ell A\) follows from literal incoming
nonduplication). This orbit has at least five active
labels, as otherwise its full inverse image \(W\)
would be invariant. Its true paid residual and pure
identities are precisely those in
[the exact insertion proof](../erk12-eighteen-three-zero-f6six-nonaligned-eigen/README.md#3-the-compressed-reverse-pivots-and-the-last-five-features).
The insertion error on \(bY^j\) is \(Y_{18}^{j-1}\ell\)
in the original row space; both copy and merge commute
with clock marking. Thus it is valid whether the
earlier member was raw or living. After removing the
three raw mask directions from local consideration,
all exterior features are distinct with at most two
physical features at any clock, and \(v w=dR\) for
some \(R\in P_3\). This last identity is the projection
of the genuine \(Bw\in W\), since the copied \(w\)
reads agree, including at a zero-pooled feature.
There can be two zero-pooled features besides the raw
pure axes, one unmatched raw and one opposite-weight
duplicate. The compressed living nonzero-\(w\) labels
number at least four: original \(N_h\ge5\), and the
only possibly lost living label is the duplicate's
one clock when its pool is zero.

Now, in each current last-five-slot suffix, a late
pure mask axis has actual grade-six pure advance
(with the original forced copy equality). Its two
rows of local pool tests \(vP_4\) and \(dP_3\) separately
kill all ordinary and residual pools on at most four
successor slots. Among exterior features, first kill
a lone nonzero ordinary weight at any clock by its
ordinary pool. With two nonzero ordinary weights
sharing a clock, their \(d/v\) ratios differ: their
distinct amplitudes satisfy \(v w=dR\). The two pool
tests thus kill both. The pure raw masks themselves
have zero \(v,d\), so this conclusion includes any
coincident mask clocks. All living reads of the pure
advance vanish. Its \(wP_2\) coefficient is zero
because there are at least four pooled living head
labels, so the advance stays in the late pure mask
span by strictness. Quotient by this genuine invariant
coordinate kernel and repeat. All those quotients
commute with both actual output rows \(v,vy\), clock
and causal advance, so the exact two paid word banks
and \(d\)-identities descend; no new rooted order is
asserted. Old 17 remains the last retained row.

In the final five-slot suffix every zero-pooled
exterior feature has nonzero \(d\). Otherwise its
axis lifts to true original \(E_6\), with original
origin read zero and with zero ordinary moments
through degree five (a zero pool has a single clock).
The lifted axis is pure. For an unmatched original
raw this contradicts its absence from \(K\); for
an opposite-weight duplicate this violates §2,
because its original living support is one clock.
An origin feature cannot be in the suffix: its
earliest representative is physical 1. Likewise
two zero-pooled exterior features cannot have a
common late clock: their \(d\)-balanced difference
lifts to a pure with nonzero original living support
from the opposite-weight duplicate, again on just
one clock. A duplicate containing one original raw
does not have zero pool, since the other is the
nonzero terminal weight.

The [two-measure four-edge test](../erk12-eighteen-three-zero-f6six-nonaligned-eigen/README.md#2-the-two-scalar-measures-forbid-the-four-edge-top-tap)
applies in the final suffix. Both budgets through
grade ten and both nonzero terminal reads have
been retained. A silent nonendpoint living axis
or an active repeat of different \(v/d\) at a
nonendpoint would give a forbidden nonzero top tap.
The ratio guard for living peers follows from \(v w=dR\)
and the distinct amplitudes; it also holds for
one living and one zero pool. For all-active distinct
five sites use the actual compressed Newton proof:
the first retained reverse donor is live with nonzero
\(y\), and §1 supplies all three leading pivots even
if the second donor is zero pooled. Its degree-six
barycentric lift and all actual divided differences
use \(d\) only on active sites. The original first
shift null test uses the nonzero last pooled weight
and the four actual positive ordinary moments.
Thus all-active distinct would give the forbidden
four-edge top tap.

This leaves a clock-one silent living axis or
\(d\)-balanced repeat with a living peer, a genuine
projected \(E_6\) marker. It lifts with its late
support because the only compressed duplicate
was at \(c_{18}\ne1\). It uses the original cut
and comparison of §2. This completes the last
nonaligned four-zero case.

The portable companion verifies protected word
and reveal budgets and the nonzero arithmetic
top-coefficient facts. The tableau and strict
operator deductions are written proofs, not a
native full rooted theorem.
