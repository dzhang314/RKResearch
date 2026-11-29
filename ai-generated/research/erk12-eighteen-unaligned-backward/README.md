# Further all-live exclusions at width eighteen for ERK12

**Result.** Let a strict eighteen-stage real tableau have ordinary rooted
order at least twelve and all eighteen output weights nonzero. Write
\(d=Ac-c^2/2\), \(Y=I-C\), \(B=\operatorname{diag}(b)\), and
\(h=2bYA-bY^2\). Then the genuine first backward residual is zero,
\(\dim L_5=5\), and \(h\) is a nonzero scalar multiple of \(Bd\).
Moreover if \(f_4=4\), then \(\dim E_8=16\),
\(f_3=\dim L_3=2\), and the weighted reverse has ordinary rooted
order at least twelve. The last statements are restrictions, not a
claim that the remaining aligned case is impossible. Tableaux with
zero output weights are not in scope.

We use the same actual \(E_j,F_j,L_j\), grade = rooted size minus one,
and parameter \(r\) as in the
[nonzero-first-backward exclusion](../erk12-eighteen-nonzero-first-backward/README.md).
That result and the [tight backward-rank exit](../erk12-eighteen-tight-reverse-all-live/README.md)
give \(bA=bY\) and \(\dim L_5=5\). The
[all-live anchor](../erk12-eighteen-no-core/README.md)
gives
\[
 f_5=5,\quad f_6=6,\quad
 F_5=U+wP_{r-1}(c),\quad F_6=U+wP_r(c),\quad
 L_5=BF_5=\operatorname{Ann}(E_6), \qquad r=5-\dim U .
\]
Here \(P_k\) denotes the polynomial space of degrees at most \(k\),
\(U\) is the maximal \(C\)-invariant subspace of \(F_5\), and the head
\(w\) is chosen in a diagonal complement to \(U\). An effective label
means that the head is nonzero there modulo \(U\). Initially there
are at least \(r+1\) such labels. The no-core exit gives \(r\le4\).
For the lower bound \(r\ge2\), apply the outgoing paid Hermite gain
of three from degree five to the invariant subspace \(U\subset F_5\).
Indeed at most two failed nonzero clock functionals would put
\(X\prod_\xi(X-\xi)\) in \(U\), using the spectral projections
of the constant vector modulo \(U\); this contradicts grade-five
polynomial separation. Thus \(6=f_6\ge\dim U+3\).

Every backward row of \(L_5\) really vanishes on the physical last
slot: \(bA=bY,\ b_{18}\ne0\) give \(c_{18}=1\), and both \(Ae_{18}=0\)
and \(Ye_{18}=0\). In particular \(F_5,F_6\) vanish there and
\(e_{18}\in E_6\). At the other end the physical origin axis
\(e_1\) belongs to \(E_6\) by the full annihilator and its anchored
zero reads. Neither assertion identifies a whole endpoint fibre
with the corresponding physical axis.

## 1. The two independent reverse rows saturate the grade-six through grade-nine bank

Suppose \(h,Bd\) are independent. The row \(h\) is actual backward
grade two. For the original row \(Bd\), membership in
\(\operatorname{Ann}(E_9)\) follows from its true pure grade two
and paid original pair products. Thus \(\dim E_9\le16\).
There is strict numerical growth from \(E_6\) through \(E_9\).
If \(E_j=E_{j+1}\) for one of \(j=6,7,8\), this room is invariant
under \(A,C\), and its annihilator is invariant under right
multiplication by \(A,Y\). On the quotient by that annihilator,
\(h=0\) implies \(bY=2 bY A Y^+\), where \(Y^+\) is the
diagonal partial inverse. The operator \(A Y^+\) is strictly
triangular, hence nilpotent, also on this quotient. It follows
that \(bY\) is zero there, contrary to its read \(1/2\) on \(1\).
Therefore
\[
                    \dim E_7=14,\qquad \dim E_8=15,\qquad \dim E_9=16 .
\]

The space \(E_6\) is not \(C\)-invariant by its true
annihilator \(BF_5\). For \(E_7,E_8\), if one were invariant, its
full annihilator \(W\) would be \(Y\)-invariant, with dimension
\(j=4,3\), respectively. The ordinary Hermite gain applies to
this full annihilator, not merely to some backward subspace:
\(W A\) lies in the preceding annihilator, and the actual
primitive residuals \(bY^k A-bY^{k+1}/(k+1)\), \(0\le k\le j\),
also lie there by their genuine grades \(k+1\). The reflected
scalar rows through degree \(j\) are independent modulo \(W\)
by the fixed moment Gram (test against reflected powers through
degree \(j\)), so at least two failed nonzero labels are
available. The chronological Hermite tests of the
[paid order-twelve audit](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md)
require a gain of at least two, while the preceding annihilator
has only one more dimension. Consequently \(E_6,E_7,E_8\) are
all noninvariant. Their actual \(C\)-advances fill the one
possible new dimension at each step:
\[
           E_j=P_j(c)+U+wP_{j+r-6}(c),\qquad 6\le j\le9.              \tag{1}
\]
This is a numerical span, not polynomial-model separation at
degrees seven, eight or nine.

The origin pair \(e_1\) has a model \(P_*\), \(P_*(0)=1\),
orthogonal to \(1,X,\ldots,X^4\) for the fixed weight \(X\,dX\).
Write \(\mathcal J_a\) for the monic polynomials orthogonal
for that weight. Then \(P_*\) is proportional to \(\mathcal J_5\)
or \(\mathcal J_6+\tau\mathcal J_5\).
The origin relation \(R=XP_*\) comes from \(Ce_1=0\), with
permitted head coefficient degree \(r+1\). The formal kernels
of (1) for \(j=7,8,9\) have dimensions \(1,2,3\), and are
exactly the appropriate shifts of \(R\): their scalar degree
makes the known shifts independent. If \(\deg P_*=5\), the
head coefficient of \(R\) really has degree \(r+1\); otherwise
\(R(c)\in F_6\) would contradict polynomial separation through
six. Thus there are at least \(r+4\) effective labels.

We use two checked consequences of the
[origin-pencil proof](../erk12-eighteen-tight-reverse-all-live/README.md#unique-physical-origin-marker-and-the-leakage-comparison).
First, if three successive \(C\)-shifts of a pure are all
genuinely through grade eight, their numerical representations
in (1) have no scalar leakage after removing the old shifts
of \(R\). This comparison works for all \(r=2,3,4\):
after removal the scalar is \(Xg\) with four paid moments,
and its residue is in the same two-dimensional Jacobi plane
for each shift. The two nonzero recurrence coefficients out
of this plane force zero residue after two shifts. In the
degree-five origin case the fourth moment also kills the
possible square-degree quotient after division by
\(\mathcal J_5\). The proof uses exactly the measured
kernels just computed, not an inferred higher model.
Second, there is no nonzero polynomial factor \(P\mid P_*\)
of degree at most three for which the two tests
\[
                    J[XP](x)=J[X^2P](x)=0                         \tag{2}
\]
hold at a genuine omitted nonzero root \(x\) of \(P_*\).
For degree at most one this is the ordinary anchored
two-by-two Gram. The complete split-prime test for the fixed
degree-five origin and exact resultants for the variable
degree-six origin are in that packet. No new numerical
elimination is used here.

## 2. A one-dimensional core

Here \(r=4\). The three clock shifts of \(d\) give either \(d\in U\)
or \(d\) itself as head, since the coefficient in \(F_5/U\) has
degree at most zero. If \(d\) is the head, the
[quadratic-head exit](../erk12-eighteen-tight-reverse-all-live/README.md#1-the-original-quadratic-defect-is-itself-a-head)
applies: it uses the actual \(F_5,F_6\) clock forms and the
one-dimensional invariant core, not tight backward rank.
Its only terminal auxiliary hypothesis in the varying-core
branch is the physical endpoint marker, which holds here
(\(F_6\) really vanishes at physical 18). In particular the
fixed endpoint primitive tests in that proof are available.

If \(d\in U\), it is a nonzero multiple of a uniform indicator
\(s\). Indeed its square has support at that same label,
so its degree-at-most-three head coefficient cannot isolate
one of the at least eight effective labels. Thus \(d^2\)
is proportional to \(d\). Since \(h,Ch,C^2h,C^3h\in BF_5\),
the projected head of \(h\) has degree at most zero, and is
nonzero by independence from \(Bd\). Consequently
\(h=\kappa B w+\mu Bs\), \(\kappa\ne0\).
The tested row \(h\circ s\) kills \(E_7\) because \(s\)
is a true grade-two pure. It is localized, so lies in
\(BU\), the only eigenroom of \(\operatorname{Ann}(E_6)\).
Thus \(w\) is constant on the support of \(s\). Subtract
that constant times \(s\) to clear it there. The local
\(E_6\) reads are then identical on this support, which
must have exactly two members (the local annihilator has
one dimension and \(bs=0\)). This gives all premises of the
[core-indicator and pencil exit](../erk12-eighteen-tight-reverse-all-live/README.md#2-the-original-quadratic-defect-lies-on-the-invariant-core),
including (1), without importing any other tight backward
rank. The true cubic \(As\) and its actual shifts give the
forbidden tests (2).

## 3. A two-dimensional core

Here \(r=3\). The same shift comparisons put \(d,h\) in
\(U,BU\) respectively, so independence and (1) give
\(\operatorname{Ann}(E_9)=BU\). In particular all these
core rows have actual grade-nine payments, even though
the low backward span \(L_2\) itself has rank one.

If \(f_4=4\), \(F_4=U+wP_1\). The
[two-direction quartic exit](../erk12-eighteen-nonzero-first-backward/README.md#2-two-invariant-core-directions-and-quartic-rank-four)
uses just \(BU=\operatorname{Ann}(E_9)\), (1), and these
first two head powers through grade four. The actual
local isotropy of its \(E_4\) reads gives two literal
disjoint mask indicators; the three paid square shifts
recover a cubic-or-lower head factor, ruled out by (2).
The cited argument does not need a nonzero \(\ell_1\)
once the indicated \(BU\) payment is established.

If \(f_4=3\), \(f_3=2\). The same head comparison as in the
[rank-three case](../erk12-eighteen-nonzero-first-backward/README.md#3-two-core-directions-and-quartic-rank-three)
puts \(d^2\in U\). If \(d\) has two different dirty clocks,
then \(F_3=U\) spans their literal indicators, and the
cubic/quartic one-line calibration in the cited proof
excludes a second nonzero off-mask label. No backward
\(\ell_1\) is used by that calibration.

If \(d\) is supported on just one clock, \(d,Cd\) span a
line, \(Ad\) escapes \(U\) by the actual noninvariance
of \(F_3\), and \(F_4=\langle d,Ad,CAd\rangle\).
Its intersection with \(U\) is the line of \(d\), so
\(d^2\in F_4\cap U\) normalizes \(d\) to a uniform
indicator \(s\). Let \(v=As\), the actual grade-three
head before clearing the core. For a localized \(u\in U\),
\(B(us)\) kills \(E_7\), and \(B(uv)\) kills \(E_6\),
using the real \(Bu\in\operatorname{Ann}(E_9)\)
and true product grades \(2,3\) for \(s,v\).
Both remain localized, hence lie in \(BU\).
Thus \(U\) is invariant under the numerical multipliers
\(s,v\). If its entire support lies on \(s\), the actual
\(sv\in U\) clears all of \(v\) there. Otherwise \(U\)
splits as \(Ks\oplus Ku\) on disjoint supports, and \(v\)
is constant on both supports. On the dirty mask it is
zero by the literal physical row 2; this mask is a pair
by the local \(E_6\) rank. No separation of their two
numerical clock labels is asserted. If \(u\) is uniform
it too is a mask and the entire \(v\) support on the
core clears. If \(u\) varies, the cited
[one-dirty-clock chronology](../erk12-eighteen-nonzero-first-backward/README.md#one-actual-dirty-clock)
applies with the newly proven constant \(v\) on its support.
In particular \(Au\) has zero core coefficient at that
support if \(v=0\) there, by its first actual physical row.
The subsequent true predecessor tests either ignore the
core or give (2) at its first two supported rows while
their unequal \(u\) values remove the unknown pure
coefficient. This works when the disjoint masks share a
numerical clock, because the \(s\) correction is cleared
on its whole physical support, and works for clock zero
because the positive-power tests already vanish there.

## 4. A three-dimensional core

Here \(r=2\), and \(F_3\subset U\) by two genuine clock
shifts. Its rank must be two: if \(F_3=U\) were invariant
of rank three, the Hermite gain would contradict \(f_4\le4\).
Then \(U\subset F_4\). In fact for \(f_4=3\), noninvariance
of \(F_3\) forces \(F_4=F_3+CF_3=U\); for \(f_4=4\) the
clock comparison gives \(F_4=U+Kw\).

For any localized component \(u\in U\) and any \(z\in U\),
the pointwise product \(uz\) and its successive clock
shifts are all genuine grade-eight pures: \(U\) is
\(C\)-invariant and belongs to \(F_4\). Use the leakage
test above. The resulting head coefficient has degree at
most \(r+2=4\), so it cannot isolate one label out of at
least \(r+4=6\). Therefore \(uz\in U\), and summing
localized components shows that \(U\) is a pointwise
algebra. Its support indicator exists in \(U\) by
interpolating a generic member with no zero on the union
of supports by a polynomial with zero constant term.
Then choose a member that separates its finitely many
distinct coordinate evaluations and interpolate its level
indicators. Thus \(U\) has three disjoint indicator axes,
each on one numerical clock (by its separate \(C\)
invariance). Each has zero ordinary pool and at least
two physical members.

If \(f_4=3\), every off-mask row has zero degree-two
through degree-four scalar primitive defects. Its three
mask taps annihilate \(F_3\), since \(A F_3\subset F_4=U\).
They lie on one fixed line. At the first nonzero off-mask
label \(u_0\), the three calibrated mask moments must
be in ratio \(1,2u_0/3,u_0^2/2\), regardless of the
possibly missing individual predecessor taps. At a first
other off-mask label \(x\ne0\), the only earlier nonzero
off-mask donors are at \(u_0\). The three equations
\[
   V+u_0T=x^2/2,\quad (2u_0/3)V+u_0^2T=x^3/3,\quad
               (u_0^2/2)V+u_0^3T=x^4/4
\]
give \(x^2(x-u_0)^2=0\). Thus at most five numerical labels
occur in total (three masks and at most \(0,u_0\)),
contrary to the ordinary quadrature's scalar Gram.

If \(f_4=4\), for every true mask indicator \(s\in U\)
the product \(sw\) is also through grade eight with all
its actual clock shifts (shift the multiplier \(s\)).
The same leakage/locality argument puts \(sw\in U\),
so \(w\) is constant on each of the three physical masks
and can be cleared. Now (1) gives identical \(E_9\) reads
on every pair from any one mask. The three disjoint
pairs yield three independent opposed coordinate rows in
the true annihilator, contrary to \(\dim \operatorname{Ann}(E_9)=2\).
This finishes the unaligned case.

## 5. Extra exclusion at quartic rank four

This part does not assume \(h,Bd\) independent. Suppose
\(f_4=4\) and \(\dim E_8=15\). The same arguments give
\(\dim E_7=14\), noninvariance of \(E_6,E_7,E_8\), and
(1) for \(j=6,7,8\). The needed grade-nine comparison
occurs in the actual room \(E_8+CE_8\), not the full
\(E_9\). Its dimension is exactly 16: noninvariance
gives the lower bound, and the written \(C\)-span
(1) with the three independent formal origin relations
gives the upper bound. Thus all leakage and effective
head-label arguments still hold in this subspace.

In this case \(F_4=U+wP_{r-2}\). Hence the local products
of \(U\) again give a pointwise mask algebra as in §4
and \(w\) is clearable there using \(sw\). If \(r=2\),
the three disjoint pair contrasts already contradict
the dimension-two annihilator of \(E_8+CE_8\).
If \(r=3,4\), the products \(C^k w^2\) for
\(0\le k\le 2(r-2)\) are genuine grade-eight pures
by distributing the exponent among the two \(F_4\)
factors. Their scalar leakage vanishes, and their
core reads are zero. Consecutive comparison bounds
the polynomial fit \(w=P(c)\) on its nonzero support
by \((r+2)-2(r-2)=6-r\le3\).
The actual origin marker gives \(P_*=P Q\) by the
same effective-label count. The mask-corrected tests
\(C(P(c)-w)\), \(C^2(P(c)-w)\) are genuine through
grade five: \(P\) has degree at most three and
\(Cw,C^2w\in F_5\). They detect a nonzero omitted
root of \(P_*\) by separated grade-five models and
the actual origin representation. There all grade-six
pures vanish and strictness gives (2), impossible.

The only rank-four possibility therefore has
\(\dim E_8=16\): this is the upper bound from genuine
\(BF_3\subset\operatorname{Ann}(E_8)\), \(f_3\ge2\).
Since both \(L_3\) and \(BF_3\) are contained in this
two-dimensional annihilator, strict growth makes
\(L_3=BF_3=\operatorname{Ann}(E_8)\). Likewise
\(BF_4=\operatorname{Ann}(E_7)\), since \(f_4=4\)
and \(E_7\) grows from rank 13. The full-annihilator
identity at \(E_6\) was established above.

## 6. Actual ordinary weighted reverse in this last rank-four case

Let \(A^\dagger=B^{-1}A^\mathsf{T}B\), and reverse the
physical coordinates to make it strict. Its row sum before
that reversal is \(Y1\), because \(bA=bY\), and its output
weights are the corresponding reversed \(b\). All original
\(B F_j\) pairings are paid. For \(j=2,3,4\),
\[
         A^\dagger F_j\subset B^{-1}\operatorname{Ann}(E_{10-j})
                           =F_{j+1}
\]
by testing against \(A E_{10-j}\subset E_{11-j}\).
For each scalar input \(Y^k1\), the backward primitive
error of grade \(k+1\le5\) lies in \(F_{k+1}\) because
\(B\) times that error is the defining \(L_{k+1}\)
residual. Here \(L_1=0\), \(L_2=\langle h\rangle
=\langle Bd\rangle\), \(L_3=BF_3\),
\(L_4\subset\operatorname{Ann}(E_7)=BF_4\), and
\(L_5=BF_5\). With the actual \(C\)-product grades
this proves inductively that every reversed rooted pair
through grade five is an original numerical pair with the
reflected scalar model, i.e. its difference from that model
is in the original \(F_j\).

For completeness, mixed testing extends this to equality
of the ordinary rooted coefficients through grade eleven.
Pair a reversed expression of grade \(n\) against any
original pair of grade \(m\), \(n+m\le11\).
For \(n\le5\) this is already the ordinary paid original
pairing. For an \(A^\dagger\) root, transfer the operator
to the original input and use induction, with the
formal integration identity
\(\int_0^1 p(1-X)Jq(X)\,dX
=\int_0^1 (Jp)(1-X)q(X)\,dX\) for that adjoint transfer.
For multiplication, if some factor has grade at least
six it is the unique such factor. The other factors,
together with the original pair, have total grade at
most five and can be used as an original rooted pair
(linear span is allowed). Induction on the larger factor
then applies. If no factor exceeds five, every factor
already has its genuine original pair and the paid
product identity applies at the total grade.
Factors of grade zero are constants. Setting the
original test to \(1\) proves ordinary rooted order
at least twelve of the reflected weighted reverse.

The only exact scalar arithmetic reused here is the
previously checked anchored SOS, split inventories and
origin-pencil resultants. The argument remains a
written equality obstruction, not a native Lean theorem.
