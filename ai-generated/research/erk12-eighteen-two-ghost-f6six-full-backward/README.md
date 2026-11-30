# Full backward rank restricts the smaller noninvariant ERK12 cores

**Scope.** Let a strict real eighteen-stage tableau satisfy ordinary
rooted order at least twelve with exactly two zero output weights,
\(f_6=6\), noninvariant \(F_6\), and \(\dim L_5=5\).
The one-core case \(r=4\) is already excluded. This packet treats
\(r=2,3\) in the noninvariant one-escape notation. It gives:

* the full \(r=3\) exit whenever the measured tight clock band is
  earned, with \(k=q=1\) or both genuine internal ghost axes;
* the \(r=2,f_4=3\) exit already with a tight actual \(E_7\), and
  the exact remaining mask census when \(r=2,f_4=4\) has a tight band;
* for \(k=q=1\), the full aligned \(r=3\) exit when the backward
  quadratic after its actual ghost factor has a nonzero head
  component, and a separate terminal proof for a genuine cubic
  head with a literal ghost core or the specified mixed-core guards;
* for two genuine internal ghost axes, an aligned \(r=3\) exit
  whenever there is a visible cubic pure, without assuming
  any tightness of the actual \(E_7,E_8\).

Repeated living clocks and the actual separate raw ghost reads
are retained. Nothing here gives the unrestricted nineteenth-stage
lower bound.

Use grade = rooted size minus one, \(G=\ker B\),
\(k=\dim(F_5\cap G)\), \(q=\dim(E_6\cap G)\),
\(C=\operatorname{diag}(c)\), \(Y=I-C\), \(B=\operatorname{diag}(b)\),
\(d=Ac-c^2/2\), \(\ell_1=bA-bY\), and \(h=2bYA-bY^2\).
The paid [global two-ghost split](../erk12-eighteen-two-ghost-f6six-ingress/README.md)
gives \(f_5=5,\ F_6=F_5+CF_5\), \(E_6=P_6(c)\oplus F_6\),
\(W=\operatorname{Ann}(E_6)=L_5\) of rank five, noninvariant, and
\[
      F_5=U+wP_{r-1}(c),\qquad F_6=U+wP_r(c),\qquad \dim U=5-r.
\]
Here \(U\) is the maximal actual clock-invariant core in \(F_5\)
and contains \(F_5\cap G=F_6\cap G\).
For \(k=q=1\), the living annihilator is exactly
\(V=BF_5=BU+(Bw)P_{r-1}\), and every localized row of \(V\)
is in \(BU\), by the
[living noninvariance and exact projection](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#1-minimum-rank-fixes-the-backward-orbit).
For \(k=2\) both ghosts are internal and \(G\subset U\).
No literal origin marker is assumed.

## 1. When the true tight comparison is earned

Write \(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).
The **tight band** here means
\(\dim\mathcal E_7,\dim\mathcal E_8,\dim\mathcal E_9=14,15,16\)
and the actual \(E_8=\mathcal E_8\).
Then the formal expansions \(P_j(c)+U+wP_{j+r-6}(c)\)
have exact kernels consisting of the first relation
\[
         F(c)=u_0+wQ(c),\quad u_0\in U,\quad
             \deg Q\le r+1,\quad F=XP_*
\]
and its appropriate successive shifts. Indeed the first kernel
has dimension one and cannot be a pure identity: noninvariance
requires at least \(r+2\) effective head labels, enough for the
first head room \(wP_{r+1}\). The scalar part has the literal
origin anchor and the five paid moments through grade seven.
Hence \(P_*\) is a fixed \(J_5\) or a \(J_6+\tau J_5\) pencil
with respect to \(X\,dX\). The first relation and its shifts have
distinct scalar leading degrees, so exhaust the measured
kernel dimensions \(1,2,3\). In particular the number of
effective actual head labels is at least \(r+4\).
The known three-shift grade-eight leakage is now valid for
actual grades eight in \(\mathcal E_8\), with \(\mathcal E_9\)
as the comparison room.

Here are sufficient guards for this band.

1. If \(\ell_1\ne0\), the exact backward ranks are \(j\)
   through \(L_5\). The true numerical growth and the backward
   caps give \(E_7,E_8,E_9\) ranks \(14,15,16\).
   None of their preceding numerical rooms can be clock
   invariant: for \(E_7,E_8\) the outgoing backward Hermite
   gain of two into the preceding annihilator would exceed
   its available one dimension; for \(E_6\) this is the
   established noninvariance of \(W\).
   Thus the clock-generated rooms are exactly those true
   numerical banks. This is the
   [full first-residual argument](../erk12-eighteen-sole-ghost-r4-complete/README.md#nonzero-first-backward-residual)
   with no nonzero internal weight premise.
2. If \(\ell_1=0\), the actual \(e_{18}\in E_6\) by the
   terminal-zero rows of \(W=L_5\), and \(c_{18}=1\).
   Its direct model is \(F_T=XD_5(X)\) with \(D_5(1)=1\);
   the paid product makes \(F_5,F_6\) terminal-zero.
   Mark its actual relation by \(C-I\) to give the
   nonzero grade-seven relation \(F=(X-1)F_T\).
   Its two successive shifts bound the comparison
   ranks by \(14,15,16\).
   If \(L_3\) has rank three, the genuine caps already
   give actual \(E_7,E_8=14,15\), and the noninvariance
   arguments just used yield the tight band.
   Alternatively if \(Bd\) and \(h\) are independent,
   they both kill actual \(E_9\), so strict true numerical
   growth gives \(14,15,16\) at the same three grades;
   again all the required clock advances are noninvariant.

We will sometimes use just \(E_7=\mathcal E_7\) of
rank fourteen in item 2. Its actual rank-four annihilator
cannot be invariant by the same outgoing backward Hermite
gain, so \(\mathcal E_8\) has rank fifteen (the upper bound
comes from the two shifts of the terminal relation).
The [one-shift grade-seven leakage](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#2-measured-comparison-rooms-and-the-two-leakage-budgets)
then works using only that comparison room, even if the
actual \(E_8\) is larger. In particular the true effective
head count for this version is at least \(r+3\).
The guard \(E_7=14\) is earned if \(\dim L_4=4\),
or if \(L_4+BF_4\) has rank at least four.

## 2. Tight-band exits and the remaining literal pairs

For \(r=3\) and \(k=q=1\), the tight-band closure in
[the preceding minimum-rank packet](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#3-a-paid-extra-backward-row-closes-the-tight-band)
uses the backward hypotheses only to obtain the actual band.
Once it is earned, both quartic ranks transfer.
At \(f_4=4\), grade-eight shifted localized products make
\(U\) a two-indicator algebra, clear \(w\), and its three
square shifts give a cubic fit \(G\) on actual head rows.
At \(f_4=3\), \(v=Ad\) is a true cubic head (one dirty
clock is necessary, and a zero physical \(Ad_3\) would
make row 3 a literal origin or row-2 duplicate).
The localized grade-eight \(vU\) products make \(U\)
invariant under the multiplier \(v\). The joint complement,
live singleton determination **off the lone core clock**,
and actual first-prefix quotient detector yield the same
two checked primitives of an omitted factor of \(P_*\).
These arguments use the true \(V=BF_5\) equality and
do not require any ordinary output on the raw ghosts.

For \(r=3,k=2\), \(U=G\) and both physical ghost axes
are true grade-five pures. The same tight-band fits are
simpler. If \(f_4=4\), \(F_4=G+wP_1\); clear both ghost
reads of \(w\) within \(G\), and the three actual square
shifts give a polynomial \(G_0\in P_3\) fitting \(w\)
on all living heads. If \(f_4=3\), \(d\) uses a single
dirty clock (otherwise \(F_3=G\) is invariant and
forces \(f_4\ge4\)). Then \(v=Ad\) has nonzero head
coefficient as above. Gauge \(w\) to be \(v\) on
living rows and individually zero at the two ghosts.
The three \(vwC^j\) products through grade eight give
the same cubic fit on all living heads.
The head uses at least five distinct living labels:
saturation at four would make the living \(F_6\)
invariant, which lifts to \(F_6\) since \(G\) is full.
If there were at most nine labels, the paid first
moments through degree eight would make each
\(\sum_{\text{label}}b_iw_i=0\), so each would require
at least two living head peers. The fit makes those
peers equal on all \(E_6\), producing at least five
independent localized rows in \(W\). They would
span the noninvariant \(W\), impossible. Hence at
least ten distinct living head labels give \(F=G_0Q\)
polynomially. Correct the true two first inputs on
both literal ghost axes at grade five, and the same
omitted-factor test closes this too.

For \(r=2,f_4=3\), tight \(E_7\) alone in the aligned
case suffices (or the tight band in the other cases).
True \(F_3\subset U\) by its two clock shifts, and
\(f_3=2\) with \(F_3\) noninvariant by the outgoing
Hermite gain, so \(U=F_4=F_3+CF_3\).
On each one-clock support the restrictions of \(U\)
and \(F_3\) agree. The product of a localized \(U\)
vector with any \(U\) vector can therefore use an
actual grade-three lift of the second factor on
that fibre. It and its \(C\)-shift are genuine
grade-seven pures. One-shift leakage yields
\(U+wP_3\); a degree-three head cannot isolate one
of the at least five effective labels. Thus \(U\)
is a pointwise algebra of three disjoint uniform
physical masks, each at one clock. With a full
tight band one can use the grade-eight argument
instead with the same conclusion.

At each off-mask row the three mask tap sums
annihilate the same rank-two \(F_3\) because
\(AF_3\subset U\); they lie on one line.
At the first nonzero off-mask clock \(u\), its
actual exact quadratic, cubic, and quartic
primitive calibrates the three moments of
this line in ratio \(1,2u/3,u^2/2\).
At the first other nonzero off-mask clock \(v\),
earlier off-mask numerical clocks are 0 or \(u\).
The actual three tests give
\(v^2=2s+2tu,\ v^3=2us+3tu^2,\ v^4=2u^2s+4tu^3\)
for one mask amplitude \(s\) and the summed tap \(t\)
to earlier \(u\) peers. These imply \(v^2(v-u)^2=0\).
Thus at most five numerical scalar labels occur (three
mask labels plus off-mask 0 and \(u\)), contradicting
the ordinary positive scalar Gram. No physical duplicates
were deleted in this argument.

For \(r=2,f_4=4\) in the full tight band, shifted
grade-eight products of the localized \(U\) factors
make \(U\) exactly three uniform physical masks and
clear \(w\) on them, since \(U,w\subset F_4\).
Every mask has identical actual \(E_9\) reads.
The number of independent within-mask coordinate
contrasts is at most two, since \(\dim\operatorname{Ann}E_9=2\).
There are exactly \(k\) ghost-only masks by disjointness
and \(H_5\subset U\); every other mask costs at least
two living physical members by its zero output pool.
For \(k=1\), consequently there are **exactly two
literal opposite-weight living pairs**, one literal
ghost mask, and the spare ghost is outside their
three supports. For \(k=2\), there are the two physical
ghost axes and one living mask of size two or three.
This last rank-four statement is a reduction,
not an exclusion, and permits the live masks to
share a numerical clock.

## 3. The aligned \(r=3\) backward head at rank one on ghosts

Assume \(\ell_1=0,\ r=3,\ k=q=1\).
If \(h\) is zero on both ghosts, its three actual
\(C\)-marks through \(L_5=W\) belong to \(V\),
forcing its head coefficient zero.
Hence \(h\in BU\), at a single living core clock.
If \(h\) sees a ghost, all its ghost support lies at one
numeric clock \(a\) (see the prior minimum-rank ingress).
Then \(h(C-a)P_2\subset V\), so \(h(C-a)\) has head
degree zero modulo \(BU\). If this head is nonzero,
gauge \(Bw\parallel h(C-a)\) and obtain
\[
                          W=BU\oplus hP_3 .
\]
Indeed there are at least five effective living head
labels plus the raw ghost label, and that sum already
contains \(V\) and the independent \(h\).
The complete \(r=3\) proof from
[sections 2–6 of the minimum-rank exit](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#2-measured-comparison-rooms-and-the-two-leakage-budgets)
now applies. To audit the rank transfer:
if \(\dim L_3=3\), the tight band was already
earned in section 1. Otherwise the actual \(L_3=hP_1\).
If \(\dim L_4=3\), \(L_4=hP_2\) and all the earlier
caps are unchanged; if it is four, \(E_7=14\)
is already earned, so no independence at \(L_4\)
is needed. An extra real \(Bd\) or \(BAd\) still
caps \(E_8\) via actual \(L_3\); in the hidden
aligned case the proof needs only exact \(E_7\)
when \(f_4=4\), and only the first clock-generated
relation and the true \(h\) marks when \(f_4=3\).
No grade-five backward rank equality other than
the displayed full \(W\) was used in those steps.

Consequently an aligned residual \(r=3,k=q=1\)
must have \(h\) supported at at most two numerical
labels: if ghost-silent it is in \(BU\); if ghost-visible
the marked \(h(C-a)\) is in \(BU\) and only adds \(a\).
If \(h\) is ghost-visible and \(Bd\ne0\), the two rows
are independent and give the tight band by section 1.
The low-support residual with ghost-visible \(h\)
therefore has \(Bd=0\).

## 4. A true terminal factor from a cubic head, independent of tightness

Continue aligned full \(W\) with \(r=3\), and suppose
there is a true grade-three pure \(v\notin U\).
By its two genuine clock shifts in \(F_5\), its head
coefficient is nonzero constant; set \(w=v\) as the
head gauge. Its actual square in \(F_6\) gives
\[
                     v^2=u_2+vG(c),\qquad \deg G\le3 .
\]
Thus every actual head read at a clock outside
the core's active clocks fits \(G\).

If \(k=q=1\), \(BU\) has one living core clock
\(\eta\). Off \(\eta\) all living \(U\) reads vanish,
so the living head labels there have single physical
head members: equal \(c,v\) on two such rows would
agree on \(E_6\) and give an independent localized
row in \(V\) off \(BU\). There are at least nine
such distinct off-core labels by the first paid
\(b v c^j=0\) through degree eight: at most eight
plus a possible active head at \(\eta\) would make
every nonzero singleton first pool zero.
If \(k=2\), \(U=G\), all living heads fit directly
and the localized head count from section 2 gives
at least ten distinct living head labels, whether
or not the tight band holds. The same rank-five
noninvariance of \(W\) suffices.

Compare the true literal terminal relation
\[
                      XD_5(c)=e_{18}+u_0+vQ(c),
                      \quad u_0\in U,\quad \deg Q\le3,
\]
on the living head labels off the core.
It gives the exact polynomial identity \(XD_5=GQ\);
thus both factors are cubics, and the roots are all
simple and have no overlap. This relation is paid
in the actual separated \(E_6\), not in a comparison
grade-seven room. On each core clock \(\tau\) for
which \(Q(\tau)\ne0\), the actual contrast \(G-v\)
is cleared by the restriction of \(u_0/Q(\tau)\),
except for the terminal itself, where all \(F_6\)
are zero. The localized corrections form a member
of the genuine \(U\subset F_5\).

For \(k=2\), clear both actual ghosts by their axes;
there are no living core clocks.
For \(k=q=1\) with a literal ghost core axis, clear
it in every input; the only extra unmatched clock
can then be the one living core clock with \(Q=0\).
In these cases let \(H\) be the product of any
unclearable core factors \(X-\tau\) (at most one).
They are simple roots of \(Q\).
Use the actual input \(M(c)H(c)(G(c)-v)\) with the
stated core corrections, where \(M=X\) if \(HG\)
does not vanish at zero, and \(M=1\) otherwise.
Both the scalar model and the marked terms are
genuinely through grade five (at most two marks
on the actual cubic \(v\)).
Its first nonzero read is off head and core at
nonzero \(x\) with \(F_6\) read zero. The terminal
relation gives \(x=1\) or \(D_5(x)=0\), and the
factor \(HG\mid XD_5\) is omitted there.
The checked fixed primitive \(J[MHG](x)\ne0\)
contradicts strictness and exact output there.

This closes all aligned \(r=3,k=2\) with any visible
cubic pure (its class modulo \(G\) is the head).
If none is visible, \(F_3=G\) by rank and the ghosts
are exactly rows \(2,3\): \(d_2\ne0\) and if physical
3 were living, \(Ad_3=0\) would force \(A_{32}=0\)
and a literal origin duplicate. Invariance of
\(F_3=G\), or the actual two-ghost cleared quartic
rank test, makes \(f_4=4\).
For aligned \(r=3,k=q=1\), the argument closes every
cubic-head state with literal ghost core, including
all \(f_4=3\) with literal core.
If instead \(f_4=4\) and there is a cubic head,
tight actual \(E_7\) alone also closes a mixed core:
use one-shift grade-seven leakage on localized \(vU\)
and on \(v\widetilde w=v^2-vu_v\) with its actual
\(C\)-shift for the joint-complement gauge
\(\widetilde w=v-u_v\). This is exactly the
[grade-seven detector](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#4-hidden-quadratic-aligned-cubic)
and does not require the actual \(E_8\)
to equal its comparison room.

## 5. Mixed-core cubic heads at the two bad terminal roots

For \(r=3,k=q=1\) with a mixed ghost line, there
are at most two effective core clocks: the common
raw ghost clock \(\theta\), and the single live
core clock \(\eta\). If at most one has \(Q=0\),
the same polynomial mask applies as above.
Likewise if two are roots of \(Q\) and \(HG(0)=0\),
now use both factors in \(H\) but no extra \(X\):
the marked term \(H v\) has only two genuine
clock factors and is grade five. The model
\(HG\) is now at most degree five; if it has
degree five, remove its factor \(X\) and use the
fixed omitted primitive of \(X\) times the resulting
degree-four factor of \(D_5\).
When \(G(0)=0\) instead of a masked zero clock,
any core at zero has \(Q(0)\ne0\) by simplicity,
so its contrast is already literally corrected;
the zero anchor is preserved in this case too.

The remaining case of this method has two
different nonzero core roots
\(\theta,\eta\) of \(Q\), with \(G(0)\ne0\).
They are interior \(D_5\) roots omitted by \(G\);
\(Q\) has precisely the roots \(0,\theta,\eta\).
Suppose the raw ghost line \(\chi\) is genuine
at grade \(j\le5\) and a true \(L_i\) row reads
a ghost with \(i+j\le8\). Multiplying this row
by \(\chi\) gives a nonzero opposite ghost
contrast killing \(E_3\), by testing against
the paid rooted profile product and
the actual zero pure mean of \(\chi\).
Therefore the two raw ghost \(v\) reads agree.
For example this guard holds if \(h\) sees a
ghost, or if \(d\) lies in the ghost line, since
then the line is grade two and \(W=L_5\)
has a ghost-visible row.

Now mask only the live core root \(\eta\),
with the actual grade-five input
\(X(X-\eta)(G-v)\). If \(\chi\) is uniform,
clear both ghost reads by the genuine indicator.
If \(\chi\) varies, the equality of the two
\(v\) reads and the true square relation at
\(\theta\) force \(v_G\) to be either \(G(\theta)\)
at both ghosts or zero at both: \(u_2\) there is
a multiple of the varying \(\chi\).
The first fits. In the second case clear only
the earlier ghost by an actual multiple of
\(\chi\), paid in \(F_5\).
If the first remaining nonzero living mismatch
precedes the later ghost, its exact grade-six
advance gives the fixed omitted primitive
at that literal living row as before.
Otherwise both ghost advances are numerically
zero by strictness, since no earlier living
mismatch occurred and the earlier ghost was
cleared. Their grade-six pure error on that
common clock is solely a multiple of \(\chi\)
(\(v=0\) there and the other core is at \(\eta\)).
Comparing the two different \(\chi\) amplitudes
forces \(J[X(X-\eta)G](\theta)=0\).
But \((X-\eta)G\) is a degree-four factor of
\(D_5\) omitting \(\theta\), a checked nonzero
primitive. This proves the conditional mixed exit.
No claim is made that the remaining later ghost
sightline pays \(E_3\) equality.

## 6. An aligned head census before any cubic fit

For \(r=3\) aligned full \(W\), choose the head in a living
clock complement to the living core, so its nonzero living
labels are exactly the effective ones. Let \(N\) be their count.
If \(k=q=1\), the core is one live eigenline. If \(k=2\), it
is invisible and \(N\ge5\) because \(F_6\) is noninvariant.
In both cases the first and square head ordinary moments
hold through degrees eight and five respectively
(use two true grade-five head powers, and an extra clock
for the square moments).

If a localized \(\lambda_\xi=(Bw)|_\xi\) has both first
and square pools zero, it kills \(E_6\). The only other
tests to check are the core: for each localized \(u\in U\)
at \(\xi\), the true product \(buw=0\) is paid and equals
that localized row test. Thus for \(k=q=1\) simultaneous
zero pools on even one effective head fibre are impossible
(\(\lambda_\xi\in V\) would lie in \(BU\)); for \(k=2\),
at least five such rows would make all \(W\) invariant.
It follows that \(N\ge7\) in either case.
Suppose \(7\le N\le9\); all first pools are zero, and the
second pool vector is nonzero with at least seven nonzero
labels (otherwise its six vanishing moments kill it).
Localize the actual terminal relation
\(XD_5(c)=e_{18}+u_0+wQ_3(c)\) against \(\lambda_\xi\).
It gives \(Q_3(\xi)\) times the second pool zero: the actual
terminal read is zero, the scalar part has zero first pool,
and the core tests are as above. Therefore \(Q_3=0\).

For \(k=2\), the living pure core is zero, so \(XD_5\)
would vanish at every head label despite its degree six.
Thus \(N\ge10\), without needing a cubic fit.
For \(k=q=1\), \(Q_3=0\) leaves at most seven head labels
(the six roots of \(XD_5\) and the one live core clock).
Thus \(N=7\) is the only small possibility, and its
seven zero first pools use at least fourteen live head
rows. If the original origin is living, both physical
endpoints are living head-zero, so each of those seven
labels has exactly two living head peers and there are
no further living rows. At the unique extra nonroot
label, \(XD_5=e_{18}+u_0\) makes \(u_0\) constant nonzero
on those two head peers, with zero read at the terminal
even if it shares that clock. The genuine local \(BU\)
indicator has ordinary zero pool, so the two weights
are opposite. Their first head pool forces equal \(w\),
making the head projection itself lie in the local core,
contrary to the effective choice. Hence with a living
origin \(N\ge10\) also for \(k=q=1\).
A zero-weight origin has one extra living slot relative
to this argument, so \(N=7\) is not excluded by it.

Finally, in \(r=3\) if no cubic head is present,
\(F_3=U\) by rank, hence \(f_4=4\) by the outgoing
Hermite gain. Localized products of its members
are already genuine grade-six pures; the degree-three
head of \(F_6\) cannot isolate one out of at least
five effective actual labels. Thus \(U\) is already
a pointwise algebra of two uniform physical masks.
For \(k=1\) one is wholly on ghosts and the other
has at least two living members; for \(k=2\) they
are the two genuine literal axes. This last census
makes no fit claim about the grade-four head.


## Dependencies and remaining scope

The finite scalar primitive and Jacobi-factor calculations
are the already checked
[fixed omitted-factor gate](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate)
and
[two-primitive Jacobi gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
The two genuine comparison-band leakage arguments are cited
at their actual degree budgets in sections 1–2.
The companion module checks the final one-line mask
elimination and raw same-clock comparison over an abstract
commutative ring. The rank and rooted transfers are written.

The remaining cases include \(r=2,f_4=4\) even after
the tight-band census, and \(r=2,f_4=3\) if the actual
grade-seven rank is not tight. Aligned \(r=3,k=q=1\)
may still have a low-support \(h\) and no paid tight band
or a late mixed ghost sightline; the \(k=2\) aligned
\(F_3=G\) entrance remains unless the tight band already
closes it. This packet does not treat \(k=1,q=2\).

