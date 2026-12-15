# Actual earlier aligned ERK12 surplus: one-pole dispatch and four-label closure

**Result.** Suppose a real strict ordinary rooted order-twelve
tableau has \(bA=b(I-C)\), \(\dim L_4=4\) and \(\dim L_5=5\).
Put \(\beta=bA=bY,\ h=2\beta A-\beta Y,\ Y=I-C\).
When \(h\) has at least four distinct active numerical
labels, the true \(L_4,L_5\) are either cyclic, or have
one normalized **genuine grade-four** accessory of
localized or rational form described below. Exactly
four \(h\)-labels are impossible in every form.
Five labels are impossible in the cyclic form and the
rational form with a silent pole. The latter form's
active pole and the larger/smaller label cases are
not excluded in general. The [unit-pole suffix restriction](#the-active-rational-unit-pole-at-width-nineteen)
below concerns width nineteen only. The [verified 20-stage witness](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md)
leaves the unrestricted real interval **19–20**.

Use actual grades equal to rooted size minus one.
All rows here are on the original strict tableau;
there is no transfer of a deleted accessory read.

## 1. Two invariant gains, and the normal form

By actual strict backward growth, \(L_2=\mathbb Rh\)
has rank one and \(L_3\) has rank two or three.
In particular \(h\ne0\); equivalently the aligned
first Beta row cannot satisfy \(2\beta A=\beta Y\)
because it vanishes at all unit clocks while a
strictly last nonzero aligned read would have to be
at unit.

Neither \(L_4\) nor \(L_5\) is clock invariant.
For \(L_4\), the actual outgoing two-detector
Hermite gain into \(L_5\) would be at least two.
The proof in the
[small-label aligned audit](../erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions)
uses the first two nonzero reflected failure labels,
the scalar polynomial \(X(X-a_1)P_1\) (cost at
most four upon primitive), and \(L_4 A\subset L_5\).
It does not use \(L_4\) of any particular rank,
nor an assumption about \(L_3\). The available
outgoing gain is just one. For \(L_5\) apply the
[lagged invariant Hermite theorem](../erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality)
at \(n=5\): its incoming rank gap would be at least
two, not the actual \(5-4=1\).
These arguments use the original ordinary moments.

Assume at least four distinct \(h\)-active labels.
The actual clock marks give \(hP_2\subset L_4\)
and \(hP_3\subset L_5\), with dimensions three
and four. Choose \(\rho\in L_4\setminus hP_2\).
If \(\rho\in hP_3\) then \(L_4=hP_3\).
If only four labels were present, this would
make \(L_4\) invariant. Thus in this cyclic
case there are at least five, and the independent
next mark gives \(L_5=hP_4\). If there are
exactly five labels it is invariant, again
impossible. Thus the cyclic case requires at
least six actual \(h\)-labels.

Otherwise \(\rho\notin hP_3\) and
\(L_5=hP_3+\mathbb R\rho\). Its real mark has
an expression
\[
                     (Y-\eta)\rho=h R_3(Y),\qquad
                                 R_3\in P_3 .
\]
Divide \(R_3\) by \(Y-\eta\); its polynomial quotient
has degree at most two and the remainder is constant.
Subtract the corresponding actual \(hP_2\) row
from \(\rho\), obtaining \(\sigma\) with
\[
          \sigma\in L_4,\qquad
          L_4=hP_2+\mathbb R\sigma,\quad
          L_5=hP_3+\mathbb R\sigma,\qquad
                      (Y-\eta)\sigma=\lambda h.
\]
The correction stayed within true grade four,
rather than an arbitrary numerical representative
of \(L_5/L_4\). If \(\lambda=0\), this is the
localized form, with \(\sigma\) supported only
at the actual numerical fibre \(\eta\). If
\(\lambda\ne0\), rescale \(\sigma\) so that
\(h=(Y-\eta)\sigma\). Now \(L_4=\sigma P_3\),
\(L_5=\sigma P_4\). At every nonpole clock
the two row supports coincide, and \(h\)
vanishes at all original peers at the pole.

## 2. Exact label debit, including a potentially active pole

In the localized form, with exactly four
\(h\)-labels, \(hP_3\) is clock invariant and
the added \(\sigma\) is a clock eigenrow.
Therefore \(L_5\) is invariant, impossible.
This includes a pole equal to one of the four
active labels, all signs, and arbitrarily many
physical peers at either coinciding or different
labels.

In the rational form with four \(h\)-labels,
a silent pole would leave only four active
\(\sigma\)-labels, contrary to the true rank
five of \(\sigma P_4\).
An active pole gives exactly five
\(\sigma\)-active labels (all nonpole supports
coincide); again \(L_5=\sigma P_4\) is invariant
by interpolation on those labels. Both cases
are impossible. With five \(h\)-labels and
silent \(\sigma\)-pole, the same invariant
contradiction applies. This does not rule out
the actual sixth \(\sigma\)-label supplied by
an active pole when \(h\) has five.

For the precise earlier grade in either form:
if \(\dim L_3=2\) then \(L_3=hP_1\).
If \(\dim L_3=3\), the genuine clock mark
\(L_3Y\subset L_4\) forces
\(L_3=hP_2\) in the cyclic form (there are
at least six active labels). In the accessory
forms it forces \(L_3=hP_1+\mathbb R\sigma\).
Indeed \(Y\sigma=\eta\sigma+\lambda h\)
and \(hP_3\) is independent of \(\sigma\);
a quadratic coefficient on \(h\) in an
\(L_3\) row would add an unallowed third
power on its clock mark. This last statement
keeps the earlier \(L_3\) and first \(L_4\)
surpluses distinct. The first two weighted
primitive word room is not assumed minimal
in the former.

[EarlierAlignedBudget.lean](EarlierAlignedBudget.lean)
checks the rank and degree counts on all four stock
versions. The exact invariance and flag argument
is written and leaves the remaining early surplus
geometries open.

## The active rational unit pole at width nineteen

Keep real width nineteen, \((f_5,f_6)=(5,7)\), and the rational
form above with \(\eta=0\), so \(h=\sigma Y\) in row notation and
\(W=L_5=\operatorname{Ann}(E_6)=\sigma P_4(Y)\). Suppose some unit
peer has \(\sigma_i\ne0\). Let \(p\) be the latest such peer and
\(m\) the number of distinct individually \(h\)-active labels
strictly after \(p\). Then **\(m\ge3\)**. If \(\dim L_3=2\) and
\(m=3\), every \(\sigma\)-active unit peer must be living and
quadratically dirty, and \((\dim E_8,\dim E_9)=(16,17)\).
This last case is impossible if \(d\) lies in the invariant
\(F_5\) core, in particular for a single dirty clock.

If \(m\le k+1\), interpolate \(1/y\) on those actual nonunit
reflected labels by \(q\in P_k\). Then \(r=\sigma-hq(Y)\) is
supported through \(p\) and \(r_p=\sigma_p\ne0\): at later unit
peers \(\sigma\) vanishes by the choice of \(p\), and at
every nonunit peer \(h_i=Y_i\sigma_i\). Normalize \(r_p=1\) and put
\(D=Ae_p\). At rank-three \(L_3\), an affine \(q\) is enough to
put \(r\) in \(hP_1+\mathbb R\sigma=L_3\). The [unit-column refund](../../PROOF-CORE.md#refund-a-strict-unit-column-by-paid-contexts)
with one further context grade applies since \(\ell_2(p)=0\).
Thus \(m\le2\) is excluded in that rank.

At rank-two \(L_3=hP_1\), for \(m\le3\) a quadratic \(q\) gives
\(r\in L_4\), and \(L_3e_p=0\). Noninvariance means \(\sigma\) has
at least six distinct active labels. Hence the rows of \(W\) whose
first \(j\) clock marks stay in \(W\) are \(\sigma P_{4-j}(Y)\)
for \(j\le3\): each comparison of degree-at-most-five multipliers
on six active labels forces its top coefficient to vanish. The
genuine spread \(\sum_{i=0}^j Y^i E_6\subseteq E_{6+j}\) then gives
\(\operatorname{Ann}(E_9)\subseteq\sigma P_1(Y)\). The paid product
\(2+9\) puts \(b\odot d=\sigma(a_0+a_1Y)\) in that space. If
\(a_0=0\), this row is in \(L_2\) and its advance kills \(e_p\);
the two-context refund applies. A raw or clean active unit peer
forces \(a_0=0\) by its literal read. When \(p\) is raw, the edit
also makes it deletable, contradicting the [real width-eighteen
floor](../erk12-eighteen-real-coverage-join/PROOF.md) directly.

Therefore avoiding the refund forces \(a_0\ne0\), so every active
unit read of \(b\odot d\) is nonzero. This row and \(h\) are
independent in \(\operatorname{Ann}(E_9)\), proving \(\dim E_9=17\).
The same spread gives \(\dim E_8\ge16\). At rank seventeen it
would equal \(\operatorname{Ann}(L_3)\); its next clock mark would
then force \(\dim E_9\ge18\) by noninvariance of \(hP_1\). Thus
\(\operatorname{Ann}(E_8)=\sigma P_2(Y)\). If \(m\le2\), choose
\(q\) affine: now \(r\) kills \(E_8\) as well, so one context
grade again suffices despite \(r\in L_4\), with \(\ell_2(p)=0\).
This excludes \(m\le2\) also at rank two.

If \(d\) is in the invariant \(F_5\) core, each localized piece
has a \(B=\operatorname{diag}(b)\)-weighted row in \(W\) by the
paid \(5+6\) pairing. No nonzero row of \(\sigma P_4\) is
localized at one clock, since its multiplier would vanish at the
other five or more active labels. Consequently \(b\odot d=0\),
leaving no late active unit pole with \(m\le3\) in that core case.

## A late raw nonunit pole

In the same real width-nineteen aligned \((5,7)\) rational chart,
let the reflected pole be \(\eta\ne0\), so \(h=\sigma(Y-\eta I)\).
Suppose the latest \(\sigma\)-active pole index \(p\) is raw (\(b_p=0\)),
and let \(m\) count actual distinct \(h\)-active labels after \(p\).
Then \(m\ge3\) if \(\dim L_3=3\), and \(m\ge4\) if \(\dim L_3=2\).

As at the unit pole, choose \(q\) interpolating \(1/(y-\eta)\) on
those later labels. The actual row \(r=\sigma-hq(Y)\) vanishes
strictly after \(p\) and has \(r_p\ne0\). Take the literal neutral
\(v=e_p\), with \(Yv=\eta v\), for the
[clock-local context refund](../../PROOF-CORE.md#refund-a-strict-unit-column-by-paid-contexts).
At rank three an affine \(q\) gives \(r\in L_3\); \(h_p=0\) pays
the one-context guard. At rank two a quadratic \(q\) gives
\(r\in L_4\), \(L_3e_p=0\). The same actual clock-spread argument
gives \(b\odot d\in\operatorname{Ann}(E_9)\subseteq\sigma P_1(Y)\).
Its zero read at the raw active pole forces its multiplier to
vanish at \(\eta\), hence \(b\odot d\in\mathbb Rh=L_2\). This
pays the final two-context guard \((b\odot d)Ae_p=0\). In both
cases the strict edit clears the raw column, and deletion
contradicts the real width-eighteen floor. This does not exclude
earlier raw poles or otherwise determine the rational chart.

## Nonzero rational clock pools

Keep the real strict width-nineteen aligned \((f_5,f_6)=(5,7)\)
rational form with \(\dim L_3=2\), \(h=\sigma(Y-\eta I)\), and
\(W=L_5=\operatorname{Ann}(E_6)=\sigma P_4\).
Write \(Bv=b\odot v\) as a row and \(d=Ac-c^2/2\).
The same actual clock spread as at the unit pole gives
\(\operatorname{Ann}(E_9)\subseteq\sigma P_1\) and
\(E_7=\operatorname{Ann}(L_4)\). Thus the true products of costs
\(2+9\) and \(4+7\) give \(Bd=\sigma a(Y),\ B(d^2)=\sigma P(Y)\),
where \(\deg a\le1,\ \deg P\le3\). Assume \(Bd\ne0\).

Each active peer at a label \(a(y)\ne0\) is living and dirty, with
\(d_i=P(y)/a(y)\) and \(b_i\) proportional to \(\sigma_i\).
Let \(s_y=\sum_{Y_i=y}\sigma_i\). The \(\sigma P_4\) rooms kill
the scalars through degree six, so \(s_y\) has zero moments
through degree ten. Vandermonde gives zero pools everywhere or at
least twelve nonzero ones.

To rule out all pools zero, take \(f\in F_5\). The paid \(5+6\)
pairing gives \(Bf\in W\); hence \(f_i\) is constant on the
active peers of any label where \(a(y)\ne0\). Its local
\(\sigma f\)-read is zero there, and \(\sigma f=0\) clears the
one possible exceptional label. Every whole-clock restriction
of \(f\) thus kills \(W\), and kills \(b\) by \(Bf\in\sigma P_4\)
and the zero pools. The [anchored localization
test](../erk12-nineteen-five-pure-localized-spill/README.md#late-clock-fibres-and-anchored-localization)
excludes this. In particular at most eleven individually active
labels are impossible: at least twelve pools are nonzero, at
least eleven with nonzero ordinary mass pooled over dirty peers.

**Quadratic read at twelve to fourteen nonzero pools.** For \(q\)
nonzero pools, the Cauchy transform \(\sum_y s_y/(z-y)=N(z)/H(z)\)
has \(N\ne0\) and \(\deg N\le q-12\), with \(H\) their monic hull.
If \(a\) is nonconstant and its root \(y_0\) is active, then
\(P(y_0)=0\): \(b_i d_i=0\) implies \(b_i d_i^2=0\) at an
active peer. Otherwise a nondividing root gives an exact
pole of order \(k-2\) in \(P^{k-1}/a^{k-2}\) for \(k=3,4,5\).
This ratio gives \(B(d^k)/\sigma\) on active slots, and \(B(d^k)\)
vanishes on silent slots. Its polynomial part has degree at most
\(2k-1\le9\), so drops out of the genuine scalar test \(bd^k=0\).
In increasing \(k\), the nonzero highest-pole coefficients force
the first three inverse moments at \(y_0\) to vanish. Since
\(H(y_0)\ne0\), \(N\) would have a triple root, requiring \(q\ge15\).
If \(a\) is constant and \(P\) cubic, the tests \(b Y^{11-2k}d^k=0\)
instead successively kill moments \(11,12,13\), by the leading
degrees \(k+8\) of \(Y^{11-2k}P^{k-1}/a^{k-2}\). Again \(q\ge15\).
Thus for \(12\le q\le14\), \(d_i=P(Y_i)/a(Y_i)\) is one polynomial
of degree at most two on the active peers with \(a(Y_i)\ne0\).
No weighted row of grade above the two initial products was fitted.

## Literal rational pole placement

The [rank-four full-spread exclusion](../erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md)
and the [invariant-intermediate debit](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
give a genuine sixth spill.
With the [protected penultimate read](../erk12-nineteen-aligned-five-seven-unprotected/README.md),
the [late fibre test](../erk12-nineteen-five-pure-localized-spill/README.md#late-clock-fibres-and-anchored-localization)
forces all of 14–18 to be \(\sigma\)-active at pairwise distinct
clocks: a silent axis or repeated pair would give a one-clock
kernel for \(\sigma P_4\). Thus \(W\) has rank five on 14–19 and
\(E_6\) has rank thirteen on 1–13, with prefix kernel exactly
\(\mathbb R e_{19}\). This part does not assume \(Bd\ne0\).

If \(p\) is the latest active pole and at most three distinct
\(h\)-active labels follow it, then \(p\in\{15,16,17\}\) and their
count is \(18-p\). The established unit bound forces \(p=15\)
at a unit pole; at a nonunit pole there is no later same-clock
peer. If \(a(\eta)\ne0\), an ordinary-neutral pole column
reading \(\sigma\) needs a silent living peer by the active
weight proportionality. Every such nonterminal peer is by 13.
No existence of that peer or usable column edit is asserted.

## The rational pool cap and the quadratic fit

Keep the nonzero-\(Bd\) assumptions of the pool count. Use the
[shared clean-slot budget](../../PROOF-CORE.md#a-clean-slot-budget-from-polynomial-fitting)
with clean meaning living \(d_i=0\) and fitted meaning living
\(d_i\ne0\). Both literal endpoints are clean whenever all
stages are living; the living terminal is always clean.
For \(g=3\), take \(v=a(Y)d\) and \(\varphi(X)=P(1-X)\).
The two paid product rows give this fit on every living dirty
slot. In the extremal four-clean-slot case, each effective
\(\varphi(c_i)\ne0\). Since \(0=b_i d_i^2=\sigma_i P(Y_i)\)
on clean slots, they are all \(\sigma\)-silent and their
literal axes belong to \(E_6\). The first nonzero clean
receiver is therefore paid, giving at most fourteen dirties.

Whenever \(P/a\) is polynomial of degree at most two, take
\(g=2,\ v=d,\ \varphi(X)=P(1-X)/a(1-X)\) for the same fit.
At most one clean numerical label can be \(\sigma\)-active,
namely the root of \(a\); in the extremal five-clean-slot
case at least one of the first two nonzero clean receivers
has literal axis in \(E_6\). The shared budget then gives at
most thirteen living dirties.

If at least fifteen \(\sigma\)-pools were nonzero, some
must be at the root of \(a\): every regular nonzero pool
requires a living dirty slot at its own clock. That active
root forces \(a\mid P\) by the squared read, triggering the
quadratic cap, contrary to at least fourteen regular pools.
Thus there are **twelve to fourteen nonzero pools**, the
preceding quadratic fit always applies, and there are at
most thirteen living dirty slots. At fourteen pools the
exceptional root has nonzero pool, and its thirteen other
labels each give one distinct living dirty slot. There
are at least five living clean slots and at most one raw.
This is an inventory, not an exclusion of the rational chart.

## Fourteen rational pools are impossible

Keep the preceding nonzero-\(Bd\) rational assumptions. At fourteen
pools there are thirteen living dirty stages at distinct clocks,
either five or six living clean slots, and at most one raw slot.
Write \(u(X)=P(1-X)/a(1-X)\) for the quadratic fit. The nonzero
exceptional pool \(s_*\) is at the root \(y_*\) of \(a\); let
\(c_*=1-y_*\).

The [shared clean-slot tests](../../PROOF-CORE.md#a-clean-slot-budget-from-polynomial-fitting)
give at least four effective clean nodes for the \(u\)-weighted
rule, and four cannot include an endpoint. In the four-node case
an endpoint root \(u=(X-e)\psi\) is also impossible: for their hull
\(H_4\), the test \(Q=H_4^2\psi\) has degree at most nine and gives
a strictly signed integral of \((X-e)(H_4\psi)^2\).
Thus each living endpoint would require two clean slots for
cancellation, not supplying an effective node. This leaves
at most three slots with one raw (terminal living), or two
with all living. There are at least five effective nodes.

A unique raw slot \(j\) must be \(\sigma\)-silent: otherwise
the zero raw read in \(BF_5\subset\sigma P_4\) restricts its
rank to four, forcing \(e_j\in F_5\subset E_6\) despite
\(\sigma_j\ne0\). For each \(f\in F_5\), write \(Bf=\sigma Q_f(Y)\).
The true pure product \((u(c)-d)\odot f\) gives the ordinary read
\[
                          0=u(c_*)Q_f(y_*)s_*.
\]
The living dirty contributions cancel, and the exceptional
label is the only one with a living clean \(\sigma\)-active
read. If \(u(c_*)\ne0\), this forces \(a\mid Q_f\) for all
\(f\); in particular every living clean receiver has zero
\(F_5\) reads, and their scalar evaluations are exact through
grade five.

In either inventory below there are five effective clean nodes.
Their hull \(H_5\) times \(P_4\) is a paid clean test. If
\(X(X-1)\) divides \(uH_5\), the monic form of the quotient
is \(D_5/132\) by the weighted orthogonality in the shared proof.
In particular monic \(u\) has 5-integral coefficients and the
inner effective clocks are 5-units. Use the same shared quartic
veto: a genuine grade-four input with model \(Mu\), for a
5-integral monic quadratic mark \(M\), cannot vanish before an
inner effective receiver reading grade five exactly. Five times
its zero primitive at \(t\) would reduce to \(t^5\ne0\).

**All living.** Injectivity of \(B\) on \(F_5\) forces \(u(c_*)=0\).
Among the six living clean slots one is therefore ineffective,
so there are exactly five effective nodes, with both endpoints
supplied by \(H_5\) or the root of \(u\). The first nonzero
effective receiver is \(\sigma\)-silent, so its literal \(E_6\)
axis gives the required exact grade-five read. The input
\(C^2(u(c)-d)\) vanishes before it, including at origin and at
the ineffective slot. The quartic veto applies.

**One raw.** There are exactly five living clean slots, all
effective, so \(u(c_*)\ne0\). The weighted read now forces
\(e_j\in F_5\) at the sole raw slot; thus \(j\) is not the origin
and \(H_5\) includes 0 and 1. Let \(t\) be the first nonzero
living clean clock, with its exact grade-five read as above.
If \(e_j\in F_4\), subtract the actual raw coefficient from
\(C^2(u(c)-d)\) using this genuine pure axis; the input of model
\(X^2u\) clears every strict predecessor of \(t\).

Otherwise \(B\) is injective on \(F_4\). The paid \(4+7\)
product gives \(BF_4\subset\operatorname{Ann}(E_7)=\sigma P_3\),
which the exceptional read improves to \(\sigma aP_2\).
Hence \(F_4=dP_2(c)\), since those three pure columns are
independent on the thirteen distinct living dirty labels.
The genuine pure \(d^{\odot2}-u(c)\odot d\in F_4\) is supported
only on the raw slot, so \(d_j=0\) or \(d_j=u(c_j)\).
If the raw fits or follows \(t\), the input \(C^2(u(c)-d)\)
already works. Otherwise \(d_j=0\), \(j\) precedes \(t\), and
all \(F_4\) reads at \(j\) vanish. The grade-three input
\(C(u(c)-d)\) clears every strict predecessor of \(j\).
Its exact grade-four model read at \(j\) therefore gives
\(J[Xu](c_j)=0\), where \(J\) is primitive from zero.
For monic \(u=X^2+\alpha X+\gamma\) this is
\(c_j^2(c_j^2/4+\alpha c_j/3+\gamma/2)=0\); hence \(c_j\)
is 5-integral. The grade-four input \(C(C-c_j I)(u(c)-d)\)
now clears the raw and every other strict predecessor of \(t\).
This is again forbidden by the quartic read.

Thus this rational rank-two nonzero-\(Bd\) chart can have
**only twelve or thirteen nonzero pools**. Neither remaining
count is excluded here.

## Thirteen pools require a raw slot and a nonzero exceptional pool

Keep the same rank-two rational assumptions with \(Bd\ne0\).
At thirteen pools there are twelve or thirteen living dirty slots
and at least five living clean slots. If the exceptional label
has zero pool or is absent, all thirteen pools are regular and
there are thirteen distinct dirty slots. As above, the true
quadratic fit is \(u\), with \(d_i=u(c_i)\) on living dirties.
If the exceptional pool is nonzero, the paid read of
\((u(c)-d)\odot f\), \(f\in F_5\), is \(u(c_*)Q_f(y_*)s_*=0\).
In the all-living case this forces \(u(c_*)=0\) by injectivity
of \(B\) on \(F_5\).

We use the [same two clean reads and minor check](../erk12-nineteen-aligned-earlier-localized-reconstruction/README.md#9-the-two-dimensional-grade-three-head-is-impossible-when-the-raw-pole-is-dirty)
when \(C^k(u(c)-d)\), \(k=1,2\), vanishes before the first
nonzero effective clean clock \(x\) and has only the earlier
clean \(x\)-tap before the second \(y\), both with exact
grade-five reads. They give monic \(u(X)=X^2-6xX/5+3x^2/10\)
and \(y=3x/4\). With six effective nodes including both
endpoints, the clean hull times \(P_3\) gives the already
checked weight \(X(1-X)\) minors. With five effective nodes
including 1 but not 0, the weight is \(1-X\). Both are
excluded by the one shared mod-13 receipt.

**All living.** There are six or seven physical clean slots;
the seventh is possible only if the exceptional pool is
nonzero, in which case \(c_*\) is ineffective by \(u(c_*)=0\).
There are at least five effective labels. Indeed four would
exclude both endpoints by the clean tests, and neither
endpoint can be a root of \(u\) by the signed \(H_4^2\psi\)
test above. Cancellation would consume two slots at each
endpoint, leaving at most three other slots.

At five effective labels, every ineffective label must be
a root of \(u\): otherwise it needs two physical slots for
cancellation, and the seventh slot, if present, is already
needed for \(c_*\). Thus \(uH_5\) supplies both endpoints
and gives the same \(D_5/132\) fit as above. At least one of
the first two distinct nonzero effective clean labels is
\(\sigma\)-silent (only the exceptional label could be active).
Choose its first physical receiver. Use \(X^2\) as the mark
at the first such label, or \(X(X-x)\) at the second, with
\(x\) the first distinct label. This clears any ineffective
slot, the origin and all earlier clean reads (even repeated
ones), while the dirty slots fit. The silent \(E_6\) axis
pays the exact grade-five quartic veto.

At six effective labels, if all six clean slots are effective,
there cannot be active peers at an exceptional zero-pool
label, since they would need a repeat. If there are seven
clean slots, only \(c_*\) is ineffective since \(u(c_*)=0\).
It cannot equal 1, because the \(\sigma\)-silent terminal
would be a second ineffective clean slot. All effective
receivers are therefore silent, the two marked inputs have
the actual read pattern above, and their first two equations
give \(u(0)\ne0\). This rules out an ineffective origin
clock, so both endpoints are effective. The shared
\(X(1-X)\) minor check excludes this last all-living case.

**No nonzero exceptional pool.** The thirteen dirties then
leave exactly one raw slot \(j\) and five living clean slots.
As above the unique raw is \(\sigma\)-silent and all five
clean slots are distinct and effective (four cannot include
the terminal, cannot have \(u(1)=0\), and a terminal
cancellation leaves too few slots). An active exceptional
zero pool would need two clean peers, so all clean axes
are silent. If the literal origin is raw, the marks kill it.
A clean node at 0 gives the shared \(D_5\) quartic veto, and
otherwise the first two effective reads give the same
already checked \(1-X\) minor case.

Now let the origin be living, so the five effective nodes
include both endpoints and give the fixed \(D_5\) fit, with
a genuinely quadratic \(u\). Write \(V=F_5+CF_5\) and let
\(U\) be its [actual one-escape core of \(F_5\)](../erk12-nineteen-five-pure-localized-spill/README.md).
If \(F_6\) vanishes at all living clean slots, their
grade-six reads at the first nonzero clean clock \(t\)
give the [same single-extra-raw relation](../erk12-nineteen-aligned-earlier-localized-reconstruction/README.md#9-the-two-dimensional-grade-three-head-is-impossible-when-the-raw-pole-is-dirty):
the three true inputs \(C^k(u(c)-d)\), \(k=1,2,3\), have
grade at most five and only the raw predecessor can contribute.
Thus \(I_k=J[X^ku](t)=Kc_j^k\) and \(I_2^2=I_1 I_3\).
After monic normalization, \(5I_1\equiv0,\ 5I_2\equiv
t^5\ne0\) and \(5I_3\) is integral at 5, a contradiction.

The invariant row space \(BU\subset W=\sigma P_4\) is zero:
no nonzero row of \(W\) can localize to one of the at least
thirteen active labels. Thus \(U=0\) or \(U=\mathbb R e_j\).
If \(U=0\), the genuine pure \(e_j\in F_6\) is outside \(V\)
because any single-clock member of \(V\) lies in \(U\).
Then \(F_6=V+\mathbb R e_j\) vanishes at every clean living
slot, giving the grade-six veto.

If \(U=\mathbb R e_j\), the true \(dP_3(c)\) gives
\(BF_5=\sigma aP_3\) and \(V=U+dP_4(c)\).
If \(e_j\in F_4\), it clears the raw in the grade-four
quartic input. Otherwise \(B\) is injective on \(F_4\) and
\(BF_4\subset\sigma P_3\) by the true \(4+7\) test.
For nonconstant \(a\) its intersection with \(\sigma aP_3\)
is \(\sigma aP_2\), so \(F_4=dP_2(c)\); this also covers
rank three for constant \(a\). The grade-four calibration
and raw-clock integrality proof above applies verbatim.
In the sole remaining case (\(a\) constant and \(f_4=4\)),
choose true \(g\in F_4\) with \(Bg=B(c^3\odot d)\), possible
since \(BF_4=\sigma P_3\). Then \(d\odot g\in F_6\) is outside
\(V\): on the thirteen dirty clocks its reads are
\(d_i u(c_i)c_i^3\), of multiplier degree five, not at most
four. It vanishes at the living clean slots, so again the
entire \(F_6\) does. The grade-six veto completes the case.

Thus thirteen pools require a **nonzero exceptional pool**
and **one or two actual raw stages**. This does not exclude
those exceptional cases or the twelve-pool chart.

## Exactly twelve rational pools are necessary

Keep the preceding real aligned width-nineteen rank-two rational
assumptions with \(Bd\ne0\). Suppose there are thirteen pools. We now
have one or two raws and a nonzero exceptional pool \(s_*\) at the
root \(y_*\) of \(a\), with \(c_*=1-y_*\). The quadratic fit \(u\)
on living dirties gives the two genuine reads
\[
 \sigma(u(c)-d)=0,\qquad d^{\odot2}-u(c)\odot d\in F_4 .
\]
The first uses \(E_2\subset E_6\); the second is supported on raws.

**Five effective clean nodes.** Two raws leave exactly twelve dirty
and five clean slots. A unique raw is \(\sigma\)-silent, so in that
case \(\sigma(u(c)-d)=u(c_*)s_*=0\) and the exceptional clean clock
is ineffective, among at most six physical clean slots.
In either case four effective nodes would exclude the terminal,
and \(u(1)=0\) is impossible by the signed \(H_4^2\psi\) test above.
Cancellation at 1 then uses two slots. With two raws that leaves
at most three others; with one raw it also leaves a distinct
ineffective \(c_*\) and at most three others. Thus there are five
effective nodes. In the one-raw case \(c_*\) is the single
ineffective slot; it cannot equal the silent terminal's clock,
which would give a second ineffective slot.

**Actual raw correction.** When the five-node hull \(H_5\) and \(u\)
supply both endpoint factors, the earlier \(D_5/132\) argument
applies. At an exact grade-five receiver \(t\) at a nonzero inner
effective clock, a monic 5-integral quadratic mark on \(u(c)-d\)
cannot clear all predecessors (allowing a genuine \(F_4\) pure
correction): the quartic primitive would reduce to \(t^5\ne0\)
after multiplication by 5. If \(BF_5=\sigma aP_3\), all living
clean are such exact readers, and its pure raw kernel is a line
\(L\). The paid \(4+7\) tests give \(BF_4\subseteq\sigma aP_2\).
Thus either \(L\subset F_4\) or \(F_4=dP_2(c)\). In the first case
subtract a raw residual in \(L\) from \(C^2(u(c)-d)\). In the
second, the raw-supported \(d^{\odot2}-u(c)\odot d\) must vanish
by the independent living \(dP_2\) reads. If a raw misfits before
\(t\), take the earliest such raw. Its \(d\)-read is zero, so
its pure \(F_4\) reads vanish. The strict advance of the true
grade-three \(C(u(c)-d)\) gives \(J[Xu](c_j)=0\) there, hence
\(c_j\) is 5-integral by the monic quadratic factor of this
primitive. If every raw misfit is at that clock, the mark
\(X(X-c_j)\) clears them. If none precedes \(t\), use \(X^2\).
The ineffective living \(c_*\) input in the one-raw case already
vanishes since \(u(c_*)=d_i=0\).

**One raw.** All five effective clean slots are \(\sigma\)-silent.
If the origin is raw, the clock marks clear it. A living clean
clock at 0 gives the five-node quartic veto; otherwise the first
two effective clean reads give the same checked \(\epsilon=0\)
minor bank used above. Now suppose the origin is living. Both
endpoints belong to \(uH_5\), since only the root \(c_*\) of \(u\)
could be ineffective. If the invariant core \(U\ne0\), it is the
sole raw axis by \(BU=0\). Then \(BF_5=\sigma aP_3\) by the four
independent \(dP_3\) columns, and the actual raw correction applies.

For \(U=0\), the actual one-spill form is \(F_5=wP_4\), and its
four paid marks in \(W\) make \(Bw\) proportional to \(\sigma\).
Normalize \(Bw=\sigma\). Injectivity of \(B\) on \(F_5\) then
gives the actual \(d=wa(Y)\). The silent raw axis \(e_j\) is pure
\(F_6\) and outside \(V=F_5+CF_5\) by its clock locality, so
\(F_6=V+\mathbb R e_j\) vanishes at every effective living clean
slot, where \(w=0\). They read exactly through grade six.

Write \(r=c_j\), and let \(t\) be the first nonzero effective clean
clock. The true inputs \(C^k(u(c)-d)\), \(k=1,2,3\), cost at most
five and have at most the raw predecessor contributing. Their
exact reads give \(I_k=J[X^ku](t)=Kr^k\). All \(I_k=0\) would
kill the quadratic \(u\) by the three moments with weight
\(s\,ds\) after \(X=ts\). Thus the raw is earlier, \(r\ne0\)
and \(d_j\ne u(r)\). The raw-supported pure vector in the first
display vanishes by injectivity, so \(d_j=0,\ u(r)\ne0\).
As \(u(c_*)=0\), \(a(Y_j)\ne0\) and \(w_j=0\).
The raw reads exactly through grade five by actual \(F_5=wP_4\).
At that row the inputs \(C^k(u(c)-d)\), \(k=1,2\), clear all
predecessors; thus \(J[Xu](r)=J[X^2u](r)=0\).
After scaling, \(u(rs)\) is proportional to \(s^2-6s/5+3/10\).
Then \(I_2-rI_1=0\) gives \(t/r=1\) or \(3/4\), since the
scaled primitive is \(x^2(x-1)^2(4x-3)/20\).
But \(I_3-rI_2=0\) is impossible: its scaled primitive at
those two values is \(1/600\) and \(351/204800\).

**Two raws.** They cannot both be silent: \(u(c_*)=0\) would
make an exceptional living clean slot ineffective among exactly
five effective slots. Each active raw is at \(c_*\). Its weighted
zero read forces \(BF_5=\sigma aP_3\), with equality from the
four independent \(dP_3\) columns. Thus \(L\) is the neutral
line of \(\sigma\) on the two-dimensional raw plane.

If both raws are active, their common clock is \(r=c_*\) and
their neutral line is nonzero on both. So the origin is living
and the clean hull includes both endpoints. If a clean slot
shares \(r\), it is 5-integral and \(X(X-r)\) works. Otherwise
all living clean \(\sigma\)-reads are zero and the raw residual
of \(C^2(u(c)-d)\) lies in \(L\), by \(\sigma(u(c)-d)=0\) and
the common raw clock. Apply the actual correction above.

If only one raw \(j\) is active, \(L\) is the other raw axis.
The raw-supported pure vector in the first display has zero
read at \(j\) by \(\sigma\)-neutrality. Thus \(d_j=0\) or
\(u(c_*)\); a misfit would give \(\sigma(u(c)-d)=u(c_*)s_*\ne0\).
Hence \(j\) fits. The same zero read gives \(u(c_*)\) times the
living exceptional pool equal to zero. There are no active
living peers there: if \(u(c_*)=0\) they would be ineffective,
and otherwise their zero pool would require a repeated clean
clock. If the origin is raw it is \(j\), since the other axis
is pure, and the fit gives \(u(0)=0\). Otherwise the origin is
a clean node. The hull and \(u\) thus supply both endpoints.
Only the silent raw can misfit; the actual correction above
again applies.

This excludes thirteen pools and leaves **exactly twelve nonzero
pools** as necessary in this chart. It does not assert existence
or decide the full rational or unrestricted ERK12 chart.

## Twelve pools cannot have three raw stages

Keep the real width-nineteen rational rank-two chart with genuine
sixth spill and \(Bd=\sigma a(Y)\ne0\). The regular-pool count
and the shared clean floor give at least eleven distinct living
dirties and five living clean slots, leaving at most three
actual raw stages (\(b_i=0\)). If there are three, both counts
are exact and the exceptional pool
\(s_*\ne0\) at the \(a\)-root \(Y=1-c_*\) is necessary.
All five clean slots are distinct and effective, including 1:
four effective clocks exclude the endpoint, cannot have
\(u(1)=0\) by the signed \(H_4^2u/(X-1)\) test, and a terminal
cancellation would use two slots besides the four effective ones.

Write \(g=u(c)-d\in E_2\) with model \(u\), and
\(\Delta=d^{\odot2}-u(c)\odot d\in F_4\) supported on the raws.
Every active raw \(\sigma\)-read is at \(c_*\). There is at least
one: otherwise \(\sigma g=0\) would force \(u(c_*)s_*=0\) at
an effective living exceptional clock. As above this raw read
forces \(BF_5=\sigma aP_3\) by the independent \(dP_3(c)\) columns.
The invariant core \(U\) is killed by \(B\) (no local row in
\(W=\sigma P_4\)); if \(U=0\) the four paid marks of \(Bw\) for
\(F_5=wP_4\) would give weighted rank zero or five, not four.
Thus \(U=F_5\cap\ker B\) is a single-clock raw line, neutral
for \(\sigma\) and zero at the origin anchor. We have
\(F_5=U+dP_3(c)\), \(V=F_5+CF_5=U+dP_4(c)\), and \(V\) meets
the raw plane precisely in \(U\). By the same \(4+7\) pairing
as above, either \(U\subset F_4\) or \(F_4=dP_2(c)\).
In particular \(\Delta\in U\), and \(\Delta=0\) in the latter
case. All living clean reads are exact through grade five
since \(BF_5=\sigma aP_3\).

A sole active raw fits \(u\): neutrality of \(\Delta\) makes
its \(d\)-read either zero or \(u(c_*)\), and a misfit would
give \(\sigma g=u(c_*)s_*\ne0\). Then no living active clean
peer at \(c_*\) can occur: \(\sigma g=0\) makes it ineffective
or requires a zero pool with only one clean slot there.

**Fixed-node tests.** When the five-node clean hull \(H_5\)
and \(u\) supply both endpoint factors, the paid \(H_5P_4\)
tests give the same \(D_5/132=\operatorname{monic}(uH_5/[X(X-1)])\)
as above. Thus \(u\) is quadratic with monic coefficients
integral at 5 (removed roots can be 0 or 1), and each
nonendpoint effective clock reduces to 3. Let \(t\) be the
first nonzero effective clean clock. The earlier quartic veto
applies if a genuine grade-four input with model \(X(X-r)u\),
\(r\) integral at 5, clears before \(t\). If \(t\) reads grade
six exactly, \(C^jg\) for \(j=1,2,3\) along a single remaining
raw clock gives the earlier \(I_2(t)^2=I_1(t)I_3(t)\) veto,
with \(I_j(t)=J[X^ju](t)\). True pure corrections do not
change these models.

**Living origin.** Both endpoints are effective. The neutral
raw plane \(N=\mathcal R\cap\ker\sigma\) is genuine \(F_6\)
(zero anchor and ordinary moments, and \(W\) kills \(N\)).
Thus \(F_6=V+N\) and the clean grades through six are exact.
All active raws share a clock \(r\). If all are active, only
this clock can contribute to \(C^jg\) before \(t\). If just
one is active, it fits, and either the other two raw clocks
agree or \(U\) is one of their literal axes and corrects it.
If exactly two are active and the silent raw has clock
\(s\ne r\), either \(U\) is the silent axis or it is the active
pair's neutral line. The former corrects the silent raw;
in the latter, with no living active exceptional peer,
\(\sigma g=0\) corrects the pair. Each gives the single-clock
veto; so does \(s=r\).

It remains that \(U\) is the active pair's line and \(r\) is
a living clean clock. If the silent raw does not misfit
before \(t\), the grade-four mark \(C(C-rI)g\) gives the quartic
veto. Otherwise \(\Delta\in U\) forces \(d_s=0\) at that raw;
\(F_5=U+dP_3(c)\) reads zero there. The genuine
\(C(C-rI)g\) clears before it, so \(J[X(X-r)u](s)=0\).
Five times this primitive is monic integral at 5 reducing
to \(s^5\), hence \(s\) is integral with zero residue.
Now \(C(C-rI)(C-sI)g\) clears before \(t\). Its exact
grade-six primitive, multiplied by 5, has residue
\(-(\lambda_1+\lambda_2+r+s)t^5\), where the roots
\(\lambda_i\) of monic \(u\) reduce to 3, \(r\) reduces to
0, 1 or 3, and \(s\) to 0. This is nonzero.

**Raw origin with \(\sigma_1\ne0\).** Every active raw has
clock zero. With only the origin active it fits, so \(u(0)=0\).
The two silent raw axes form a pure \(F_6\) plane, giving exact
grade-six clean reads as above. Their clocks agree or \(U\)
corrects one, and the marked single-clock veto applies. With
all three raws active, positive marks kill them. If \(uH_5\)
supplies zero, use the quartic veto; otherwise the first two
nonzero clean grade-five reads give the same previously
checked \(1-X\) two-read gate (only the earlier clean tap
can contribute at the second).

With two active raws, \(U\) is the silent raw axis (the origin
entry is zero and the other active entry is then zero by
neutrality). Either \(u(0)=0\) or \(\sigma g=0\) and \(s_*\ne0\)
force the other active raw to fit by \(\Delta\in U\). In the
latter case the living \(\sigma\)-pool at zero is
\(-\sigma_1\ne0\), so zero is an effective clean clock.
Thus the fixed-node quartic veto is available. If \(U\subset F_4\)
correct \(C^2g\) by the true axis. Otherwise \(F_4=dP_2(c)\)
and \(\Delta=0\). Any preceding nonzero silent misfit then
has \(d\)-read zero, so the strict advance of \(Cg\) there
gives \(J[Xu](r)=0\) at its clock \(r\). Dividing by \(r^2\)
gives a unit-led quadratic at 5, so the mark \(C(C-rI)g\)
works; if no such misfit, \(C^2g\) works.

### Silent raw origin

The genuine \(e_1\in E_6\) has model the shifted Legendre
polynomial \(L=L_6\) (anchor 1 and six zero ordinary moments).
Thus \(F_6=V+\mathbb R(L(c)-e_1)\) by the nonzero terminal
read of the second summand. As in the
[shared localized valuation proof](../erk12-nineteen-aligned-earlier-localized-reconstruction/README.md#the-remaining-two-fits-and-a-shared-two-read-veto),
the literal terminal has model \(42b_{19}F\), \(F=XD_5=XL'/42\).
Its pure difference gives \(F-kL=0\) at each nonterminal
clean node, \(k=1-1/(42b_{19})\). The clean hull times \(P_4\)
puts \(u\prod_{\text{nonterminal clean }t}(X-t)\) in the
degree-six space orthogonal to \(P_4\) for weight \(1-X\).
This room is spanned by the coprime \(F,L\); evaluating
at any nonterminal clean node shows that the product is
proportional to \(F-kL\). Thus \(u\) has degree one or two.

Let \(x,y\) be the first two distinct nonzero clean clocks
in physical order, neither terminal. With one active raw
it fits and \(U\) is the other nonorigin raw axis. With
two active raws their shared clock \(r\) is either a pencil
root (if it has a living active clean peer, necessarily
nonterminal) or their residual is in \(U\) by \(\sigma g=0\).
In the one-active case use \(r\) for the silent raw's clock.
If no nonzero misfit precedes \(x\), including \(r=0\),
or if \(U\subset F_4\) permits correcting the entire
marked raw residual, true \(Cg,C^2g\) give \(I_1(x)=I_2(x)=0\).
Otherwise \(r\ne0\) and either \(r\) is a pencil root from
a living peer or the same calibrated grade-four zero read
of \(A(Cg)\) at the earliest misfitting raw yields \(J[Xu](r)=0\).
Indeed in the latter case \(F_4=dP_2(c)\), \(\Delta=0\),
and the misfit has \(d\)-read zero. The actual grade-four
\(C(C-rI)g\) then clears before \(x\); the actual grade-five
\(C(C-rI)(C-xI)g\) clears before both \(x,y\), including
the preceding clean \(x\), any raw misfit and all zero clocks.
We have obtained either
\[
 I_1(x)=I_2(x)=0, \quad\text{or}\quad
 I_2(x)=rI_1(x),\quad L(x)E(y)=L(y)E(x),\quad
 E(t)=J[X(X-r)(X-x)u](t).
\]
The determinant uses only the paid grade-six \(L\)-trace.

Use one extension of \(v_5\) as in the linked proof and
normalize \(u\) to monic in these scalar tests. In degree
five the pencil \(7F-L\) reduces to \(2(X-3)^5\); with
\(u=X-\lambda\), \(I_1(x)\equiv-3^3/6\ne0\).
For the two-read determinant case, \(r\) reduces to 3 as
a pencil root or to \(3\lambda/2\equiv2\) by its calibrated
equation. Hence \((I_2(x)-rI_1(x))/x^2\equiv x(2r-x)/12\ne0\).

For a sextic pencil \(\bar F=-X(1-2X)^5,\ \bar L=(1-2X)^6\).
Except when \(k\) is integral with \(\bar k=3\), its roots
are all integral: five reduce to 3, with at most one
other residue (scale by \(k\) if nonintegral). In the
determinant case \(r\) is then integral, either a root
or by \(r^2/4+u_1r/3+u_0/2=0\) for \(u=X^2+u_1X+u_0\).
At a unit \(x\), \(x^5/5\) vetoes both first tests. A
nonunit \(x\) is the singleton, \(y\) and both \(u\)-roots
reduce to 3, and \(I_1(x)/x^2\) is a unit. In the determinant
case the first equation gives \(v(x)=1/2\) if \(r=x\)
(compare \(-x^5/20-u_1x^4/12-u_0x^3/6\)); otherwise \(r\)
is a unit and \(v(x)=1/3\) by comparing the unit constant
and \(x^3/5\) after dividing by \(x^2\). The unit \(r\)
has residue 3 or satisfies \(3\bar r^2+\bar r+4=0\), so
never reduces to 4. Consequently \(E(x)\) has positive
valuation but \(v(E(y))=-1\) from the degree-four
coefficient \(u_1-r-x\) of \(E'\). Since \(L(x)\) is a
unit and \(L(y)\) integral, this is impossible.

When \(\bar k=3\), the leader has valuation \(m>0\);
the reciprocal polynomial gives one divergent root \(\rho\)
of valuation \(-m\), and five cluster roots reducing to 3.
The two zero primitives are impossible: if \(u\) is
integral, the \(x^5/5\) term in \(I_2(x)\) dominates;
otherwise \(u=(X-\rho)\psi\), \(\psi=X-\lambda\), and
\(\rho J[X\psi](x)\) dominates \(I_1(x)\) since this
primitive is a unit and \(J[X^2\psi](x)\) integral.
For the determinant case note \(E(x)=I_3(x)-rI_2(x)\).

* If \(u\) is integral, \(r=\rho\): integral \(r\)
  cannot cancel \(x^5/5\), and the raw quadratic
  cannot make \(r\) divergent. At \(x=r\) the \(x^5/20\)
  term dominates, so \(x\) is in the cluster. Since \(I_1(x)\)
  is a unit and \(v(I_2(x))=-1\), we get \(m=1\) and
  \(v(E(x))=-2\). If \(y=\rho\), the degree-five term
  of \(E(y)\) dominates, with valuation \(-7\);
  \(v(L(y))=-6,\ v(L(x))=1\), so the determinant fails.
* If \(u=(X-\rho)\psi\) and \(r\) is integral, \(x,y\)
  are in the cluster. The residue of \(r\) is 3 as a
  pencil root, or 2 by dividing the raw quadratic by
  \(\rho\). The first equation compares the quartic-integrand
  primitive \(J[X^2(X-r)\psi](x)\), valuation \(-1\), and
  \(\rho J[X(X-r)\psi](x)\), with the second primitive a
  unit of residue \(x^3(2r-x)/12\) before multiplication
  by \(\rho\). Thus \(m=1\) and
  \(v(E(x))=-2\) from the term \(-\rho J[X^3\psi](x)\).
* If \(u=(X-\rho)\psi\) and \(r\) is divergent, the
  simple divergent pencil root already belongs to \(u\).
  The raw quadratic forces \(v(r)=-m\) and
  \(\overline{r/\rho}=4/3=3\). The first equation
  balances \(r\rho J[X\psi](x)\) of valuation \(-2m\)
  with \(x^5/5\) of valuation \(-1\) (other terms
  have valuation at least \(-m\)), giving \(m=1/2\).
  In \(E(x)=J[X^4\psi](x)-(\rho+r)J[X^3\psi](x)
  +r\rho J[X^2\psi](x)\), only the middle term
  attains valuation \(-3/2\).

For \(x,y\) in the cluster, the linked Taylor calculation
for \(F-kL\) works at both \(m=1,1/2\): the shifted constant
has valuation 1, the first four coefficients valuation at
least 1, the fifth a unit and the sixth positive valuation.
Thus each cluster displacement from 3 has valuation \(1/5\)
and their fifth-power residual equation gives \(s=v(y-x)>1/5\).
The displayed coefficients of \(L\) in that proof give
\(v(L(x))=1,\ v(L(y)-L(x))=1+s\).
At \(m=1\) the expansion of
\(E'(X)=X(X-r)(X-x)u(X)\) about \(x\) has zero constant
and coefficient valuations at least \(-1\), so
\(v(E(y)-E(x))\ge-2+2s\).
At \(m=1/2\), let \(\delta=v(x-\lambda)>1/5\).
The coefficients of \(Z(x+Z)(x-r+Z)(x-\rho+Z)(x-\lambda+Z)\)
through \(Z^5\) have respective bounds
\(-1+\delta,-1,-1,-1/2,0\).
Integration and multiplication by \(L(x)\) give the lower
bound \(\min(\delta+2s,3s,4s,-1/2+5s,1+6s)\).
In either case \(L(x)(E(y)-E(x))\) has strictly higher
valuation than \((L(y)-L(x))E(x)\), whose valuations
are \(-1+s\) and \(-1/2+s\) respectively. This excludes
the silent raw origin and completes the three-raw case.

The rational rank-two chart with \(Bd\ne0\) therefore
requires twelve pools and **at most two raw stages**.
This does not exclude those placements or other ERK12 charts.

## Two raws require a nonzero invariant forward core

Keep this rational rank-two twelve-pool chart with \(Bd\ne0\).
If \(U=0\), the actual one-escape form is \(F_5=wP_4(c)\),
\(V=wP_5(c)\). The true \(5+6\) pairing puts \(Bw\) and
\(B(C^4w)\) in \(W=\sigma P_4(c)\); comparing their
multipliers on twelve active labels forces \(Bw\) proportional
to \(\sigma\). This multiple is nonzero by \(Bd\ne0\), so
normalize \(Bw=\sigma\). Every raw is \(\sigma\)-silent.
No nonzero element of \(V\) is supported only on raws,
since the weighted head is seen on twelve living labels.

Each nonorigin raw axis \(e_j\in E_6\) kills \(W\) and has
zero anchor and ordinary moments, hence is actual pure
\(F_6\). Two such axes would be independent modulo \(V\),
against the one-dimensional spill. If instead the two
raws include the origin, the other axis gives
\(F_6=V+\mathbb R e_j\), vanishing at the living silent
terminal. But the silent raw origin \(e_1\in E_6\) has
model the shifted Legendre \(L\) as in the preceding
proof; \(L(c)-e_1\in F_6\) reads 1 at the terminal.
Thus **two raw stages require \(U\ne0\)**. This argument
does not exclude one raw or no raws.

## This rational twelve-pool chart needs a nonzero forward core

Keep the real aligned strict width-nineteen ordinary order-twelve
rational rank-two chart with \(Bd\ne0\), \((f_5,f_6)=(5,7)\),
\(W=L_5=\sigma P_4(Y)\) and genuine sixth spill. Suppose \(U=0\).
The preceding argument gives at most one raw, \(Bw=\sigma\),
\(F_5=wP_4(c)\) and \(V=wP_5(c)\). Thus \(B\) is injective
on \(F_5\) by the twelve active labels, and the actual
\(d=wA_0(c)\), where \(A_0(X)=a(1-X)\). Write \(g=u(c)-d\in E_2\)
for the quadratic fit difference and \(I_j(t)=J[X^ju](t)\).

**Weighted fit.** Either \(A_0\) is constant or it divides \(u\).
Indeed, if its root \(r\) has \(u(r)\ne0\), let \(\mu_t,\nu_t\)
be the pools of \(\sigma,\sigma\odot w\). Raws are
\(\sigma\)-silent and regular active peers fit, so \(\sigma g=0\)
gives \(u(r)\mu_r=0\). At regular labels
\(\nu_t=u(t)\mu_t/A_0(t)\). As \(\sigma w=0\), the exceptional
\(\nu_r\) is minus the sum of these regular pools, which is
nonzero: the polynomial part of \(u/A_0\) drops by the zero
moments, and the simple reciprocal moment at \(r\) is nonzero
by the constant nonzero Cauchy numerator of the twelve
nonzero \(\mu\)-pools. But the
[actual rational accessory](#1-two-invariant-gains-and-the-normal-form)
\(\sigma\) lies in **genuine \(L_4\)** and \(w\odot g\in F_7\)
by the true \(5+2\) rooted product. Thus the paid \(4+7\)
pairing gives \(0=\sigma(w\odot g)=u(r)\nu_r\), impossible.
No raw contributes to this read. If \(A_0\) is constant,
then \(C^5d\in V\); pairing it with \(\sigma C^4\in W\)
gives \(\sigma C^9d=0\). At all active slots \(d=u(c)\)
in that case. A quadratic \(u\) would force moment eleven
zero, beyond the moments through ten, contradicting
Vandermonde on twelve nonzero pools.

Every living mismatch (\(g_i\ne0\)) now has \(w_i=0\),
since at an exceptional root \(u=0=d_i\).
The clean rule has at least four distinct effective clocks
by the squared hull times \(u\); in particular there are
two distinct nonzero living mismatches before the terminal.

**One raw with living origin.** The nonorigin raw axis is
pure \(F_6\) outside \(V\) as above, giving exact grade-six
reads at living mismatches. At the first nonzero one \(t\),
the actual grade-at-most-five \(C^jg\), \(j=1,2,3\), thus
give \(I_j(t)=Kr^j\) with one possible raw tap clock \(r\).
If there is no prior nonzero raw misfit, these three
zero moments kill \(u\) by \(\int_0^t X u(X)^2\,dX\).
Otherwise the raw-supported \(\Delta=d^{\odot2}-u(c)\odot d\)
is zero by \(B\)-injectivity; the misfitting raw has \(d=0\),
and is regular because \(u\ne0\) there, so \(w=0\) there.
The true \(Cg,C^2g\) clear before that raw and its grade-five
read gives \(I_1(r)=I_2(r)=0\). This is precisely the earlier
[calibrated one-tap veto](#exactly-twelve-rational-pools-are-necessary):
\(I_2(t)-rI_1(t)=I_3(t)-rI_2(t)=0\) would give \(t/r=1\)
or \(3/4\) and then the nonzero second primitive.

**First two reads in the remaining cases.** With a sole
raw origin or no raws, take the first two distinct nonzero
living mismatch clocks \(x,y\), neither literal terminal.
The actual \(Cg,C^2g\) (grades three and four) clear before
\(x\). The actual \(C(C-xI)g\) (grade four) clears before
\(y\), including every earlier \(x\)-peer and all zero
clocks. The exact grade-five reads give \(I_1(x)=I_2(x)=0\),
\(I_2(y)=xI_1(y)\). Hence by the same two-read calculation,
in monic normalization \(u=X^2-6xX/5+3x^2/10\) and \(y=3x/4\).
Thus \(A_0\) is nonconstant and \(v=u/A_0\) is affine.
Its root \(\lambda\), distinct from \(x,y\), satisfies
\(10(\lambda/x)^2-12(\lambda/x)+3=0\).

**Sole raw origin.** The silent raw origin has model \(L=L_6\);
the actual \(L(c)-e_1\) generates the sixth spill by its
terminal read. With \(D=D_5\), \(F=XD\), \(T=e_{19}\), the
terminal model gives
\[
 F(c)-kL(c)=wQ(c)+T/(42b_{19})-k e_1,\qquad
 k=1-1/(42b_{19}),\quad Q\in P_5 .
\]
Thus \(F-kL\) vanishes at \(x,y\); on the at least eleven
regular living dirty labels \(w\) equals \(v\) up to a
constant, so degree-six comparison gives \(v\mid F-kL\).
Use the same [5-adic pencil reductions](../erk12-nineteen-aligned-earlier-localized-reconstruction/README.md#the-remaining-two-fits-and-a-shared-two-read-veto)
on a splitting field of the actual scalars. Five roots
reduce to 3, with at most one singleton or divergent
root. As \(y/x=3/4\) has residue 2, both clocks are units
and one is the singleton (two nonunit or divergent roots
are impossible). Thus \((\bar x,\bar y)=(3,1)\) or
\((4,3)\), and \(\bar\lambda=3\) because the singleton
was used. But the unit-led reduction of the equation for
\(\lambda/x\) gives \(\overline{\lambda/x}=4\), a contradiction.

**All living: the third read.** Since \(\sigma_1=0\)
by the pure anchor, the actual \(e_1\in E_6\) has model
\(M=42b_1(X-1)D+(1-42b_1)L\). Here \((X-1)D=F(1-X)\)
has integral \(1/42\) and zero moments on \(XP_4\);
the anchor and ordinary moments determine the model.
The true pure packets \(\Phi=F(c)-T/(42b_{19})\),
\(\Psi=M(c)-e_1\) have a nonzero linear combination in \(V\).
Its scalar polynomial \(P=(\alpha X+\beta)D+\gamma L\)
is nonzero (\(F(0)=0,M(0)=1\)), vanishes at \(x,y\), and
is divisible by \(v\) by the same dirty degree comparison.
So \(P(\lambda)=0\).

The actual \(C^3g\) costs grade five. Its grade-six pure
advance difference \(A(C^3g)-I_3(c)\) at \(x,y\) has
negative values \(I_3(x)\) and \(I_3(y)-x^2I_1(y)\):
strictness clears before \(x\), and before \(y\) all
surviving taps are at \(x\), where \(C^3g=x^2 Cg\).
These two positive-sign expressions are
\(x^6/600\) and \(351x^6/204800\) in the monic
normalization. Since \(V\) vanishes at both receivers
and \(F_6/V\) is a line, \(\Phi\) has that same trace
ratio, giving \(F(y)=(1053/1024)F(x)\) without division
by \(F(x)\) or a tap.

Extend \(v_{13}\) to the actual coefficients and roots.
The denominator 1024 is a unit. Dividing the last equality
by \(x\ne0\), the polynomial \(sD(sx)-(1053/1024)D(x)\),
\(s=3/4\), has unit leader at 13 and reduces to \(sD(sx)\).
Thus \(x,y\) are integral and \(D(\bar y)=0\), so both
are units. The ratio \(\delta=\lambda/x\) is integral
by its quadratic. Since \(\bar x=10\bar y\) and
\(\bar\lambda=10\bar y\bar\delta\), the following exact
remainders on the three irreducible factors of \(D/2\)
modulo 13 suffice:
\[
\begin{array}{c|ccc}
 &X+6&X^2+4X+6&X^2-6X-2\\ \hline
 L(X)&-6&3-6X&6X-3\\
 D(10X)&-2&-2X-2&-6\\
 \operatorname{Res}_Z(D(10XZ),10Z^2-12Z+3)&-6&-4X&2X-1
\end{array}
\]
The last row follows by reducing \(D(10XZ)\) to \(A+BZ\)
using \(Z^2=9Z+1\), and taking \(10^5(A^2+9AB-B^2)\).
Thus \(L(\bar y),D(\bar x),D(\bar\lambda)\ne0\).
Scale \((\alpha,\beta,\gamma)\) by a coefficient of
minimum valuation. Now \(P(y)=0\) forces \(\bar\gamma=0\),
and \(P(x)=P(\lambda)=0\) makes the remaining line
zero (the residues are distinct since \(\bar\delta\ne1\)).
This contradicts the normalization and excludes the
all-living case as well.

The actual invariant core \(U\) is therefore nonzero
in this rational twelve-pool chart with \(Bd\ne0\).
In particular there is at least one raw, since \(BU=0\)
by genuine weighted localization (no nonzero clock-local
row in \(\sigma P_4\) on twelve active labels). Other
rational and localized charts are not covered here.
