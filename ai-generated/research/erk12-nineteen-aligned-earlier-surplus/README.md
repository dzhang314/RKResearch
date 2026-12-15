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
