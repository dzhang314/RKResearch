# Exact last-two scored clocks in the different-clock four-peer residual

**Result.** Retain the
[four-peer fixed-cubic residual](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md)
of the original protected real width-nineteen
ordinary ERK12 nonneutral \(r=4,q=3\) full
spread with \(w=Ad\) escaping and actual
\((\dim L_4,\dim L_5)=(4,5)\).
Assume the protected \(\kappa=c_{18}\) differs
from the later positive fixed failure's clock
\(a\). Then the original one-clock adjoint
\(h=2bYA-bY^2\) is supported on **one actual
amplitude of \(w\)** at its own clock.
The resulting exact two marked primitive
equations determine the \(w\)-ratio of the
last two distinct scored nonzero reflected
clocks of \(\widehat b=b+h/(1-\kappa)^2\).
In the binary zero-\(w\) case at the second
distinct score, the last score's clock is
also fixed to a genuine nonfixed ratio.
These are necessary original-row restrictions,
not a complete exclusion of any unspecified
same-clock or many-rank case.

## 1. The actual protected adjoint sees one \(w\) amplitude

Use true grade (size minus one),
\(C=\operatorname{diag}(c),\,Y=I-C\),
\(B=\operatorname{diag}(b)\), and the original
identities \(F=QP\), \(w^2=P(c)w+U_1\),
\(U=\langle d,u_*,Cu_*\rangle\), \(Bw=sT\bmod K\).
Here \(P,Q\) are the complementary fixed cubics
and \(T\ne0\) is a constant.
The four-peer result gives
\[
  E_9=\ker h,\qquad
  \operatorname{Ann}(E_8)=\langle h,Bw\rangle,\qquad
  hY=\eta h,\quad \eta=1-\kappa\ne0,\quad
  h_{18}=-b_{18}\eta^2\ne0 .
\]
One localized line of \(K\) is already used
on the mismatched block at \(a\), so the
other-clock part \(K^\kappa\) is exactly the
line of \(h\).
The genuine \(d\)-block splits as in the
four-peer argument, with \(w\) constant there
(in fact zero since \(w_2=0\) and the true
\(dw\) is proportional to \(d\)).
Thus if \(h\) sees the dirty block it is
within that single amplitude, done.
Otherwise consider only its actual nondirty
block at \(\kappa\).
This block has at most one pure accessory
line beyond \(w\) by the actual
\(U=\langle d,u_*,Cu_*\rangle\).
Its local feature dimension is at most
three, and its local redundancy exactly one,
so there are at most four actual such peers.

The true products \(w^2,w^3\) have grades six
and nine. Thus \(h\) kills \(1,w,w^2,w^3\).
Vandermonde on the at most four **distinct
actual amplitudes** makes the \(h\)-pool
zero separately at each amplitude.
If the actual square correction \(U_1\)
is nonzero on the nondirty block, its
accessory line is \(w^2-P(\kappa)w\), so
each such amplitude restriction of \(h\)
kills the whole local \(1,w,w^2\) carrier.
If the correction is zero there, \(w=0\)
or \(P(\kappa)\) pointwise. When
\(P(\kappa)=0\) this is just one amplitude.
Otherwise the true \(h u_*=h(wu_*)=0\)
at grades five and eight give zero
accessory pairings separately on
the \(w=P(\kappa)\) group and the
\(w=0\) group. Hence the restriction
to each amplitude again kills its
actual \(1,w,u_*\) carrier.
Any inactive accessory is included
by zero \(u_*\)-read. The disjoint
amplitude restrictions in either
case are actual rows in the rank-one
\(K^\kappa\); at most one can be
nonzero. The \(18\)-read identifies
it as the amplitude \(w_{18}\).
Thus, pointwise on the original
full width,
\[
                       h\,\operatorname{diag}(w)=w_{18}h .
                                                               \tag{1}
\]

## 2. Two original marked equations

The actual \(g=hA\) is a genuine
\(\operatorname{Ann}(E_8)\) row
by its grade. Its \(18\)-read is
zero by strictness, so the
coefficient of \(h\) in its
expression in \(\langle Bw,h\rangle\)
is forced:
\[
                  g=\lambda(Bw+w_{18}h/\eta^2).
\]
By (1) the right side is exactly
\(\lambda\widehat b\,\operatorname{diag}(w)\)
for \(\widehat b=b+h/\eta^2\).
Its scalar moments are the original
ordinary ones, since \(h\) is a single
clock with \(h\mathbf1=0\).

The true definition of \(h\) gives
\[
                \widehat bY A-\widehat bY^2/2=g/\eta .
\]
In particular \(\lambda\ne0\): if
it were zero, on the last nonzero
\(\widehat bY\)-read the strict left
advance would be zero while the
right primitive there is nonzero.
There is such a read by the genuine
reflected scalar moment of degree one.

The true third Fubini defect
\(bY^2 A-bY^3/3\) also lies in the
same rank-two annihilator. Its measured
\(18\)-read is \(-b_{18}\eta^3/3\):
the only later row is the unit terminal
with zero \(Y\)-mark. Hence this defect
is \(\eta h/3+\sigma g\) for a real
\(\sigma\). For \(\widehat b\) the
defect instead equals \((1+\sigma)g\),
using \(hY=\eta h\).
Put \(\alpha=\lambda/\eta\ne0\) and
\(\gamma=\eta(1+\sigma)\).
The two pointwise identities on
the original entire tableau are
\[
 \begin{split}
 \widehat bY A&=\widehat bY^2/2+
                         \alpha\widehat b\,\operatorname{diag}(w),\\
 \widehat bY(Y-\gamma I) A
                   &=\widehat b(Y^3/3-\gamma Y^2/2).
 \end{split}                                                 \tag{2}
\]
They assert no ordinary order for a
tableau with output \(\widehat b\).

There is a useful exact local
simplification at **nonunit** scored
rows whose clock \(\xi\) has \(Q(\xi)\ne0\):
\[
          \widehat b_i\ne0,\quad Y_i\ne0,\quad Q(c_i)\ne0
                          \quad\Longrightarrow\quad w_i=P(c_i).
                                                               \tag{3}
\]
Indeed \(g_0=P(c)-w\) at this original
nonunit clock belongs to \(U^\xi\)
by \(Q(c)g_0=e_{19}+U_0\),
so \(B g_0^\xi\) lies in the actual
\(K^\xi\). At every clock other
than \(a,\kappa\), \(K^\xi=0\)
by the original rank budget;
and \(Q(a)=0\), outside this claim.
At \(\kappa\), \(B g_0^\kappa\)
is proportional to \(h\), with
coefficient \(-g_{0,18}/\eta^2\)
by the protected literal \(18\)-read.
The value \(g_0=P(\kappa)-w\)
is constant on the support of \(h\)
by (1), so the move from \(b\)
to \(\widehat b\) cancels that
proportional row exactly.
This proves (3) even when the
actual \(U\) values on that clock
are not individually zero.

## 3. Exact latest distinct score chronology

The actual \(\widehat b\) has
at least six distinct scored
nonzero reflected clocks, by the
true ordinary scalar test
\(X\prod_d(X-d)^2\) with at most five
such \(d\). Let \(i\) be its latest
nonzero scored nonzero clock \(u=Y_i\),
and \(j\) the latest such score at
a clock \(v=Y_j\ne u\); both are
physical indices at most 17, since
\(\widehat b_{18}=0\) and the literal
terminal mark is zero.
The second equation of (2) at
\(i\) gives \(\gamma=2u/3\), and
the first gives
\(\alpha w_i=-u^2/2\).
Every scored peer at \(u\) after
\(j\) has this same \(w_i\)-value:
all later nonzero marked scores
then have clock \(u\), and the
second equation forces the first
advance to be zero at that actual
\(u\)-read.

At \(j\) the only later nonzero
reflected score clock is \(u\),
so multiplying its first advancing
read by \(u-\gamma=u/3\) gives
its second advancing read. Thus
\[
                       \frac{w_j}{w_i}
                            =(v/u)^2(3-2v/u).               \tag{4}
\]
This is a statement about the
latest **physical** peer at \(v\)
in this comparison, not all
earlier peers at that clock.

If both of these actual scored
clocks correspond to roots with
\(Q\ne0\), (3) replaces both
\(w\)-values by the literal
fixed complementary cubic,
giving the exact necessary
\[
 u^3P(1-v)-P(1-u)(3uv^2-2v^3)=0 .
\]
For a given actual \(u\) this is
a nonzero polynomial in \(v\)
of degree at most three (its
constant term is \(u^3P(1)\ne0\));
one root is \(v=u\), which is
already excluded. Thus it yields
at most two remaining clock
candidates in this scope.

If instead the actual scored
zero-\(w\) peer of the binary
later-failure block at \(a\)
is the \(j\)-read, then
\(v=1-a\) is fixed and (4)
requires \(u=2v/3\).
It is genuinely nonfixed and
nonunit: \(0<u<1\), and
[replay.py](replay.py) checks
\(D_5(2v/3)\ne0\) at all five
fixed reflected interiors, with
products 375 modulo 479 and
1068 modulo 1373.
At each split prime the five
distinct fixed roots and the
denominator 3 are units where
needed, so original vanishing
would reduce to a checked zero.
Thus the \(i\)-row in this
subcase has its actual nonzero
\(w_i=P(1-2v/3)\) and \(\alpha\)
is fixed by the literal last
read. An original raw row at the
later failure clock has
\(b_j=\widehat b_j=0\) and
\(hA e_j=0\) in this
different-clock chart.
Consequently the three ordinary
advancing reads
\(\widehat b A e_j,\widehat bY A e_j,
\widehat bY^2 A e_j\) all vanish
by alignment and (2).
These are further necessary
constraints, not a deletion or
an exclusion of all later
four-peer chronologies.

This is written exact original
row algebra with the small
standalone fixed-ratio guard.
The shared-\(\kappa\) case,
the larger localized ranks,
and the unrestricted stage
bound are separate.
