# Endpoint-fitted exits in the remaining all-live ERK12 chart

**Result.** For a real all-live width-eighteen candidate, the
[earlier equality branches](../erk12-eighteen-rank-fifteen-exit/README.md)
leave \(b^\top A=b^\top Y,\ \dim L_5=5,\ h\parallel Bd\),
and \(E_8,E_9\) of ranks 16 and 17, respectively.
This packet excludes the entire \(r=4\) case and the \(r=3\)
case with \(F_3\not\subset U\). At \(r=3,F_3=U\), its two
actual literal mask pairs must occupy physical coordinates
\(2,3,16,17\), with one pair member at each end.
The remaining all-live alternatives are \(r=2,f_4=4\) or
this last rank-four and two-mask \(r=3\) case.
No zero-weight tableau is considered here.

Use \(B=\operatorname{diag}(b)\), \(d=Ac-c^2/2\), and the
true head representation \(F_5=U+wP_{r-1}(c)\),
\(F_6=U+wP_r(c)\), where \(r=5-\dim U\).
The current width chart has
\(\operatorname{Ann}(E_6)=BF_5\), \(L_3=BF_3=\operatorname{Ann}(E_8)\),
and \(f_3=2\). The full \(\operatorname{Ann}(E_6)\) has
no clock eigenrows except \(BU\): a nonzero head polynomial
of degree \(r-1\) cannot be confined to one of at least
\(r+1\) effective marks.
At these exact ranks the true endpoint pair of the
[weighted-fibre detector](../erk12-eighteen-weighted-fibre-detector/README.md)
gives
\[
  T=e_{18}-e_1\in E_5,\quad D(c)=T+u_f+wq(c),\quad
     u_f\in U,\ \deg q\le r-1,\quad
  D=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
In the preceding source the signs of the pure terms can
be the opposite; we use this sign convention for
\(u_f,q\). This is a genuine model \(D\) on \(T\),
not a synthesized higher model. In particular both
\(U,w\) vanish at literal origin and terminal, and
\(c_1=0,c_{18}=1\).

The previously checked
[fixed factor gate](../erk12-eighteen-six-pure-surplus/README.md)
is available here as plain scalar data: if \(P\mid D\)
is nonzero of degree at most four, then
\(J[XP](x)\ne0\) at any nonzero omitted root \(x\)
of \(D\), or at \(x=1\).
There is no reliance on the six-pure chart for the
scalar result. Constants follow immediately.
The prime 181 split checks the other factors;
\(P(0)\ne0\) automatically as \(D(0)\ne0\).

## 1. Eliminate the one-dimensional core

Here \(r=4,\dim U=1\). The
[quadratic-head case](../erk12-eighteen-tight-reverse-all-live/README.md#1-the-original-quadratic-defect-is-itself-a-head)
already excludes \(d\) escaping \(U\), using the present
genuine terminal marker (it does not otherwise need
minimal backward rank). Thus \(d\in U\).
It is supported at the one actual clock
\(\theta=c_2\ne0\). The supported square \(d^2\in F_4\)
has no head, since its projected degree at most two
cannot isolate one effective label; hence \(d^2\)
is proportional to \(d\). Normalize \(d=d_2 s\),
with \(s\) the actual dirty support indicator and
\(d_2=-\theta^2/2\ne0\).
Let \(v=As\), so \(F_3=\langle s,v\rangle\)
and \(v\notin U\) by genuine cubic growth.
The paid original pairing \(Bs\in\operatorname{Ann}(E_9)\)
makes \(B(sv)\) kill \(E_6\) through the actual
product by \(v\) of grade three. It is localized
on \(\theta\), so proportional to \(Bs\). Its
physical row-2 value is zero, whence \(v=0\)
on the whole dirty support.

Choose the actual head gauge with \(w_2=0\), possible
by subtraction of \(s\).
Then \(v=wR(c)\) with a nonzero \(\deg R\le1\):
the two paid clock shifts of the genuine cubic \(v\)
give the degree bound, and its potential \(s\)
coefficient is zero at row 2.
Likewise its actual square \(v^2\in F_6\) is
\(wP(c)\), \(\deg P\le4\), with zero \(s\)
coefficient by row 2. On every actual head read,
including a possible root of \(R\),
\[
                              w R(c)^2=P(c).
\]
Off the dirty support, where \(w\ne0\), \(T=0\)
and \(D(c)=w q(c)\).
The endpoint rows themselves have \(w=0\).
The exact weighted detector gives at least nine
effective head labels; discarding the one core
clock still leaves at least eight. Thus
\[
                             D R^2=P q                            \tag{1}
\]
is a true polynomial identity of degree at most seven.
Both \(P,q\) are nonzero.

If \(R\) is constant, this gives the fitted read \(w\)
and the degree-at-most-four nonzero model \(P/R^2\mid D\).
Otherwise normalize \(R\) to be monic affine (rescale
\(v,P\) consistently), with root \(\rho\). Set
\(s_0=\operatorname{ord}_R D\in\{0,1\}\),
\(a=\operatorname{ord}_R P\), \(c_0=\operatorname{ord}_R q\);
then \(a+c_0=s_0+2\).
If \(a\le s_0\) take the actual head read \(wR^2\)
fitted by \(P\mid D\).
If \(a=s_0+1\), then \(c_0=1\) and take \(wR\)
fitted by \(P/R\mid D\). On an off-dirt \(R\)-root
head with \(s_0=0\), the true relation \(D=w q\)
would say \(D(\rho)=0\), so there is no such head.
If \(s_0=1\) the selected polynomial itself vanishes
at the root. If \(a=s_0+2\), then \(c_0=0\) and
take \(w\) fitted by \(P/R^2\mid D\); at the root
use \(q(\rho)\ne0\) in the actual \(D=wq\).
These cases exhaust (1). In all cases the selected
read \(f_{\rm act}\) and its first clock multiple
are actual \(F_5\) pures, since \(wP_3(c)\) is
genuinely through grade five.

If \(w\) is nonconstant on the dirty support, then
\(R(\theta)=0\) (because \(v=0\) there) and
\(q(\theta)=0\) (compare the actual \(D(c)-T\)
on two different \(w\) readings there).
In that situation the selected read above necessarily
contains a positive \(R\) factor and vanishes on
the dirt. If \(w\) is constant on the dirt it is
already zero there by its gauge. Thus every selected
read has zero true dirty support, without assuming
two dirty rows instead of three.

Write \(P_f\mid D\) for the selected scalar factor.
The genuine input \(C(P_f(c)-f_{\rm act})\),
with its dirt read \(c_2 P_f(c_2)\) subtracted
by the real \(s\), has grade at most five and
nonzero model \(XP_f\). It is not numerically
zero by actual grade-five separation.
At the first nonzero read it is off the dirt,
off the head and of clock \(x\ne0\);
the entire \(F_6\) vanishes there.
The literal \(D-T\) relation shows either
\(D(x)=0\), or that this is the physical terminal
at clock 1. Also \(P_f(x)\ne0\).
Strictness gives zero primitive, contradicting
the fixed factor gate. This closes \(r=4\)
for either quartic rank.

## 2. Eliminate \(r=3\) with a genuine cubic head

Suppose \(r=3,\dim U=2,\ F_3\not\subset U\).
The three paid clock lifts put \(d\in U\).
If \(d\) had two or more dirty labels then
\(F_3=\langle d,Cd\rangle\subset U\) by
\(f_3=2\), impossible. Hence \(d\) has
one dirty numerical clock \(\theta=c_2\),
and the genuine \(v=Ad\) escapes \(U\).
Its twice-clock-shift comparison through
grade five makes it a constant nonzero head.
Use \(w=v\), which is an actual grade-three
vector (no core clearing is assumed at this point).
In \(F_6\), write \(v^2=u_2+v P(c)\) with
\(\deg P\le3,\ u_2\in U\).

Outside the support of the whole \(U\), at a
nonzero head read, \(P(c)=v\) and \(D(c)=v q(c)\).
The two actual endpoint rows never have a head
read. There are at least ten effective head
labels in this \(r=3\) branch by the earlier
low-label exit; \(U\) occupies at most two
numerical labels, leaving at least eight here.
In degree at most five this proves
\[
                               D=P q .                            \tag{2}
\]
In particular \(\deg P=3,\deg q=2\),
and all roots are simple and distinct between
these factors.

At a label \(\xi\) with \(q(\xi)\ne0\),
the contrast \(P(c)-v\), outside the actual
endpoint coordinates, is a genuine member of
the localized \(U_\xi\) as a numerical read,
by the physical \(D-T\) equation and (2).
It can be subtracted by that actual core member
through grade five. At a root of \(q\) with
\(U_\xi=0\), the actual \(v^2=v P(\xi)\) holds:
it either fits the factor or has \(v=0\), which
is a true off-head coordinate.

Only roots of \(q\) that support \(U\) can thus
cause further read problems. At most one of
them needs a scalar mask. If there is just
one such label, use it directly. If there
are two, the two-dimensional core is split
over those distinct clocks, one of them the
dirty \(\theta\) and with rank one there.
The same localized-square proof as in §1
makes \(d=d_2 s\) on \(\theta\).
The actual \(B(sv)\) test through grade six
gives \(sv\in U_\theta=Ks\), zero at physical
row 2 and hence on the dirt. On same-clock
peers not in its dirty support, \(U\) is zero,
so the pointwise \(v^2=vP\) test applies
even there. Thus at \(\theta\) subtract the
uniform dirt read by \(s\), rather than
masking that label. Only the other root of
\(q\) needs the mask. This separates a full
physical dirty block from all its possible
clean-clock peers.

Let \(M=1\) if there is no remaining label
to mask, or \(M=X-\xi\) for that one root.
Then \(P_f=MP\) is a nonzero factor of \(D\)
of degree at most four.
The genuine contrast \(C M(c)(P(c)-v)\)
has model \(XP_f\) and grade at most five:
here \(v\) is cubic and the scalar degree
is at most five. Do the preceding local
corrections at the unmasked core labels
by true members of \(U\subset F_5\).
The result is not numerically zero by
true separation, and its first nonzero
row is off head and core, or the actual
terminal. It has nonzero clock by the
explicit factor \(X\). Off the physical
terminal, \(D(x)=0\) by the \(D-T\)
equation there, and \(P_f(x)\ne0\).
All grade-six pures vanish there.
Strictness gives the same forbidden \(J[XP_f](x)\).
This closes every genuine cubic-head case
at \(r=3\). In particular \(f_4=3\) cannot
remain at \(r=3\), since then \(F_3=U\)
would be invariant and its outgoing
Hermite gain would require \(f_4\ge4\).

## 3. The rank-four two-mask survivor has a forced literal placement

Here \(r=3,f_4=4,F_3=U\).
The actual span \(F_4=U+wP_1\) follows
by one clock comparison and dimension.
Since \(BF_4\) kills \(E_7\), strict numerical
growth from \(E_6\) makes \(\dim E_7=14\)
and \(\operatorname{Ann}(E_7)=BF_4\).
The terminal-zero clock span of \(F_6\)
has rank seven and is disjoint from \(P_6\)
by both endpoint factors and five paid
moments. It fills
\(E_7=P_6(c)+U+wP_4(c)\).
Thus its terminal-zero grade-seven pure
vectors have no scalar leakage: any scalar
part of degree at most six, with both
endpoint zeros and those same five moments,
is zero.

Products of a localized \(U\) direction
with any \(U\) direction lie in \(U\)
already by the genuine grade-six products
(\(U=F_3\)); the head cannot isolate
one of the effective marks. The same
localization argument applies to the
grade-seven product of such a direction
with \(w\in F_4\), using the preceding
terminal-zero leakage statement.
Thus \(U\) is a pointwise algebra and
its two actual disjoint mask indicators
can clear the head from their support.
On either physical mask the whole \(E_6\)
has identical reads, and its own local
annihilator is one-dimensional
(\(BU\) within that support).
It has at most two physical members,
and \(b^\top s=0\) and all-live give
exactly two with opposite weights.

Since each true mask indicator is
through grade three, the two members
of a mask have identical \(E_8\) reads.
The difference of their \(A\) rows lies
in the actual \(\operatorname{Ann}(E_7)=BF_4\).
If this difference has zero head component
there, the difference itself is in \(BU\)
and kills \(E_8\), hence those two rows
agree through \(E_9\) as well. That uses
both \(A E_8\) and clock/products:
\(E_9\) is spanned by the lower bank,
\(A E_8\), and root products of smaller
grades. All those lower products have
matching reads at the pair already.
The \(E_9\) annihilator is just \(Bd\).
If \(d\) uses both masks, neither
single contrast is proportional to
\(Bd\), so both differences have a
nonzero head component. If \(d\) uses
only one mask, the other difference
has nonzero head. Any such difference
of rows has physical support before
the later member of its pair; its
nonzero head polynomial of degree
at most one cannot miss more than
one effective head label there.

In the true original beginning, physical
row 2 is a dirty mask member. Row 3
cannot be outside both masks: only
the origin and this one dirty read
precede it, and \(Ad\in F_3=U\)
makes its tap into that single nonzero
dirt vanish. The true quadratic formula
then makes its clock zero and its
row a literal duplicate of origin.
Nor can it be a second member of
the same pair. If \(d\) uses both
masks, this would give a required
nonzero head difference supported
before row 3 where \(w\) is zero.
If \(d\) uses just this pair, it also
contains physical row 17: \(h\parallel Bd\)
and the genuine \(b_{18}A_{18,17}\ne0\)
make \(1-c_{17}\ne0\) by \(bA=bY\),
so the reflected quadratic defect is
nonzero there. Therefore row 3 is
the other mask's first member.

The same proof applies in the weighted
reverse physical chronology. This is an
actual ordinary order-twelve reverse in
this rank-four branch, by the previously
proved mixed testing theorem. Its
\(F_3,F_4,F_5\) are included in the original
ones by that proof. The forward and reverse
\(F_5\) both have rank five, so their invariant
core and cleared head gauge are the same.
The lower dimensions also coincide:
reverse cubic rank is at least two,
and its invariant cubic \(U\) forces
quartic rank at least four. The reverse
\(E_7\) also has the same full annihilator
\(BF_4\), since its true \(E_6\) rank is
thirteen and the quartic cap is fourteen.
Its rank-sixteen \(E_8\) and rank-seventeen
\(E_9\) follow from the already established
all-live equality deductions in both
directions. The quadratic reverse defect
is proportional to \(d\), so physical
17 is its first dirty mask member. Its
next member, physical 16, must belong to
the other pair by the same argument.
Thus the four supported positions are
exactly \(2,3,16,17\). No numerical
separation of the clocks of the two
different groups is assumed.
