# Removing larger pure-surplus architectures at width eighteen for ERK12

**Scope.** Work over the reals with an actual strict eighteen-stage
tableau of ordinary rooted order at least twelve. This proof makes
no assumption on which output weights vanish. Suppose \(f_5=6\)
(the only way \(f_5>5\)). Below \(r=6-\dim U\) is the head length
of the actual degree-five pure space. Then:
* \(2\le r\le4\), and \(F_3\subset U\);
* \(f_4=5\) is impossible for all these \(r\);
* \(r=4\) is impossible for every \(f_4\);
* at \(r=3\), \(f_4=3\) and the \(f_4=4\) case with two
  independent quartic heads modulo \(U\) are impossible.

Thus this packet leaves \(r=2,f_4\le4\), or \(r=3,f_4=4\)
with a single quartic head, in the \(f_5=6\) case.
It does not claim the unrestricted nineteenth-stage floor
or settle tableaux with \(f_5=5\).

The notation \(E_j,F_j,L_j\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and grade = rooted size minus one is that of the
[paid floor](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md).
All scalar primitives \(J\) start at zero and are formal
polynomial operations.

## 1. The full sharp terminal chart survives one extra pure dimension

The [ghost rank ingress](../erk12-eighteen-pure-ghost-ingress/README.md)
gives \(f_6=7\), \(\dim E_6=14\), \(\dim L_5=4\).
Thus \(L_j\) has exact rank \(j-1\) for \(1\le j\le5\),
\(bA=bY\), and \(L_5=\operatorname{Ann}(E_6)\).
The last physical weight is nonzero by the previous floor.
It follows that \(c_{18}=1\) and \(e_{18}\in E_6\),
since all \(L_5\) rows really vanish on the terminal.
Products with \(e_{18}\) make \(F_5\) terminal-zero.
The Hermite gain rules out its clock invariance, so
\(F_6=F_5+CF_5\) is terminal-zero too. Write
\[
 F_5=U+wP_{r-1}(c),\qquad F_6=U+wP_r(c),\qquad
                      r=6-\dim U ,
\]
where \(U\) is the largest invariant subspace and the head
is chosen in a diagonal complement. Its outgoing degree-five
Hermite gain gives \(r\ge2\). If \(F_6\) were invariant,
the degree-six gain gives \(f_7\ge10\). Since
\(P_6(c)\cap F_7\) has dimension at most one (true origin
plus five fixed moments), \(E_7\) would then have rank
at least sixteen. Its exact backward cap from \(L_4\)
is fifteen. Thus \(F_6+CF_6\) has rank eight.

The old sharp-width terminal-bank proof now gives, with the
literal dimensions displayed here,
\[
 E_j=P_6(c)\oplus U\oplus w P_{r+j-6}(c)
                          \quad(7\le j\le10).                 \tag{1}
\]
For \(j=7\), the eight-dimensional pure \(C\)-advance
vanishes at the actual origin and terminal. A scalar
degree-six polynomial in it has both endpoint factors;
five remaining affordable moment tests make it zero.
This saturates the backward cap 15. At \(j=7,8\) the
exact backward full annihilators \(L_{11-j}\)
are noninvariant by the paid outgoing Hermite gain
(two dimensions required, one available). At \(j=9\)
the noninvariance of \(L_2=\langle h\rangle\),
\(h=2bYA-bY^2\), is the
[old reverse rank-one chronology](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md):
its hypotheses are \(bA=bY\), exact ranks \(1,2,3,4\)
of \(L_2,\ldots,L_5\), and the ordinary scalar moments,
not the width or nonzero earlier weights.
Consequently the \(C\)-advance adds the next direction
each time, saturating ranks 16,17,18. The terminal
model is
\[
              f=XD,\qquad
              D=132X^5-330X^4+300X^3-120X^2+20X-1,
\]
from the anchored terminal moments. The actual zero
\((C-1)e_{18}\) puts \((X-1)f\) in the grade-seven
pure \(C\)-advance. Hence the next clock power of \(P_6(c)\)
can be eliminated without changing (1), exactly as at
old width seventeen. The scalar intersections are direct
because (1) is obtained by spanning spaces of the specified
actual ranks. In particular there are at least \(r+5\)
effective labels.

For later comparisons, the formal evaluation using
\(P_{10}+U+wP_{r+4}\) has a four-dimensional kernel:
its written formal dimension is \(22\), while the
actual \(E_{10}\) has dimension 18. The four permitted
shifts of the actual scalar relation \((X-1)f\) have
different scalar leading degrees, so generate the entire
kernel. Thus in any true equality of representations
through this measured room, the scalar components agree
modulo \((X-1)f\). This statement is not scalar-model
separation at grades above six.

For a terminal-zero pure in \(F_8\), its scalar component
of (1) is proportional to
\(H_8=X(1-X)D_4\), where \(D_j\) now denotes the monic
degree-\(j\) Jacobi polynomial for weight \(X(1-X)\).
Indeed both endpoint factors and four fixed moments are
paid; \(D_5\) is proportional to \(D\).
Two consecutive actual \(C\)-shifts both in this
grade-eight pure room have zero such leakage by
comparison modulo \((X-1)f\) in \(E_9\):
\(X D_4\) has a nonzero \(D_3\) coefficient modulo \(D_5\).
The coefficient is a ratio of nonzero fixed Jacobi
norms. The polynomials \(D_4,D_5\) are coprime by the
same three-term recurrence (or the explicit small
centered check in the paid floor).

We will also use this extension: a **clock-localized**
terminal-zero pure \(z\) genuinely through grade nine
lies in \(U\). In (1) its scalar part is then
\(X(1-X)G\) with \(G\in\langle D_3,D_4\rangle\)
by the three grade-nine moments. If its clock is \(\xi\),
the actual relation \(Cz=\xi z\) compared in \(E_{10}\)
says \(D_5\mid(X-\xi)G\).
If \(G\ne0\), this forces \(\xi\) to be a root of \(D_5\)
and \(G\) proportional to \(T=D_5/(X-\xi)\).
But \(T\) has nonzero zeroth Jacobi moment:
\[
 \int_0^1 X(1-X)T^2
   =T(\xi)\int_0^1 X(1-X)T\ne0 .
\]
The equality follows by writing the difference as \(D_5\)
times a polynomial of degree at most three; its left
side is positive. This contradicts the \(D_3,D_4\) plane.
With zero leakage, the head coefficient of degree at most
\(r+3\) cannot be supported at one of the at least \(r+5\)
effective labels. Thus \(z\in U\). This uses reality only
for a fixed Jacobi norm, which can alternatively be checked
in the rational algebra of its simple roots.

## 2. Low-degree multipliers and a one-primitive fixed factor gate

Here the old sharp-width **mixed** grade-two and grade-three
exits apply without modification of a rank or clock hypothesis.
For a grade-two pure \(d=Ac-c^2/2\) the products with the
whole grade-five head are in the actual terminal-zero \(F_7\)
bank of (1), with no leakage by its fixed moments. A localized
\(U\) component multiplied by \(d\) stays in \(U\) because
its head cannot isolate a single one of the effective marks.
Comparing the successive head shifts of \(dw\) gives a
quadratic-or-lower fit of \(d\) on the gauge-corrected head.
The causal quotient proof with the corrected inputs
\(X(P-d),X^2(P-d),X^3(P-d)\) now gives three independent
primitives at a true nonzero mismatch, all through grade
six after advance. Thus \(d\in U\).

For \(v\in F_3\) use the actual products \(vF_5\) through
eight and the two-shift leakage argument in (1). It
gives the known fit of degree at most three, and \(U\)
is preserved by the actual \(v\)-multiplier by localized
products. The [mixed cubic exit at sharp width](../../lower-bounds/proof-dependencies/pass0045_q6_even.md#2-prefix-contrast-with-a-diagonal-multiplier)
uses only these conclusions and (1):
its two true mismatch clocks are among the five \(D\)
roots or 1 by the actual terminal marker. Three affordable
tests at the first, and two after multiplying by the first
clock's linear mask, give the same fixed degree-seven
leakage on the single degree-six input. The two low
primitive moments and the one-variable leakage line do
not use a weight on the mismatch row. The exact mod-43
30-determinant certificate in that proof applies. All its
model separations are through grade six and all the
needed clock powers appear in (1). Hence \(F_3\subset U\).
Since \(f_3\ge2\), we have \(r\le4\).

We record a simpler **pure factor** gate used in the
rest of this packet. Let \(v\) be an actual pure, with
\(v,Cv\) both through grade five. Suppose \(U\) is
preserved by \(v\) and \(v\) is fitted by a nonzero
polynomial \(P\mid f\) of degree at most four on every
effective joint block of \((c,v)\), in a gauge where \(w\)
lies in a complement to \(U\) on each such block.
It suffices to have the numerical fit \(v_i=P(c_i)\)
where \(w_i\ne0\) when the literal mask gauge is used.
Off the effective blocks suppose \(v\) lies in the
local \(U\) (as holds when \(v=u+wR(c)\)).
Choose \(M=X\) if \(P(0)\ne0\), and \(M=1\) otherwise.
The nonzero model \(MP\) through grade five gives a
first true prefix where \(M(c)(P(c)-v)\) is not in
the restricted core. The detected clock \(x\ne0\)
is on a joint block with \(w=0\), so the detector
annihilates \(F_6\). It is either a root of \(D\) or
1 (the actual terminal-marker block); it is not a
root of \(P\), by nonzero contrast there. Correct all
strictly earlier reads by one actual core vector.
The detector supported up to the first revealing row
kills that correction's advance, since \(AU\subset F_6\).
Strictness and genuine advancement therefore give
\[
                             J[MP](x)=0 .                       \tag{2}
\]
Multiplicity of physical clocks does not affect this
test. The purely scalar equation (2) is impossible for
all such factors over characteristic zero. For constant
\(P\) this is immediate. For degrees 1–4 the complete
split mod 181 of \(D\) has roots \(52,81,91,101,130\).
All 206 choices of factor and omitted nonzero clock,
including endpoint 1 and all factors containing zero,
give a nonzero residue; product 18 mod 181.
This proves the characteristic-zero assertion by the
finite free ordered-root splitting algebra, since all
primitive denominators and the leading coefficient
are units at 181. See the checked exact replay and
portable Lean inventory in this packet.

## 3. Full quartic rank five

If \(f_4=5\), matching dimensions and one-clock comparison
give \(F_4=U+wP_{r-2}(c)\). The localized products with
\(U\) through grade eight show that it is a pointwise
mask algebra and that its literal support can be
cleared from \(w\): apply the no-leakage comparison
and the effective-label count to each localized
product, then interpolate the coordinate levels of
a generic core member. For \(r=4\), \(w,Cw,C^2w\)
are all through four, so five square shifts fit \(w\)
by a polynomial of degree at most two. For \(r=3\)
there are three square shifts and a fit of degree at
most three. The actual terminal model gives \(f=PQ\)
by comparing degrees \(\le r+3\) on at least \(r+5\)
head labels. Both cases now fall to (2).

For \(r=2\), use the
[rank-two square census](../../lower-bounds/proof-dependencies/pass0045_q6_even.md#4-remaining-rank-two-dim-f443-branch)
with \(w\) genuinely through four and \(U\) now
of dimension **four**. If the square has nonzero
\(H_8\) leakage, that exact polynomial multiplicity
argument bounds the head features by eleven and
the dormant features by two. The four actual masks
therefore give at most seventeen distinct numerical
row features, whereas the full \(E_{10}\) has rank
eighteen by (1). If the square has zero leakage, it
fits \(w\) by a polynomial of degree at most four;
the terminal identity gives a factor of \(f\), and
(2) applies. In the feature count, the increase
from three to four masks costs one feature and the
true \(E_{10}\) grew by one as well. No stage is
silently dropped in the comparison.

## 4. Length \(r=4\) and quartic rank four: two-head syzygies

Here \(\dim U=2\), so \(F_3=U\) and its genuine
outgoing Hermite gain makes \(f_4\ge4\). Rank five
was excluded above. Products of localized members
of \(U=F_3\) belong to \(U\) already in \(F_6\)
by the effective count. Thus there are two literal
mask indicators. The same conclusion for their
product with \(w\) follows through grade eight
using localization and the two-shift test, so
gauge \(w=0\) on both masks. Subtracting genuine
\(U\) corrections in \(F_4\), choose the two
independent quartic heads as \(wR(c),wS(c)\),
where \(R,S\) are polynomials of degree at most two.

Write the scalar \(H_8\) leakage coefficients of
\((wR)^2,(wR)(wS),(wS)^2\) as \(\alpha,\beta,\gamma\).
Compare the actual numerical identity
\[
               S(C)(wR)^2=R(C)(wR)(wS)
\]
in \(E_{10}\), and the analogous one on the second
and third products. Multiplying by \(R,S\) costs
at most two and these are true measured expressions.
The scalar-kernel comparison modulo \((X-1)f\)
gives \(D_5\mid\alpha S-\beta R\) and
\(D_5\mid\beta S-\gamma R\), since \(H_8=X(1-X)D_4\)
and \(D_4,D_5\) are coprime. Their degrees are at
most two. Independence of \(R,S\) gives
\(\alpha=\beta=\gamma=0\). This does not assume that
an arbitrary square has three low-cost clock shifts.

Thus on effective heads write
\(wR^2=T_{RR}\), \(wRS=T_{RS}\), \(wS^2=T_{SS}\)
with polynomials of degree at most six. Their two
scalar syzygies now hold identically, since they
have degree at most eight and at least nine distinct
effective marks. Put \(H=\gcd(R,S)\), absorb its
constant if necessary, and \(R=HR_0,\ S=HS_0\).
The coprime syzygies give
\[
 (T_{RR},T_{RS},T_{SS})=(R_0^2,R_0S_0,S_0^2)P
\]
for a nonzero \(P\) of degree at most four. Indeed
these identities follow by successive coprime
divisions, and the maximum of the reduced degrees
is at least one by independence. At every head,
at least one \(R_0,S_0\) is nonzero, so \(wH^2=P(c)\)
at every actual head read. The actual terminal
relation \(f=wQ\) on heads (\(\deg Q\le4\)) implies
\(fH^2=P Q\) as a polynomial identity (degree at
most eight, at least nine marks).

If \(H\) is constant, fit \(w\) by \(P\) up to that
scale. Otherwise \(H=X-\theta\) is affine monic.
Write \(s=\operatorname{ord}_H f\in\{0,1\}\),
\(a=\operatorname{ord}_H P\), and
\(q=\operatorname{ord}_H Q\); then \(a+q=s+2\).
If \(a\le s\), take the actual \(wH^2\) fitted by
the factor \(P\mid f\).
If \(a=s+1\), \(q=1\), take \(wH\) fitted by
\(P/H\mid f\). At a possible \(H\)-root read
this remains exact: if \(s=0\) there is no head
there because \(Q=0,f\ne0\); if \(s=1\) the
selected polynomial itself vanishes.
If \(a=s+2\), \(q=0\), take \(w\) fitted by
\(P/H^2\mid f\); at an \(H\)-root read the true
terminal relation with nonzero \(Q\) gives the
same value. These cases exhaust the possible
multiplicities. In all cases both the chosen
head read and its first clock multiple are
genuinely through grade five, since \(r=4\)
pays all \(wP_3\). The masked fit now satisfies
(2), contradiction.

## 5. Length \(r=3\), low quartic rank or two quartic heads

Now \(\dim U=3\). If \(f_3=3\) then \(F_3=U\) and
the outgoing Hermite gain makes \(f_4\ge5\), already
excluded. Thus \(f_3=2\).

If \(f_4=3\), its lower \(F_3\) is noninvariant,
and \(F_4=F_3+CF_3=U\). The localized products
through eight give a three-mask algebra as before.
The three true scalar primitive errors through
degree four vanish off its masks, and all off-mask
tap sums from the three masks annihilate the
same two-dimensional \(F_3\). The
[one-line scalar calibration](../erk12-eighteen-unaligned-backward/README.md#4-a-three-dimensional-core)
gives at most two off-mask clocks \(0,u\), a
contradiction to six distinct ordinary labels.

Suppose \(f_4=4\) and its projected head rank is
two. It fills \(P_1\). Choose actual \(v,z\in F_4\)
with head coefficients \(1,X\) in the same gauge,
so \(z-Cv\in U\). In addition, for every localized
\(u\in U\), the product \(vu\) is a terminal-zero
clock-localized grade-nine pure and hence belongs
to \(U\) by §1, even if that \(u\) is not itself
through grade four. Thus \(U\) is invariant under
the actual multiplier \(v\), and
\[
                   C(v^2)=vz-v(z-Cv)
\]
is genuinely through degree eight. The two
consecutive shifts have zero scalar leakage, so
\(v^2\) fits the head by a degree-at-most-four
coefficient after comparison. In a complement
to \(U\) on joint \((c,v)\) blocks use the head
\(w'\) of \(v\); then \(v=u_v+w'\) and
\(v w'=P(c)w'\) literally for \(\deg P\le4\).
Here the degree follows from the two head
representations of degree at most \(r+2=5\)
at \(N\ge r+5=8\) marks. At each effective joint
block the quotient relation \(P(c)[1]=[w']\)
implies \(P(c)\ne0\) and that the block cannot
contain the terminal, since \(v_{18}=0\).
The actual terminal profile there gives
\(f(c)[1]=Q(c)[w']\). Consequently \(f=P Q\)
polynomially (degree at most seven, eight
marks). The actual \(v\) and \(Cv\) are through
grades four, five, and the joint-block version
of (2) applies. This handles a genuinely
grade-five missing core direction without
clearing it as a fictitious grade-four input.

This finishes the stated \(f_5=6\) subfamilies.
In particular a width-eighteen tableau with three
invariant pure directions and \(f_5=6\) must now
have exactly \(f_4=4\) with only one projected
quartic head. The two-direction core (\(r=4\)) is
entirely excluded in this surplus class.
