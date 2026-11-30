# The last minimum-backward ERK12 chart and the real nineteen-stage lower bound

**Result.** Every strict real explicit Runge–Kutta tableau of
ordinary rooted order at least twelve has at least **nineteen**
stages. Together with the
[exact real construction on twenty-one stages](../erk12-twenty-one-native-ordinary/README.md),
the unrestricted real interval is **19–21**. The lower
bound also holds over every ordered field by real-closure
transfer.
This is a written equality-chart proof with exact scalar replays
and portable Lean checks of finite steps. In particular it is
not a new end-to-end Lean exclusion of eighteen-stage tableaux.

All indices below are the **original physical** indices. No
signed square argument is made on a measure with negative weights.
No nonzero raw weight, distinct raw clock, or ordinary reverse
rooted order is assumed.

## 1. Upstream coverage and remaining hypotheses

The
[paid field and arbitrary-ring floor](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md)
already excludes width below eighteen. At width eighteen the
[global quintic exit](../erk12-eighteen-six-pure-complete/README.md)
and
[global sixth-grade exit](../erk12-eighteen-f6seven-complete/README.md)
force \(f_5=5,f_6=6\). The
[complete five-zero dispatch and upstream lower-zero exits](../erk12-eighteen-five-zero-complete/README.md)
force at least six zero output weights. The
[stable high-zero proof](../erk12-eighteen-stable-high-zeros/README.md),
[growing forward budget](../erk12-eighteen-growth-forward-budget/README.md),
[paid growth tails](../erk12-eighteen-growth-paid-tail/README.md),
and
[final full-aligned proof](../erk12-eighteen-full-literal-final/README.md)
leave precisely the following necessary conditions for an
eighteen-stage tableau.

Write \(c=A\mathbf1,\ C=\operatorname{diag}(c),\ Y=I-C\),
\(B=\operatorname{diag}(b),\ G=\ker B\), \(z=\dim G\).
A raw coordinate means that its original \(b_i\) is zero.
Grades are rooted sizes minus one; \(E_j,F_j,L_j\) are the
actual numerical, pure (zero-model), and adjoint spaces.
Let \(P_j\) denote scalar polynomials through degree \(j\);
a row followed by \(P_j\) means genuine clock marks as specified
in the ambient spaces. Let \(Jf(x)=\int_0^x f(t)\,dt\).
The following are actual spaces and identities:
\[
\begin{gathered}
 bA=bY=\beta,\quad b_{18}\ne0,\quad c_{18}=1,\quad
 \beta_{17}\ne0,\quad h=2bYA-bY^2,\quad h_{18}=0,\\
 L_j=hP_{j-2}\quad(2\le j\le5),\qquad
 W=\operatorname{Ann}(E_6)=hP_3+\mathbb R\sigma,\\
 \sigma\ \text{spans }BF_5=BF_6,\quad
 \sigma\text{ is supported on live clock-one rows},\quad
 \sigma_{18}\ne0,\qquad
 F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad
 \dim U=5-r,\quad 2\le r\le5 .
\end{gathered}
\]
Here \(U\) is the actual maximal clock-invariant pure core;
every localized true \(F_6\) vector belongs to \(U\).
The equality \(BF_5=BF_6\) follows from actual growth of
the raw intersection from four to five. Put
\(H_6=F_6\cap G\), \(K=F_5\cap G\), and
\(\epsilon=\dim(E_6\cap G)-5\). Only
\((z,\epsilon)=(9,0),(10,1)\) remain, and \(h\) has at
least five distinct active raw labels.
The row \(\beta\) is exact through rooted size eleven for
\(\int_0^1(1-X)f(X)\,dX\). Its order-eleven physical floor
forces its read at 17. The original row 18 is not raw; in
particular \(h_{17}=-b_{17}Y_{17}^2\ne0\).
All separation through grade six is the paid ordinary
separation at the original clock-zero origin.

## 2. Exact raw kernels and the real score grids

We first prove some mask facts without assuming any
chronological placement. At \(z=10\), \(\epsilon=1\)
requires that physical 1 be raw. At \(z=9\), if physical 1
were raw, the condition that \(E_6\cap G\) read zero there
would place its coordinate functional in the raw restriction
of \(hP_3\). To isolate that coordinate a polynomial would
have to vanish at at least four other active raw labels,
or distinguish two same-clock nonzero reads. Both are
impossible. Thus physical 1 is live at \(z=9\).
In either case there are exactly **nine internal raw rows**.

For \(v\in E_6\cap G\) with \(v_1=0\), the six true ordinary
moment tests force its anchored model to be zero. Therefore
\[
 H_6=\{v\in G:v_1=0,\ hC^jv=0\ (0\le j\le3)\}.
\]
The invariant subspace of \(H_6\) consists exactly of the
vectors with **separate** zero \(h\)-pool on every raw clock
and with original origin read zero. Indeed that space is
invariant, all its respective clock pieces are true grade-six
pures, and every such piece lies in \(U\). Conversely the
clock pieces of \(U\cap G\) are killed by \(h\). In the
nine-dimensional internal raw coordinate space this separate
pool kernel has codimension precisely the number of distinct
internal raw \(h\)-active clocks. Write \(u_0=\dim(U\cap G)\)
and denote this number by \(n\); thus
\[
                         n=9-u_0\ge r+4\ge6.                 \tag{1}
\]
Because \(CE_5\subset E_6\), \(hP_4\) kills \(E_5\).
Its restriction to the internal raw coordinates has rank five
by (1), so its kernel there has dimension four. Consequently
\[
 K=\{v\in G:v_1=0,\ hC^jv=0\ (0\le j\le4)\}.                 \tag{2}
\]
This proves the raw degree-four interpolation statement
used below: if an actual row \(\lambda\) kills \(E_5\),
then on internal raw coordinates it is \(h\) times a single
polynomial of degree at most four. In particular this is
pointwise on all \(h\)-active internal raw coordinates,
even before their eventual distinctness is known. Equation
(2) never fits the original raw origin read.

Any two live off-unit rows at the same clock have identical
\(E_6\) reads, since every pure live read off clock one
vanishes. Their contrast would be a localized terminal-zero
row of \(W\), impossible in \(hP_3\). There are at least six
distinct live off-unit clocks: the \(6\times6\) real Gram
for \(\beta=bY\) and polynomials through degree five is
positive definite. At clock one the living image of \(E_6\)
has only the two features \(1\) and its one pure amplitude.
Thus at most three physical live rows there, because there
is only one allowed localized row line in \(W\) at this clock.
Indeed any localized row with terminal read zero belongs
to \(hP_3\), which cannot localize on its at least six
internal raw active labels. There must be at least two live
unit peers by the nonzero terminal pure amplitude and its
zero mean.

At \(z=10\) there are exactly six live off-unit nodes and two
live unit peers. The actual raw-supported origin model exists
since \(\epsilon=1\). Normalize its original origin read to
one; the six ordinary vanishing moments identify its model
with the fixed shifted Legendre polynomial
\[
             L_6=924X^6-2772X^5+3150X^4-1680X^3+420X^2-42X+1 .
\]
Its equality modulo \(F_6\) makes all six live off-unit
clocks roots of \(L_6\). At \(z=9\) with two live unit peers,
the other seven live clocks include original zero. In both
two-peer cases the unit pure amplitudes are equal and nonzero,
and the two original weights oppose, from the first and
square ordinary moments of that true grade-five pure.
Hence for \(z=9\) the monic hull of the other seven clocks
is \(X(J_6+\tau J_5)\), for monic orthogonal \(J_j\) with
weight \(X\,dX\): the hull is orthogonal through degree four
for ordinary integration. Its six nonzero roots are distinct,
and the adjacent \(J_j\)'s have no common zero.
At \(z=9\) with three live unit peers there are just six
off-unit live clocks including zero. The \(\beta\)-rule
through degree ten implies that the five other clocks are
the roots of
\[
      D=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
Indeed the monic degree-five factor of the off-unit hull
after removing \(X\) is orthogonal through degree four
for \(X(1-X)\,dX\). The pooled unit ordinary weight is
\(1/42\): the normalized degree-six polynomial \(XD\) is
one at the unit clock and zero on all the other scored
clocks, and its exact integral is \(1/42\).
These are statements about actual living weights; they
do not discard any raw tap or anyone at clock one.

## 3. At least four distinct off-unit live clocks are \(h\)-active

First suppose there are two live unit peers. Take the seven
physical score coordinates consisting of the off-unit live
rows, together with the raw original origin at \(z=10\);
at \(z=9\) the original origin is already one of the seven.
Their clocks are distinct. Let \(q\) be the monic hull of the
\(h\)-active coordinates in this list. The six independent
rows \(\sigma,hP_4\) kill \(E_5\) and are zero on its
\(h\)-silent score coordinates. Since \(\dim E_5=11\), at
most one further condition is imposed on vectors supported
on these silent score coordinates. For \(k_*=\deg q\le5\),
the space of genuine numerical \(E_5\) vectors supported
there has dimension at least \(6-k_*\). Their scalar models
vanish at the active score clocks. At every score coordinate
the numerical read equals that of its model (off unit by
pure silence, at raw origin by the original anchor); on this
support the model map is therefore injective. Its target
\(qP_{5-k_*}\) has dimension \(6-k_*\), proving that every
one of those scalar models has a true supported input.

If at most two of the active clocks are nonzero, use the
model \(X\prod_{a\ne0,\ q(a)=0}(X-a)^2\), of degree at most
five. Its actual \(E_5\) input is supported at the silent
scores and zero at origin. Its strict advance at the first
silent nonzero score \(x\) is zero, but its model primitive
is \(x^2\int_0^1 t\prod_a(xt-a)^2\,dt>0\).
That row is live off unit and is exact through grade six,
contradiction. If three nonzero active clocks occur and
\(k_*\le3\), the origin is silent. Use both \(Xq,X^2q\) at
the same first such \(x\), also through grade five.
Their primitives cannot both vanish: for the fixed Gauss
list the
[split-193 single-primitive gate](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md#2-the-fixed-gauss-omitted-factor-test)
already suffices, and for the pencil this is exactly the
[checked two-primitive cubic-factor gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
for \(q\mid J_6+\tau J_5\) and omitted nonzero root \(x\).
In the \(z=10\) case this argument also excludes precisely
four active coordinates if one of them is the raw origin:
the supported input \(X(q/X)=q\) still has degree at most
five and the same fixed omitted primitive on three nonzero
Gauss marks, with the origin absent from its support.
Thus there are at least four **live** off-unit active
clocks in both cases.

Now suppose there are three live unit peers, so \(z=9\)
and the six off-unit nodes are \(0,Z(D)\).
If one of their rows \(i\) is \(h\)-silent, its literal
axis \(e_i\) belongs to \(E_6\), since \(\sigma_i=0\).
Its actual grade-six model \(p_i\) satisfies, for \(1\le j\le4\),
\[
 \begin{split}
 bY^j A e_i
   &=\int_0^1(1-X)^j\,Jp_i(X)\,dX\\
   &=\frac{1}{j+1}\int_0^1(1-X)^{j+1}p_i(X)\,dX
     =\frac{b_iY_i^{j+1}}{j+1}.
 \end{split}
\]
The first test costs \(7+j\le11\), the last \(6+j+1\le11\).
All \(Y\)-weighted output reads are on off-unit live rows
and strictness uses only successors of \(i\).
If \(i\) is one of the last four physical off-unit live
positions, their successor reflected clocks are a subset
\(S\subset\{1,1-Z(D)\}\setminus\{Y_i\}\) with \(|S|\le3\).
Taking the above linear combination with coefficients of
\(\prod_{a\in S}(y-a)\) gives the forbidden
\(\int_0^{Y_i}y\prod_{a\in S}(y-a)\,dy=0\), since \(b_i\ne0\).
The companion full split at prime 181 verifies all 156
such values are nonzero (product 169); hence those four
rows are individually active. This uses neither weighted
reversal nor distinct original raw clocks.

## 4. Low pure ranks and the literal mask census

For \(v\in F_3\), the pointwise row \(h\odot v\) kills
\(E_6\) by the genuine product cost \(2+3+6=11\).
It is terminal-zero and hence belongs to \(hP_3\).
Its four distinct active off-unit live values vanish
because all such true pure values vanish there.
The multiplier polynomial of degree at most three is
therefore zero: \(h\odot v=0\) on **all** coordinates.
In fact \(v\in U\). Split \(v\) into its actual clock pieces.
Each piece has zero original origin read, kills \(hP_3\)
and \(\sigma\), and has zero \(b\)-pool (all nonzero living
pure values were at one clock). Hence it belongs to \(E_6\)
and has all six ordinary model moments zero. It is genuine
pure and localized, so is in \(U\). The strict pure growth
gives \(f_3\ge2\); now \(r\le3\).

For \(r=3\) we have \(U=F_3\), \(f_4=4\), and
\(F_4=U+wP_1\) by the actual clock mark to \(F_5\)
and effective-head degree comparison. Thus both \(w,Cw\)
are genuinely through grade four. Their rows \(hw,hCw\)
kill \(E_5\). Applying (2) gives degree-four raw fits
\(P,Q\) for \(w,Cw\) at active internal raw coordinates;
\(XP=Q\) identically by (1), so \(\deg P\le3\).
The fit \(P\) is nonzero. Otherwise \(hw\) would vanish
pointwise off the unit fibre (including original origin)
and have its sole unit pool zero by its actual moment
on the constant. Each actual clock piece of \(w\) would
then kill \(hP_3,\sigma\), have zero origin read and zero
\(b\)-pool, hence be pure in \(U\), contradiction.
The terminal-zero part of \(\operatorname{Ann}(E_5)\)
has rank six and contains \(hP_4\) of rank five.
If there were five or more active off-unit live clocks,
\(hw\) could not lie in \(hP_4\) (its multiplier would
vanish at all five), and the dependence in the
one-dimensional quotient would give
\((C-a)hw\in hP_4\). Its multiplier would likewise vanish
at all five, so \(hw\) would be localized at \(a\); its
nonzero cubic fit on at least seven raw labels forbids
this. Thus there are precisely four active off-unit
live clocks. The row \(h(w-P)\) kills \(P_5(c)\) and is
zero on the internal raw coordinates. It is supported
on at most six distinct numerical clocks: those four,
unit, and possibly a raw physical origin. Vandermonde
makes all its pools zero; each active off-unit live
clock is a singleton of that remaining support.
Hence \(P\) has four distinct roots, impossible.
This excludes \(r=3\).

For \(r=2,f_4=3\), the actual \(F_4=U\) and
\(F_3+CF_3=U\) with \(f_3=2\): an invariant \(F_3\)
would demand at least two new directions by the
genuine outgoing Hermite gain. The products of two
\(F_3\) vectors lie in \(F_6\) and are pointwise \(h\)-silent.
The same localization as above puts them in \(U\).
On each clock fibre all \(U\) reads already come
from \(F_3\), so \(U\) is a pointwise algebra of three
disjoint uniform single-clock masks. Such finite
coordinate algebras are spanned by their disjoint
indicators, by interpolation on a generic element
with its distinct nonzero level sets.
The restriction of \(A\) from \(U\) into off-mask
positions kills \(F_3\) and has rank at most one.
All these positions are exact through grade four.
There are two distinct nonzero off-mask clocks,
since the four active off-unit living rows cannot
be in the pointwise \(h\)-silent \(U\).
The
[rank-one primitive test](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#2-tight-band-exits-and-the-remaining-literal-pairs)
applies to the first such value \(a\) and next
different actual nonzero value \(x\): the rank-one
ratios \(1,2a/3,a^2/2\) of the mask taps force
\(x^2(x-a)^2=0\). All raw actors off mask remain
actual predecessors in this test. This excludes
\(f_4=3\).

We therefore have \(r=2,f_4=4\) and \(F_4=U+\mathbb Rw\).
We may gauge the head by genuine grade-four \(U\).
If \(u\in U\) is localized, then \(hu\) kills \(E_5\)
at cost \(2+4+5\). Its raw multiplier from (2) vanishes
at at least five other internal active raw labels,
so \(u\) is zero at all internal active raw positions.
Every \(h\)-silent internal raw coordinate is itself a
literal axis in \(E_6\); its ordinary tests and origin
anchor make it pure, so it is in \(U\).
It follows that \(U\cap G\) consists **exactly** of those
literal axes. Since \(BF_5\) has rank one, either all
three axes of \(U\) are raw, or there are two such raw
axes plus a genuine \(u\in U\) localized at clock one.
In the latter case gauge \(u\) to have only living
support by clearing its silent raw reads, and gauge
\(w\) entirely raw. In both cases gauge \(w\) zero on
every raw mask. By (1), the remaining six or seven
internal raw rows are \(h\)-active and individually at
distinct clocks. Their \(w\)-reads are nonzero: otherwise
a coordinate would vanish on \(H_6\), but on the nine
internal raw coordinates this would require its axis
functional to lie in \(hP_3\), impossible on at least
five other active clocks. If \(U\) is wholly raw, no
active internal raw can have clock one: raw \(H_6\)
then equals \(U+w(X-1)P_1\) and reads zero on any
such coordinate, giving the same contradiction.

The nonzero living line is already visible in \(F_4\):
otherwise it could not occur in \(F_5=F_4+CF_4\).
Hence \(\sigma\) also kills \(E_7\) by the actual
\(4+7=11\) product. The clock comparison rooms
\(\mathcal E_j=\sum_{i=0}^{j-6}C^iE_6=P_j(c)+U+wP_{j-4}\),
for \(6\le j\le9\), have annihilators
\(\sigma+hP_{9-j}\) and ranks \(13,14,15,16\).
Indeed compare successive polynomial coefficients on the
at least six distinct internal active raw labels from (1),
where \(\sigma=0\), and use \(C\sigma=\sigma\).
In particular \(E_7=\mathcal E_7\) of rank fourteen
by the independent \(\sigma,hP_2\) genuine tests.
Also \(hw\) kills \(E_5\), so (2) again gives a
degree-at-most-four polynomial \(P\) matching \(w\)
at every active internal raw actor. It is nonzero.

## 5. The sole nonuniform living core

On the unit fibre let the true nonzero pure amplitude
be \(a_i\), with \(a_{18}\ne0\).
The original \(b a=b a^2=0\) are genuine tests.
For two unit peers the amplitudes are equal and the
weights opposite. For three unit peers either there
is an equal nonzero opposite-weight pair containing
terminal and a clean singleton (\(a=0\)), or all three
amplitudes are distinct and nonzero. In fact two
distinct nonzero amplitude pools must each have zero
weight by the two tests, so cannot include a singleton;
three equal nonzero amplitudes would contradict the
nonzero unit weight pool. This exhausts also zero
amplitudes without a sign assumption on an individual
unit weight.

Suppose \(U\) has a living line and the three amplitudes
are distinct and nonzero. With the gauges just made
\(a_i=u_i\) at those peers and \(w\) is raw. The true
\(hu,hu^2=0\) and \(h_{18}=0\) kill both other
unit **living** \(h\)-reads individually. No assertion
about a raw \(h\)-read at unit is made.

Then \(h(P(c)-w)\) has its only possible nonzero pools
on the six off-unit live clocks. It kills \(P_5(c)\): the \(hw\) term pays \(2+4+5\)
and the scalar term uses \(hP_9(c)=0\).
Thus each pool is zero; \(P\) has the at least four
distinct active off-unit roots. It is a nonzero quartic
and exactly a four-root factor on the six labels \(0,Z(D)\).
Form the genuine grade-five input \(X(P(c)-w)\).
Clear its true literal raw masks, and use \(u\) to
clear the first physical unit peer (whose \(u_i\ne0\)).
This does not change its scalar model \(XP\).
The input is zero at original origin, at all raw,
and at the indicated first unit peer. Some nonzero
interior live omitted clock has a nonzero value, since
\(D\) has five roots and \(P\) only four.
At the first remaining mismatch, strictness makes its
advance zero. If an off-unit row, its genuine primitive
is not zero by the split-43 gate below. If a unit row,
it is the second actual unit peer; the two strict
zero outputs at unit have equal scalar part and one
pure \(u\)-coefficient, and \(w=0\) there. Their distinct
\(u_i\) then force \(J[XP](1)=0\), also forbidden.
The split-43 check covers all 40 choices of a four-root
factor on \(0,Z(D)\) and an omitted nonzero clock in
\(Z(D)\cup\{1\}\), with product 3.
This resolves the only nonuniform \(U\).

## 6. Actual source placement and the late physical five-row tail

All other \(U\)'s are literal masks: three raw coordinate
axes, or two raw axes and the uniform unit pair
\(s=e_p+e_{18}\), with \(p<18\). In the latter case \(w\)
is raw. Keep all those original stages as donors; use
the genuine grade-four mask corrections only in inputs.
An exterior row is one not belonging to those masks.
Each exterior raw internal row has \(w\ne0\); an exterior
dormant with \(w=0\) other than original origin has a
nonzero numerical clock. Distinct internal raw head
clocks have already been proved. If \(U\) is wholly
raw, any exterior living head is at unit, and no active
internal raw head is at unit.

Here is the exact physical placement test for a mask
\(u\) with first support position \(m\). The exterior
flux of \(Au\in F_5\) is \(wR_1(c)\) with \(\deg R_1\le1\).
If it is nonzero, all preceding exterior head clocks
are roots of this same nonzero affine polynomial.
There can be no preceding nonorigin exterior dormant:
at the first such, its preceding nonzero exterior clocks
have at most that one value \(a\). The scalar
\(X(X-a)^2\) (or \(X\) if no prior nonzero clock),
cleared on the three actual masks in grade four, has
zero numerical strict output there and a strictly
positive scalar primitive. The output is through grade
five, and at an exterior dormant its actual pure room
has zero read. This contradiction uses
\(J[X\prod(X-a)^2](x)=x^2\int_0^1t\prod(xt-a)^2\,dt>0\)
also for a negative nonzero \(x\).

There is at most one preceding exterior head at the
one affine root. Repeating a head clock from raw is
impossible by the just-proved census. If the two
preceding heads are living at unit, the terminal is
not a predecessor, so they have distinct nonzero
amplitudes (the uniform opposite pair already includes
terminal if present). The grade-four cleared input
\(X(X-1)\) has both strict outputs zero, with nominal
primitive \(-1/6\) and correction \(w\) times one
affine value at 1 in the actual \(F_5\).
The two distinct amplitudes cannot both give this
same nonzero correction. Thus at most one prior head,
one original origin, and two other mask sources precede
\(m\), giving \(m\le5\).

If the latest mask source were after 5, it would have
zero exterior flux, so its \(Au\) would lie in \(U\).
Strictness makes its read zero on the first support
member of **every** mask, since those members are no
later than its first support. The disjoint uniform
masks then give \(Au=0\). A raw source can be deleted
unchanged at ordinary order twelve, contradicting the
eighteen-stage floor. If the source is \(s\), then
\(Ae_p=As=0\) because \(Ae_{18}=0\).
Move the unused donor \(p\) to penultimate, retaining
the other physical order. The reindexed tableau is
strict and of unchanged ordinary order; its true
\(bA=bY\) has zero last two reads because both those
living clocks are one. This contradicts the genuine
weighted order-eleven floor. Thus every mask source
is at physical \(2,\ldots,5\). In particular the
last five exterior slots are the **literal** \(13,\ldots,17\).

For any \(i\) in this suffix with \(h_i=0\), no raw
case remains. Its actual terminal compensation
\[
                  T=e_i-(\sigma_i/\sigma_{18})e_{18}
\]
belongs to \(E_6\) because it kills \(hP_3,\sigma\).
If \(c_i\ne1\), then \(\sigma_i=0\) and its genuine
\(bA^4\) tap is \(b_iY_i^4/4!\ne0\).
That is impossible by the
[paid penultimate theorem](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
on true grade-six inputs supported in physical 13–18.

When all last five \(h_i\)'s are nonzero, they cannot
have five distinct clocks: the
[paid compensated Newton tail](../erk12-eighteen-two-ghost-f6six-aligned-r3-minimum-complete/README.md#3-a-late-clock-one-marker-is-forced)
uses the actual \(hP_3\) rows and compensates its Newton
input by \(\sigma_{18}\). In particular its required
unnormalized reverse identities are the actual \(h\)
and scalar paid rows, \(\beta_{17}\ne0\), and \(h_{18}=Y_{18}=0\).
No inverse on a raw weight occurs. The grade-six
Newton input really is in \(E_6\) after this
compensation, and later \(A\)-advances and positive
taps ignore its added terminal component.
If there is a repeated nonunit clock in this suffix,
it is one live and one raw actor (both physical
lists are separately distinct there). Their balanced
actual \(e_i/h_i-e_j/h_j\) is in \(E_6\) with no
compensation needed and has nonzero \(bA^4\) by the
same clock-constant paid tap. Hence all surviving
tail possibilities involve silence or a repeat at
the **unit** clock.

## 7. The unit-clock alternatives always yield a genuine marker

If \(U\) is wholly raw and the unit amplitudes include
an equal nonzero opposite-weight pair, its earlier
member is \(h\)-active. Indeed the genuine \(hwP_5=0\)
has a nonzero individual coefficient at each of the
six distinct active internal raw head clocks. If that
earlier peer were also silent, all unit contributions
would be zero (including terminal and any clean unit
peer), and the six moments would kill each of the
six nonzero raw coefficients. If \(U\) has a uniform
living pair, that pair's earlier member is before the
suffix by §6. Thus for **two** live unit peers no
unit candidate survives: if \(U\) is raw there is
only the one \(h\)-active earlier peer, and no raw
active unit; if \(U\) is not raw both unit peers are
on the mask and any possible internal raw unit
head is a single active actor. This already excludes
both two-peer charts.

For three live unit peers, first suppose they include a
uniform dirty pair and a clean singleton. Any silent
unit row in the exterior suffix is the clean
singleton (by the preceding count); its \(E_6\)
axis has nonzero \(b\)-read.
An active unit repeat contains the clean unit row:
if \(U\) has a living pair, a possible exterior
repeat is this row with an active raw; if \(U\) is
raw, the repeat is this row with the earlier dirty
peer, since no active raw unit occurs. In either
case start with the actual \(h\)-balanced pair
\(v=e_i/h_i-e_j/h_j\), then add only
\(-(\sigma v/\sigma_{18})e_{18}\) to obtain \(T\in E_6\).
Its ordinary read is nonzero: the living clean
coefficient contributes, any raw contributes zero,
and the compensated uniform dirty pair has opposite
weights and equal compensated coefficients. No
nominal replacement of a stage is made.

Finally suppose \(U\) is wholly raw and the three
unit amplitudes \(w_i,w_j,w_{18}\) are distinct and
nonzero; the nonuniform living core was handled
separately. If a unit row \(i\) is silent in the
suffix, its compensated axis has ordinary read
\(b_i(1-w_i/w_{18})\ne0\). Otherwise a repeated
unit exterior clock consists of its two actual
nonterminal peers \(i,j\), both active. With the
same \(P\) as in §4, the genuine product
\(h((P(c)-w)w)=0\) at cost \(2+4+4\)
is exactly
\[
      h_i(P(1)-w_i)w_i+h_j(P(1)-w_j)w_j=0 .
\]
The product has no other contribution: all active
internal raws match \(P\), any raw origin has
\(w_1=0\), all off-unit living pures are zero,
and \(h_{18}=0\). The two displayed coefficients
\(\gamma_i=h_i(P(1)-w_i),\gamma_j=h_j(P(1)-w_j)\)
are both nonzero: if either were zero then both
would be, forcing \(w_i=w_j\). Put
\(\zeta_\ell=b_\ell(1-w_\ell/w_{18})\) for
\(\ell=i,j\). The actual first and square
ordinary pure tests give
\(\zeta_iw_i+\zeta_jw_j=0\), so the nonzero
pair \((\zeta_i,\zeta_j)\) is proportional to
\((\gamma_i,\gamma_j)\). Hence
\[
           \zeta_i/h_i-\zeta_j/h_j\ne0,
\]
since the same difference for \(\gamma\) is \(w_j-w_i\).
This is exactly the ordinary read of the compensated
\(h\)-balanced pair \(e_i/h_i-e_j/h_j\) plus its
actual \(\sigma\)-correction at physical 18.

In every surviving clock-one construction \(T\) is in
genuine grade-six \(E_6\), supported on actual rows
in \(13,\ldots,18\) all of numerical clock one,
and \(bT\ne0\). The original origin anchor and
five genuine \((1-X)P_4\) tests therefore give
its nonzero model proportional to \(XD\);
scale it to have model \(XD\).
No statement about \(AT\) outside the prefix is needed.

The original first twelve rows give at least eight
effective nonorigin reveals: subtract the three true
mask sources and origin. Off unit, exterior clocks
have at most one raw head and one dormant physical
row, which give two distinct \((1,w)\) reads if both
occur (the original origin's constant is anchored).
At unit at most one exterior row occurs in the
prefix: for raw \(U\) at least one nonterminal unit
row is used in the late marker and terminal is not
in the prefix; for a living pair it is already a
mask and any late marker uses the clean singleton.
Thus the early reveal count is for the genuine
actual quotient by \(U\), not a distinct-clock
substitute. The real exact grade-six relation is
\[
                  XD(c)=T+v+wQ(c),\qquad v\in U,\quad Q\in P_2 .
\]
Apply the
[general delayed terminal forward budget](../erk12-eighteen-growth-forward-budget/README.md#1-a-reusable-actual-forward-comparison)
with \(r=2\), that physical prefix with \(T=0\), and
the **actual** tight grade-seven equality \(E_7=\mathcal E_7\)
proved in §4. This last guard pays the zero-numerator
case as well as the nonzero one. The contradiction
excludes the last three-unit-peer chart.

## Verification and scope

Run the standard-library exact arithmetic replay with
`python3 replay.py`, and use stock Lean on
`LastMinimum.lean` (4.34.1, 4.35.0, 4.36.0, or
4.37.0-rc1). The split products are symmetric in
all roots of the indicated fixed polynomial and lie
in the ring with its leading coefficient and the
integration denominators inverted. These denominators,
the leading coefficient 132, and the simple endpoint
guards are all units at the stipulated split primes.
A nonzero complete product there excludes a
characteristic-zero zero factor; no numerical
approximation of the clocks is used.
The earlier cubic-pencil and split-193 replays are unchanged.

The complete claim uses real positivity in the score
Gram, anchored separation, real Hermite/norm arguments
in the prior width-eighteen dispatch, and the positive
primitive in the quiet-score and source arguments.
The finite certificates by themselves are algebraic
characteristic-zero identities. The real impossibility transfers to **every ordered field**
by its embedding into a real closure and completeness of
the theory of real closed fields: strictness and the finite
rooted conditions through order twelve form an existential
sentence with rational-polynomial equations. This is the same
[ordered-field transfer](../../lower-bounds/ordered-fields/README.md)
as for the prior bounds, not an unordered-field argument.
The cited arbitrary-ring and unordered characteristic-zero
floors stay eighteen.
