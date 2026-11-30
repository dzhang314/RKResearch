# Literal raw cores and low-head exits in the full cyclic minimal-sixth ERK12 chart

**Result.** At ordinary rooted order twelve and real strict width
nineteen, assume \(f_5=5,f_6=6\), nonalignment with genuine first
row \(\ell=bA-b(I-C)\ne0\), and full cyclic surplus
\[
                   L_5=W=\operatorname{Ann}(E_6)=\ell P_5.
\]
Then its entire invariant forward core consists of literal
single-stage zero-weight and \(\ell\)-silent axes. The head length
\(r\) is at most four, despite arbitrary zero weights. More exactly:
* zero core (\(r=5\)) is impossible, including arbitrary raw rows;
  hence every all-live tableau in this cyclic chart is excluded;
* \(r=4\) requires \(d\in U\) and \(f_3=2\); the quadratic defect
  is supported only at the actual raw stage 2;
* \(r=3\) requires \(F_3=U\) and \(F_4=U+wP_1\);
* \(r=2\) requires \(f_4=4\).

Here \(d=Ac-c^2/2\). The stated smaller-core residuals are not
excluded. Other noncyclic full adjoint charts and the unrestricted
real **19–21** interval remain separate.

Throughout, grades equal rooted sizes minus one. Write \(C\) for the
actual clock diagonal, \(B=\operatorname{diag}(b)\), \(P_j\) for real
polynomials through degree \(j\), \(U\) for the maximal invariant
subspace in \(F_5\), and \(J\) for primitive from zero.
Use the real
[general minimal-sixth ingress](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md):
both \(F_5,F_6\) are noninvariant by actual Hermite gains,
and
\[
  F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad
           2\le r\le5,\quad \dim U=5-r .
\]
The effective head labels modulo \(U\) number at least \(r+2\);
otherwise \(F_6\) would be invariant. Every genuine single-clock
\(F_6\) pure is in \(U\) by the degree cap. In the backward space
the \(\ell\)-active labels number at least seven: otherwise its
rank-six polynomial space would already be invariant. In
particular \(W\) contains no nonzero single-clock row.

## 1. True local downcharge and literal masks

Every genuine pure through grade ten supported at one clock
already lies in \(F_6\). Indeed \(\ell\) is true grade one,
so annihilates its numerical read by the actual order-twelve
budget. Then all of \(W=\ell P_5\) annihilates it, by the
single-clock support, making it numerical \(E_6\). Its genuine
origin read is zero even at the higher grade, and its ordinary
b-read is zero. At one clock all ordinary marked reads are
therefore zero. The true grade-six scalar separation makes it
\(F_6\), hence \(U\). No assertion of scalar separation through
grade ten is used.

Localize \(U\) at each clock by invariance: the spectral projections
are numerical polynomials in \(C\), but their outputs are genuinely
in \(U\subset F_5\) by invariance, not paid as high-degree marked
inputs. The pointwise products
of two genuine local \(U\) vectors are true through grade ten,
so belong to \(U\) by downcharge. Products at different clocks
are zero. Thus \(U\) is a finite real coordinate algebra.
For clarity, pick one generic \(u\in U\) separating its finitely
many distinct nonzero coordinate read functionals and avoiding
zero on their supports. Polynomial interpolation with zero
constant term makes each nonzero value class of \(u\) a literal
indicator in \(U\). These disjoint indicators span \(U\) since
all its entries are constant on each class. Invariance under
\(C\) makes each indicator support single-clock.
Its actual \(B\)-image lies in \(W\) by \(5+6\le11\);
since it is localized there it is zero. Thus each mask is
entirely raw.

Similarly \(w\) times a local indicator is genuine grade-ten
pure and belongs to \(U\) by downcharge. Therefore \(w\) is
constant on each mask. Gauge it to zero there by subtracting
actual \(U\). If a mask contained two physical coordinates,
their full \(E_6=P_6(c)+U+wP_r\) reads would agree. Their
contrast would give a prohibited localized row of \(W\).
So every mask is a **literal single-stage raw axis**;
it necessarily has \(\ell_i=0\) since it is in \(E_6\).
Conversely any internal raw \(\ell\)-silent axis belongs to
\(E_6\), has zero ordinary moments and true origin read,
and therefore belongs to \(U\). The physical origin is
not counted as pure.

In this exact gauge every actual nonzero head read is
\(\ell\)-active. If \(b_i\ne0\), use \(Bw\in W\);
if \(b_i=0,\ell_i=0\), it is either an internal mask
or the origin, on both of which \(w=0\).
Also two physical offmask head sites at the same clock
cannot have identical \(w\)-values, and at most two
offmask rows in total can share a clock: their true
local \(E_6\) room is at most \(\operatorname{span}(1,w)\)
and there is no localized row of \(W\).
These are facts about individual original raw and living
coordinates, not pooled weights.

## 2. Zero core: adapt the quadratic fit without a liveness premise

Suppose \(r=5,\ U=0\). The true \(c_2\ne0\), since
otherwise the second strict row is a literal all-grade
copy of the origin and deleting it after pooling its
weight violates the real width floor. Thus \(d\ne0\).
Its three true clock marks through grade five imply
\(d=wP(c)\) for \(P\in P_1\).
One compares consecutive polynomials of degree at most
five on at least seven effective head labels.
There is at most one exceptional clock \(\theta\),
where \(P\) vanishes and a nonzero \(w\) may coexist
with zero \(d\). We claim \(d=G(c)\) on its nonzero
support, for a nonzero polynomial \(G\) of degree at
most two.

If \(f_4=3\), \(F_4=dP_2\) by the three independent
clock marks, so \(d^2\in F_4\) gives the fit directly.
If \(f_4=4\), true \(CF_4\subset F_5\) and dimension
give \(F_4=wP_3\). Write \(d^2=wS_3(c)\) and
\(d^3=wM_5(c)\), using the true grades four and six.
Then \(P M_5=S_3^2\) at all nonzero head labels.
Its degree is at most six, so it holds identically
on the at least seven labels. If \(P\) is affine
nonconstant it divides \(S_3\); otherwise the
degree bound on \(M_5\) makes \(\deg S_3\le2\).
Thus \(G=S_3/P\) is as claimed. This uses the new
universal noninvariance of \(F_6\) to supply the
seven labels, not any width-eighteen rank bound.

In the quartic-rank-four case, if \(G(\theta)\ne0\)
and actual nonzero head reads occur at \(\theta\),
then \(w(d-G(c))\) and \(w^2(d-G(c))\) are genuine
pure supported just at those reads. They cost at
most grades six and ten respectively since \(w\)
is genuinely grade four here. Both the ordinary
row \(b\) and the actual grade-one row \(\ell\)
annihilate both of these genuine vectors: the
latter grade payment is \(1+10\le11\).
At the exceptional clock there are at most two
nonzero head amplitudes, distinct if two, by §1.
The two linear and square tests force **each**
\(b_i=\ell_i=0\) at the active exceptional sites.
Such a site is not physical origin (the pure \(w\)
vanishes there); its literal raw axis would belong
to \(U\) by §1, contradicting \(U=0\).
Thus in this case \(d=G(c)\) on every head
read, including any coincident or raw exceptional
peers. Testing only \(b\) would not justify this conclusion.

There must be an actual w-dormant site at a nonzero clock.
Otherwise the only possible differences \(G(c)-d\) are
at zero and the exceptional \(\theta\). Exact ordinary
moments of \(G\) and genuine zero moments of \(d\)
with tests \(X(X-\theta)P_3(X)\) would force \(G=0\)
by the positive \(X\,dX\) Gram. For no exception use
\(X P_2\). This argument does not require the first
site, or the exception, to have nonzero output weight.

At the first such nonzero dormant clock \(x\), all
genuine through-grade-six pure reads vanish.
If no exceptional nonzero discrepancy precedes it,
use the actual inputs \(C^k(G(c)-d)\), \(k=1,2,3\),
of grade at most five. They vanish on the actual
predecessors, and their advances are exact at that
row. Thus the three primitives of \(X^kG\) at \(x\)
are zero, impossible by the anchored Gram
(rescale the nonzero \(x\)).

The only possible earlier discrepancy is the
rank-three \(F_4=dP_2\) case at \(\theta\ne0\).
At the earliest such occurrence,
\(C(G(c)-d)\) has true zero predecessor reads, and
its grade-four output at that d-silent row is exact.
Thus \(J[XG](\theta)=0\). At \(x\) use the two
actual masked inputs with models
\(X^k(X-\theta)G,\ k=1,2\), and corrections
\(C^k(C-\theta)d\); they kill all earlier peers.
The [exact two-physical-end determinant](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends)
is, for \(a=\theta/x\ne0\), a nonzero multiple of
\[
                       150a^4-420a^3+435a^2-200a+36 .
\]
Its published positive-square decomposition
and direct replay prove nonvanishing over the reals.
No b- or \(\ell\)-liveness at the rank-three
exception is required for these actual causal tests.
This completes the no-core case.

## 3. More actual low-degree exits with the literal raw masks

For general \(r\), comparing successive real marks
of an \(F_j\) member through grade five puts its
head polynomial in \(P_{r+j-6}\), interpreting
negative degree as zero. In particular \(d\in U\)
unless \(r=4,5\). If \(r=4\) and \(d\notin U\),
its head coefficient is a nonzero **constant**.
Normalize the gauged head so that off the literal
masks \(w=d\). The true \(d^2\in F_4\) has head
coefficient of degree at most two, so offmask
\(d=G(c)\) on the nonzero head for a nonzero
quadratic-or-less \(G\). There is a nonzero-clock
dormant offmask row: the masks are raw, and
otherwise \(bXG(c)(G(c)-d)=0\) would give
\(\int_0^1 XG^2=0\) by exact actual moments.
At the first such row use the three inputs
\(C^k(G(c)-d)\), \(1\le k\le3\), clearing their
full literal mask values by \(U\subset F_5\).
These are grade-five inputs with the right
nonzero models, and their predecessor reads
are zero. Through grade six that receiver is
pure-silent, so the same three real primitive
moments contradict the Gram.

At \(r=2,\ f_4=3\), \(F_3\subset U\) has rank two,
and it cannot be invariant by the true grade-four
Hermite gain. Thus \(F_4=F_3+CF_3=U\).
The map from the three literal U donor axes to all
offmask receiving rows has rank at most one:
its kernel contains \(F_3\) by \(AF_3\subset U\).
All offmask numerical primitives \(Ac^j\),
\(j=1,2,3\), are exact through grade four. Use the
[rank-one donor calibration](../erk12-eighteen-three-zero-f6six-nonaligned-invariant/README.md#1-a-genuine-rank-one-raw-donor-gate-forces-f_44):
the first nonzero offmask clock \(u\) fixes the three
donor marks in ratios \(1,2u/3,u^2/2\), by its
nonzero quadratic primitive. At the first different
nonzero offmask clock \(x\), the previous nonzero
offmask clocks are only \(u\). Taking two consecutive
scalar differences and subtracting \(u/2\) times the
first from the second leaves \(x^2(x-u)^2/4=0\).
This is impossible. Both clocks exist from the
ordinary moment scores since the masks are raw.
No other physical raw row was removed.

## 4. A genuinely fitted cubic-or-less head

We close two further cases by a common proof:
\(r=3\) with \(F_3\not\subset U\), or \(r=4\)
with \(f_3=3\).

For the first choose actual \(v\in F_3\setminus U\);
its head coefficient is constant. Gauge \(w=v-u\)
to vanish on the literal masks, with \(u\in U\).
The true \(v^2\in F_6\) has head degree at most
three, so offmask \(w^2=wP(c)\) for \(\deg P\le3\).
It also holds on masks, where \(w=0\).
Both \(\ell\odot v\) and \(\ell\odot Cv\) belong
to \(W\) by the actual grade-three/four input and
the genuine grade-one first adjoint, so
\(\ell\odot v=\ell R(c)\) with degree at most
four. This comparison uses at least seven
\(\ell\)-labels and degree at most six.
On the at least five head labels
\(R=P\), giving identity. Thus on **every**
\(\ell\)-active row, \(w=P(c)\), since \(v-w\)
is supported on \(\ell\)-silent masks.

In the second case the true rank-three
\(F_3=U+wP_1\), so both \(w,Cw\) are genuinely
through grade three. Hence also \(C^2w\) is
through grade four. The three rows
\(\ell\odot C^j w,\ j=0,1,2\), are all in \(W\).
The true consecutive degree comparisons now give
\(\ell\odot w=\ell P(c)\) with degree at most
three. Again all \(\ell\)-active reads satisfy
\(w=P(c)\). In both cases use the real grade-three
input \(v\) (in the second case \(v=w\)); it differs
from \(w\) only on the fully clearable masks.

In either case \(P\ne0\). A head label has exactly
one \(\ell\)-active physical site: \(P\) is nonzero
there, so all active \(\ell\)-peers would be head
peers with the same \(w\), forbidden by §1.
The true \(\ell P_{10}\) scalar moments therefore
force at least twelve distinct active \(\ell\)-labels:
otherwise every separate \(\ell\)-pool vanishes,
including that singleton. Only roots of \(P\)
can be active without head. Thus at least nine
distinct labels actually carry the head.

If \(P(0)=0\), use \((P(c)-v)\) and its first two
clock marks, clearing each full mask value by
actual grade-five \(U\). They cost at most five
and vanish on the head and at zero. The first
nonzero read of the first cleared input exists
by genuine grade-five scalar separation of its
nonzero model \(P\); it is offmask, offhead and
at nonzero \(x\). Its first two marks also vanish
on all strict predecessors. All three primitive
outputs are exact at \(x\). Writing \(P=XQ\),
\(\deg Q\le2\), their three zero integrals give
\(\int_0^x X Q(X)^2\,dX=0\); this is positive
for nonzero real \(x,Q\) by rescaling to \([0,1]\).
This is a contradiction.

If \(P(0)\ne0\), then \(\ell_1=0\) since the
literal \(w_1=0\), so \(e_1\in E_6\) by \(W\).
Its actual scalar model \(P_*\in P_6\) has
\(P_*(0)=1\) and the five zero moments
\(\int_0^1 X^jP_*=0\), \(1\le j\le5\).
It is therefore a nonzero multiple of the
fixed \(X\,dX\)-weighted Jacobi \(J_5\), or
of the degree-six pencil \(J_6+\tau J_5\).
Its equation on the head gives \(P_*=P Q_r\)
up to sign as a polynomial identity, by degrees
at most seven and at least nine labels.
Use \(C(P(c)-v)\) and its next mark, clearing
all mask reads through \(U\). Their true models
are \(XP\) and \(X^2P\), their grade budgets five.
At the first actual nonzero contrast \(x\ne0\)
they give zero primitives by strictness and
through-six honesty. That row is offmask
and offhead, not literal origin, so \(P_*(x)=0\),
whereas \(P(x)\ne0\). The
[fixed and variable Jacobi two-primitive gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
excludes both exact primitive equalities for a
factor of degree at most three at an omitted
nonzero root. Thus both cubic-head cases fail.

Combining these exits gives precisely the scope
at the start. In \(r=4,d\in U\), its rank-one
literal raw support must be stage 2 by \(d_2\ne0\).
In \(r=3\) the only surviving case \(F_3\subset U\)
has \(F_3=U\) by dimension, and \(f_4=4\)
by the invariant-intermediate debit; the head
degree then gives \(F_4=U+wP_1\).
The remaining \(r=2\) case needs quartic rank four.
The only cyclic residuals are therefore:

* \(r=2\): three literal raw masks and actual \(f_4=4\);
* \(r=3\): two literal raw masks with actual \(F_3=U\) and
  \(F_4=U+wP_1\);
* \(r=4\): one literal raw axis at physical stage 2, quadratic
  defect entirely in that axis, and actual \(f_3=2\).

These conclusions retain actual repeated clocks, zero ordinary
weights, and distinct raw and living roles at a clock.

[CyclicCoreBudget.lean](CyclicCoreBudget.lean)
checks the shifted degree and cardinal budgets
with stock Lean. The tableau argument is written;
the cited exact polynomial tests are reused.
