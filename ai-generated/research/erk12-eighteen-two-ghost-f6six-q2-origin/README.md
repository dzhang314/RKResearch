# The literal unweighted origin at noninvariant \(f_6=6\)

**Result.** For strict real ERK12 at eighteen stages with exactly
two zero output weights, assume \(f_6=6\), noninvariant \(F_6\), and
\[
         \dim(F_5\cap\ker B)=1,\qquad \dim(E_6\cap\ker B)=2 .
\]
Then physical origin is one of the zero-weight rows, the other
is a true grade-five pure axis, and the literal origin lies
in \(E_6\). The entire forward \(r=3\) case is excluded,
including full backward rank. The entire minimum backward
rank is excluded as well. The only remaining case treated
here is \(r=2,f_4=4\) with nonzero first backward residual,
two physical opposite-weight living mask pairs (one containing
the terminal), and genuine square leakage. The earlier one-core \(r=4\) exit is separate;
no unrestricted nineteen-stage lower bound is claimed.

Use grade = rooted size minus one and the
[global two-ghost split](../erk12-eighteen-two-ghost-f6six-ingress/README.md).
Write \(G=\ker B\), \(B=\operatorname{diag}(b)\),
\(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(\ell_1=bA-bY\), \(h=2bYA-bY^2\),
\(d=Ac-c^2/2\). Let \(P_j\) denote scalar polynomials
through degree \(j\), and \(J\) the primitive from zero.

## 1. The literal fixed Gauss origin marker

If both ghosts were internal, a grade-six model of any
vector supported on \(G\) would have zero original
anchor and the six ordinary moments zero, hence model
zero by the anchored Gram. Thus \(E_6\cap G=F_6\cap G\)
would have rank one, contradiction. One ghost is
therefore physical origin, and the other literal
\(e_g\) spans \(F_5\cap G=F_6\cap G\).
Because \(E_6\cap G=G\), the true physical \(e_1\)
has a separated grade-six model whose value is 1 at
zero and whose ordinary moments against \(P_5\) are
zero (the physical origin weight is zero). It is
exactly the shifted Legendre polynomial
\[
       L_6=924X^6-2772X^5+3150X^4-1680X^3+420X^2-42X+1 .
\]
In particular \(L_6(1)=1\).
For the genuine one-escape core
\(F_5=U+wP_{r-1}(c)\), \(F_6=U+wP_r(c)\),
we thus have the actual numerical relations
\[
         L_6(c)=e_1+u_0+wQ(c),\quad \deg Q\le r,
       \qquad C e_1=0,\qquad u_0\in U .
\]
This gives the scalar first relation \(F=XL_6\)
in the actual \(C\)-generated grade-seven bank,
without any terminal marker.

If \(bA=bY\) and \(\dim L_5=5\), the exact
\(L_5=\operatorname{Ann}(E_6)\) would put the
literal \(e_{18}\in E_6\) by its strict terminal-zero
reads and \(c_{18}=1\).
Its paid product forces \(F_5,F_6\) terminal-zero.
But then the literal origin model reads
\(0=L_6(1)=1\) at physical terminal.
Thus full backward rank here can only have
\(\ell_1\ne0\), which gives the usual
actual tight \(14,15,16\) clock band.

The actual head can be gauged to zero at both
ghosts because the internal one is a pure axis
and all pures vanish at physical origin.
Choose it also in a clock complement to the
living core. Thus every effective mark is
represented on a living coordinate, even
when that label has additional physical peers.
For \(r=3\) there are at least five living head
marks by noninvariance (at four the head of
\(F_6\) would itself be invariant).
Write \(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).
For \(r=3\), comparison ranks \(14,15,16\)
at \(j=7,8,9\) follow without actual grade-eight
tightness. Noninvariance of
\(W=\operatorname{Ann}(E_6)\) gives the first gain.
The next two annihilators contain \(Bw=\lambda\)
because \(\lambda P_2\subset W\); they cannot
be invariant at rank at most four with five
distinct head labels. The upper bounds follow
from the genuine \(XL_6\) relation and its shifts.
In particular any localized row in \(W\) is in
the rank-two \(\operatorname{Ann}(\mathcal E_9)\).
We will use this actual spectral cap, not the
false identification of \(BF_5\) with the whole
living annihilator in this chart.

## 2. The fixed Gauss omitted-factor test

At any omitted real root \(x\) of \(L_6\), and any
factor \(T\mid L_6\) of degree at most four with
\(T(x)\ne0\),
\[
                              J[XT](x)\ne0 .
\]
There is an elementary exact split at the prime 193.
The six distinct residues of \(L_6\) there are
\(37,47,51,143,147,157\); the leading coefficient
924 and every primitive denominator through six
are units. For a monic factor of every degree
\(0,\ldots,4\) and every omitted root, the 186
required primitive residues are nonzero, with
total product \(64\bmod193\).
The full product is symmetric in the six roots
and has coefficients in \(\mathbb Z_{(193)}\);
the degree-preserving split and nonzero product
therefore certify the same nonzero product in
characteristic zero. This does not choose a
numerical root or assume a real clock ordering.
The Python and Lean companions check the
complete finite inventory.

## 3. Entire \(r=3\): any cubic head, or a paid tight square

If a genuine \(v\in F_3\) is outside \(U\),
its two clock shifts in \(F_5\) force a constant
head coefficient. Use \(w=v\) as head (clear
the literal ghost only in the eventual inputs).
Its true square gives \(v^2=u_2+vG(c)\),
\(u_2\in U,\ \deg G\le3\).
At all living head labels outside the live core
clock \(\eta\), \(v=G(c)\). There are at least nine
distinct such labels. Otherwise there would be
at most nine total (one further core label).
The paid degree-eight first moments of \(v\)
would then force at least two living head peers
at each off-core label. The uniform fit makes
those peers equal on \(E_6\); at least four
off-core labels (the first five effective
marks less the core clock) give at least four
independent localized rows in \(W\), contradicting
the rank-two comparison cap.
Thus comparison of \(L_6=GQ\) on these labels
is an exact polynomial identity, and \(G,Q\)
are cubics.

At a good core clock \(Q(\eta)\ne0\), the true
relation corrects the supported contrast
\(G-v\) by a genuine localized member of \(U\).
If \(Q(\eta)=0\), then \(\eta\) is an interior
\(L_6\) root omitted from \(G\); multiply by
\(X-\eta\). Also use \(X\) for the origin,
since \(G(0)\ne0\).
Correct the actual literal internal ghost
using \(e_g\) (true grade five).
These inputs are truly through grade five:
the nominal factor has degree \(\le4\)
before the origin mark, and \(v\) is grade three
with at most two marks.
Their first nonzero physical read is off
the head and core, at a nonzero clock
\(x\) with \(L_6(x)=0\) by the true origin
relation, omitting the selected factor.
All \(F_6\) vanish there, and strictness gives
the forbidden primitive of section 2.
Repeated head clocks were not assumed absent.

In particular all \(f_4=3\) cases are covered:
if no cubic head, \(F_3=U\) by rank and the
outgoing invariant gain forces \(f_4\ge4\).
In the no-cubic case \(F_3=U,\ f_4=4\).
Under minimum backward rank we have
\(L_3=hP_1(c)\), \(L_4=hP_2(c)\), and
\(L_5=hP_3(c)\) with at least four active \(h\)
labels by the paid sharp chronology.
Then \(BF_3=BU\) is a nonzero localized row
independent of \(L_3\), since a degree-one
head multiplier cannot isolate one of at
least four \(h\)-labels.
It caps actual \(E_8\) at fifteen. The measured
comparison bank already has that rank, so
the exact tight grade-eight hypothesis is
earned. With full backward rank it was earned
in section 1 from \(\ell_1\ne0\).

In this tight band, use the established
[grade-eight leakage comparison](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#2-measured-comparison-rooms-and-the-two-leakage-budgets)
with the actual relation \(XL_6\).
It is admissible in the Jacobi band because
\(L_6\) has its first five \(X\,dX\) moments zero.
Localized products in \(F_8\) make \(U\)
a two-mask algebra and clear \(w\) on those
uniform masks, using \(U,w\subset F_4\).
The true \(w,Cw\in F_4\) give all three
shifted squares \(C^j w^2\), \(0\le j\le2\),
through grade eight. Pure leakage comparison
and the head degrees then give \(w^2=wG(c)\)
with \(\deg G\le3\) (consecutive head shifts
lower the degree-five bound twice).
The head fit is actual at every occupied
head, including any raw ghost; the latter
can still be individually corrected.
There are at least ten living head marks:
if at most nine, the first moments force
at least five independent localized equal
head contrasts in \(W\), exceeding its
rank-two comparison cap. Thus \(L_6=GQ\)
is exact, and the same first primitive with
\(X(G-w)\) and actual masks closes it.
This finishes \(r=3\) in either backward rank.

## 4. Tight comparison closes all minimum-rank \(r=2\)

For \(r=2\), \(U\) has rank three,
\(BU\) rank two, and \(U\subset F_4\)
by rank and one clock shift.
In the minimum-rank case, the true \(L_4=hP_2(c)\) contains
no nonzero localized row (at least four
\(h\)-marks); it cannot contain the invariant
\(BU\). Since \(BU\subset BF_4\), the union
caps actual \(E_7\) at fourteen, attained by
strict numerical growth and the first origin
comparison. Actual \(E_7=\mathcal E_7\)
is noninvariant by the outgoing backward
Hermite gain into \(W\).
Together with the two origin relation shifts,
this gives \(\dim\mathcal E_8=15\).
For full backward rank the same tight comparisons were
already earned by \(\ell_1\ne0\).
If \(f_4=3\), the genuine local lift
\(U=F_4=F_3+CF_3\) pays grade-seven products;
one-shift scalar leakage into \(\mathcal E_7\)
makes \(U\) the three uniform masks.
The exact one-line three-mask primitive
of the [full-backward small-core packet](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#2-tight-band-exits-and-the-remaining-literal-pairs)
then confines scalar support to at most
five labels. This is impossible for the
ordinary positive degree-eleven rule.
No assumption on the zero-weight origin's
being a scored label is used.

Suppose \(f_4=4\). The true \(F_3\subset U\)
has rank two (otherwise it is invariant of
rank three and its outgoing gain violates
\(f_4=4\)).
Its living projection is nonzero since
there is just one pure ghost axis.
To earn the remaining comparison at minimum
backward rank, the room \(BF_3\) is supported at at most
two clock labels (the two-dimensional
living invariant core), whereas no
nonzero \(hP_1\) row can be so supported
among at least four active \(h\) labels.
Thus \(BF_3\) is independent of \(L_3\),
giving actual \(E_8\le15\); if its rank were
two the cap would be fourteen. Therefore
\(\dim BF_3=1\), and \(E_8=\mathcal E_8\)
at fifteen, noninvariant by the outgoing
backward Hermite gain. The next comparison
rank is exactly sixteen by the bound from
the three origin shifts. This is a genuinely
tight band even without \(E_9\) tightness.

As in the tight-band proof, \(U\) consists
of three true disjoint uniform masks and
\(w\) can be cleared on them (shifted
localized \(U\) and \(Uw\) products are
true grade-eight pures, with too many
effective labels to isolate via the head).
One is the internal ghost axis; the physical
origin cannot be a pure mask.
The two living masks are exactly two
literal opposite-weight pairs, since their
within-mask contrasts already exhaust the
rank-two annihilator of \(\mathcal E_9\).
In particular all twelve living rows
outside those pairs have distinct numerical
\((c_i,w_i)\) features. Equality of two such
features would give another localized
contrast in the same comparison annihilator,
even if the two living pair clocks coincide.

Moreover their two contrasts span \(BU\), so
\(\operatorname{Ann}(\mathcal E_9)=BU\).
The genuine \(h\in\operatorname{Ann}(E_9)\)
also annihilates the comparison bank, even if
the actual \(E_9\) is larger. Thus \(h\in BU\)
is supported on at most two numerical clocks.
This contradicts \(L_5=hP_3\) of rank four
at minimum backward rank. It closes the whole
minimum-rank two-zero literal-origin alternative.

## 5. Full nonaligned rank-four residue: terminal pair and square leakage

The only remaining case here has \(\ell_1\ne0\),
full backward rank, \(r=2\), and \(f_4=4\).
The two-mask census of section 4 was derived
from the tight comparisons, so still applies.
In fact physical terminal must be in one of
the living neutral pairs, at a clock other than 1.
If its clock were 1, every genuine backward row
through \(L_5=W\) would vanish there by strictness
and its zero reflected clock, putting \(e_{18}\)
in \(E_6\). Its grade-six product makes \(F_6\)
terminal-zero, contradicting \(L_6(1)=1\) in the
actual origin model. Thus
\(\ell_{1,18}=-b_{18}(1-c_{18})\ne0\).
The actual \(\ell_1\) annihilates \(\mathcal E_9\),
so lies in \(BU\), proving the pair placement.
Its contrast on this pair makes the true
\(bA=bY+\ell_1\) zero on **both** physical members.
The earlier member cannot be physical 17 by the
true weighted order-eleven last-position bound.
This does not make either stage a zero ordinary
output or authorize deletion.

Represent the true \(w^2\in F_8\) in
\(\mathcal E_8=P_8(c)+U+wP_4(c)\).
After subtracting the two origin relation
shifts, its scalar part is \(H=Xg\) with
\(\deg H\le6\), \(g\in\langle J_4,J_5\rangle\)
for the fixed \(X\,dX\) orthogonals, by
the true origin anchor and four paid
moments. If \(H=0\), then \(w^2=wT(c)\),
\(\deg T\le4\), since the core was cleared.
The uniform live head, which has no equal
peers off the masks, requires at least nine
distinct labels by first moments through
degree seven. Thus \(L_6=TQ\) polynomially;
the actual \(X(T-w)\), with the grade-four
masks cleared, gives the fixed forbidden
primitive of section 2. This uses only
\(w,Cw\in F_5\), not a second shift of
the square in grade eight.

If \(H\ne0\), at any living nonmask feature
we have
\[
         L_6(c)=wQ(c),\quad \deg Q\le2,\qquad
         w^2=H(c)+wT(c),\quad \deg T\le4 .
\]
The two nonzero polynomials \(L_6,H\) share
at most one root: \(L_6\) is the fixed
\(X\,dX\) pencil \(J_6+\tau J_5\), while
\(H/X\in\langle J_4,J_5\rangle\).
At a common root their adjacent three-term
recurrence fixes at most one numerical
value (adjacent polynomials are coprime).
Also \(L_6(0)\ne0\).
Then if \(Q\ne0\),
\[
                  \Phi=L_6^2-L_6QT-HQ^2
\]
is a nonzero polynomial of degree at most twelve.
If it vanished identically, \(Q\) would have
to vanish at at least five \(L_6\) roots
where \(H\ne0\), impossible.
Each feature is at a root of \(\Phi\):
if \(Q\ne0\) there is only one possible \(w\);
if \(Q=0\) then \(L_6=0\), \(\Phi\) has
multiplicity at least two, and the actual
quadratic allows at most two amplitudes
(including a dormant value zero).
The twelve distinct features therefore force
exact degree twelve and complete saturation
of this root-multiplicity count.
Every common root of \(L_6,Q\) must have
exactly two actual offmask features, and
there is at most one dormant offmask row.

If \(Q=0\), every nonmask feature is at a
Gauss root and there are at most two
amplitudes there. Thus each of the six
fixed Gauss labels has exactly two
different actual living amplitudes.
They are both nonzero: if one were zero,
the first head moment at that label
vanishes by Vandermonde on six labels,
contradicting the remaining singleton's
nonzero score. The ordinary pooled
weights on these six labels are the
fixed six-node Gauss weights (both
literal living masks have zero pool).
This exact geometry is not yet excluded.

Thus the full nonaligned \(r=2,f_4=4\) survivor
requires a genuine scalar part \(H\ne0\).
The companion checks the fixed Gauss primitive
gate, not the whole rooted-order theorem.

