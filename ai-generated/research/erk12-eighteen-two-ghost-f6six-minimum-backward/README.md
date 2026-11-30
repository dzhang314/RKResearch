# Minimum backward rank cannot support the noninvariant two-zero \(f_6=6\) line

**Result.** In a strict real explicit width-eighteen ordinary
order-twelve tableau with exactly two zero output weights, suppose
\(f_6=6\), \(F_6\) is not clock invariant, and the genuine backward
space \(L_5\) has the minimum rank four. Let \(G=\ker B\) be
the two actual ghost-coordinate plane, where \(B=\operatorname{diag}(b)\).
Then the simultaneous hypotheses
\[
                  \dim(F_5\cap G)=\dim(E_6\cap G)=1
\]
are impossible. Both internal ghosts are covered (under the
first rank-one hypothesis), as is a zero-weight physical origin
without its literal coordinate axis in \(E_6\). No numerical
clock distinctness or weight-sign assumption is imposed.
The zero-weight origin with its axis in \(E_6\), higher-dimensional
ghost intersections, and full backward rank are outside this result.

We use the [actual \(f_6=6\) split](../erk12-eighteen-two-ghost-f6six-ingress/README.md)
and the [complete one-core exit](../erk12-eighteen-two-ghost-f6six-noninv-r4/README.md).
Grades are rooted sizes minus one; \(c=A1\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(h=2bYA-bY^2\), and \(d=Ac-c^2/2\).
Write \(P_j\) for scalar polynomials of degree at most \(j\)
and \(J\) for primitive from zero. All spaces and pairings
refer to the original numerical \(18\) physical slots,
unless explicitly restricted to the living (nonzero-weight) rows.

## 1. Minimum rank fixes the backward orbit

Put \(W=\operatorname{Ann}(E_6)\) (rank five) and \(V=BF_5\)
(rank four). The rank-one hypothesis on \(E_6\cap G\) makes
\(V\) exactly the subspace of \(W\) zero at both physical ghosts.
The actual living projection of \(F_6\) is noninvariant:
if it were invariant, the paid \(BF_6\) tests with constants,
\(F_5\), and \(CF_5\) (move \(C\) to a living representative
from \(F_6\)) would give \(BF_6\subset W\).
Its rank five would then make \(W\) invariant, impossible.
As in the global split, write the true one-escape form
\[
 F_5=U+wP_{r-1}(c),\qquad F_6=U+wP_r(c),\qquad
 V=BU+(Bw)P_{r-1}(c),\qquad \dim U=5-r .
\]
The clock-invariant core \(U\) contains the invariant ghost
line \(F_5\cap G=F_6\cap G\).
After taking a clock complement on the living projection,
its effective living head has at least \(r+2\) distinct
labels: fewer would make its rank-\((r+1)\) projected
head invariant. In particular every localized row of
\(V\) belongs to \(BU\); a head polynomial of degree
at most \(r-1\) cannot isolate one of these labels.
Here \(\dim BU=4-r\).

We may assume \(r=2\) or 3 by the complete \(r=4\) exit.
At the minimum backward rank,
\[
    bA=bY,\quad c_{18}=1,\quad
    L_j=hP_{j-2}(c)\ (2\le j\le5),\quad \dim L_j=j-1 .
\]
These are the true sharp backward flags, using the same
rank-one chronology and Hermite comparisons as in the
[minimum-rank case](../erk12-eighteen-two-ghost-f6six-noninv-r4/README.md#5-full-backward-rank-or-different-minimum-rank-orbits).
If \(L_5=V\), the first three clock shifts of \(h\) inside
\(V\) force zero projected head coefficient when \(r\le3\).
Indeed each successive shift is a polynomial degree
comparison on at least \(r+2\) effective living labels.
Then \(h\in BU\) has at most \(4-r\le2\) active labels,
contradicting the rank-four orbit \(hP_3\).

Thus \(L_5\ne V\). The actual row \(h\) sees a ghost.
All its nonzero ghost reads have one numerical clock \(a\):
a literal pure ghost axis makes \(h\) zero there,
and a mixed invariant ghost line has both clocks equal.
If the first physical stage is a ghost then
\(a=0\), \(h_1\ne0\), and the other ghost is the literal pure axis.
The kernel of the ghost read in \(L_5\) is exactly
\(h(C-a)P_2\), hence lies in \(V\).
At \(r=2\), its first two shifts again force the
projected head to be zero. Then \(h(C-a)\in BU\),
so \(h\) has at most two active labels away from \(a\),
again contradicting rank four. This closes \(r=2\).

At \(r=3\) the same comparison gives
\(h(C-a)\) with a nonzero constant head coefficient
modulo the one-dimensional \(BU\). The coefficient
cannot be zero, as that would leave at most two active
\(h\) clocks. Choose the genuine head gauge so
\(Bw\) is a nonzero scalar multiple of \(h(C-a)\).
Write \(U=\langle \chi,u\rangle\), where \(\chi\)
spans its ghost line and \(u\) is a true clock eigenvector
with nonzero living projection at the single clock \(\eta\).
Even if both eigenvectors use the same clock, the
actual \(Bu\) spans \(BU\).
We have
\[
           W=BU\oplus hP_3(c),\qquad
        h\text{ has at least six distinct active labels}.
\]
Indeed there are at least five effective living head
labels of \(h(C-a)\), as well as \(a\).

## 2. Measured comparison rooms and the two leakage budgets

The annihilators of the actual clock-generated rooms
\[
            \mathcal E_j=E_6+CE_6+\cdots+C^{j-6}E_6
                    =P_j(c)+U+wP_{j-3}(c)
\]
at \(j=7,8,9\) are \(BU+hP_2,\ BU+hP_1,\ BU+hP_0\),
respectively. This follows from \(W=BU\oplus hP_3\):
check whether each next \(C\)-mark stays in \(W\) by
polynomial comparison off the sole core label \(\eta\),
where at least five active \(h\) labels remain.
Thus the ranks are \(14,15,16\).
At seven the formal kernel of the displayed span has
dimension one, with nonzero scalar part because there
are at least five effective actual head labels.
It gives a true relation
\[
        F(c)=u_0+wQ(c),\quad u_0\in U,\quad \deg Q\le4,\quad
        F=XP_*,\quad P_*\sim J_5\ \text{or}\ J_6+\tau J_5 ,
\]
with \(J_i\) monic for weight \(X\,dX\).
The origin anchor and five genuine scalar moments of
the grade-seven pure give this pencil, without requiring
\(e_1\in E_6\).
At eight and nine the formal kernels consist of the
actual successive shifts of the first relation:
their distinct scalar leading degrees exhaust
the measured dimensions two and three. In particular
there are at least seven effective actual head labels,
since a pure head identity would add a relation with
zero scalar part. These are numerical comparisons,
not assertions of model separation after grade six.

Whenever the true \(E_8=\mathcal E_8\), the checked
[three-shift Jacobi leakage](../erk12-eighteen-sole-ghost-r4-complete/README.md#1-a-numerical-first-relation-is-enough-even-without-the-origin-axis)
applies to a true pure and its two consecutive \(C\)-shifts
if all are in \(F_8\): they are represented purely in
\(U+wP_5\), with zero scalar component after removing
the measured relations. Its hypotheses are exactly the
formal kernels above, true grade-eight product budgets,
and the adjacent fixed Jacobi nonzero subdiagonals.

We also use a shorter leakage rule when only the true
\(E_7=\mathcal E_7\) is known. For a true pure and its
\(C\)-shift both in \(F_7\), write their scalar parts
\(Xg_0,Xg_1\) in \(\mathcal E_7\); they have the five
paid \(X\,dX\) moments and
\(g_1\equiv Xg_0\bmod P_*\) by the **comparison**
room \(\mathcal E_8\).
If \(\deg P_*=6\), subtract the one relation to leave
each \(g_i\) in \(\langle J_5\rangle\).
Multiplication by \(X\) modulo \(P_*\) has a nonzero
\(J_4\) coefficient on \(J_5\), so both must be zero.
If \(P_*=J_5\), gauge away degree five to write
\(g_i=\alpha_iX^6+p_{i,4}\).
Reduction modulo \(J_5\) preserves the first four moments
and leaves a multiple of \(J_4\). The \(J_3\)
subdiagonal rules out a nonzero residue by the same
single shift. The fifth moment then kills the linear
coefficient of the quotient by \(J_5\), because
\(\int X^6J_5\ne0\); the chosen degree-five gauge kills
the remaining constant quotient. Thus these two pure
reads really lie in \(U+wP_4\).
No extra vector of the possibly larger actual \(E_8\)
was used.

## 3. A paid extra backward row closes the tight band

The actual \(d,Cd,C^2d,C^3d\in F_5\) force \(d\in U\);
\(d_2=-c_2^2/2\ne0\) by literal nonduplication.
If \(Bd\ne0\), it spans \(BU\) and adds an independent
row to \(L_3,L_4\) in the true annihilators of \(E_8,E_7\).
Indeed \(Bd\) is paid through \(E_9\), and \(BU\oplus hP_3\)
is a direct sum. If instead \(BAd\) is independent of
\(L_3\), its true grade-three test likewise adds an
independent row to both \(L_3\) and \(L_4\): its living
row belongs to \(V\), and for \(j=3,4\) the intersection
\(L_j\cap V=h(C-a)P_{j-3}\); the head coefficient
of \(Ad\), measured by its two clock shifts in \(F_5\),
has degree at most zero. Thus independence means a
nonzero \(BU\) component. Either way the actual
\(E_7,E_8\) have ranks \(14,15\), equal to \(\mathcal E_7,\mathcal E_8\).

If \(f_4=4\), true \(F_4=U+wP_1\) by its one clock shift.
Products of any localized member of \(U\) with a second
member of \(U\), and all their clock shifts, are true
grade-eight pures (shift the localized member inside
\(U\subset F_4\)). By leakage they lie in \(U+wP_5\),
and degree five cannot isolate one out of at least
seven effective labels. Thus they lie in \(U\).
Finite interpolation makes \(U\) a pointwise algebra
of two disjoint physical uniform indicators:
a generic element gives the support indicator by a
polynomial with zero constant term; further interpolate
its distinct nonzero level sets. \(C\)-invariance makes
each of these masks single-clock. The same argument for
a localized mask times \(w\) shows that \(w\) is constant
there and can be cleared on both true masks.
The three actual \(C^k w^2\), \(0\le k\le2\), are through
grade eight, distributing the shifts over the genuine
\(w,Cw\in F_4\). Leakage and consecutive comparison
therefore give \(w^2=wG(c)\), \(\deg G\le3\), on all actual
rows: the core parts vanish on the cleared masks, and
the three degree-five head coefficients compare on at
least seven labels, giving degree at most three for the
first. Thus \(w\) uniformly fits \(G\) on every actual head.
Away from the live core clock no distinct living head
peers at a common clock are possible: with matching \(w\)
they would agree on \(E_6\), creating a localized \(V\) row
off \(BU\). At the core clock a head pair off the support
of the cleared core would likewise give an independent
localized row. The live head labels are therefore
singletons of head activity. Since \(b w c^j=0\) for
\(0\le j\le8\), there are at least ten such labels.
Their exact models give \(F=GQ\) by degree comparison.
Correct the two first anchored contrasts of \(G-w\)
by the true uniform masks. The first mismatch has
nonzero clock \(x\), is off head and masks and has
\(F(x)=0,G(x)\ne0\). Strictness with exact grade-six
pure zero then contradicts the checked
[two-primitive Jacobi factor gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
As usual if \(G(0)=0\), start with \(G-w\) and use
the factor \(G/X\) of \(P_*\); otherwise start with
\(X(G-w)\) and use \(G\) itself.

If \(f_4=3\), then \(f_3=2\), and \(d\) must have only
one nonzero defect clock, since otherwise \(d,Cd\)
would span the invariant \(U=F_3\) and outgoing
Hermite gain two would force \(f_4\ge4\).
The true \(Ad\ne0\): if its physical row 3 were zero,
\(A_{32}=0\) and \(d_3=-c_3^2/2\). The single dirty
clock then makes row 3 a literal origin or row-2
duplicate, impossible. Thus \(d,Ad\) span \(F_3\),
and \(Ad\) cannot lie in \(U\) (same invariant-gain
contradiction). Write \(v=Ad\), and for a localized
\(u'\in U\) compare the true grade-eight \(v u'\)
and its shifts as above. Leakage and head locality
give \(vU\subset U\). Choose a complement to \(U\)
on the joint blocks of the actual pair of numerical
values \((c_i,v_i)\); both \(C\) and multiplication
by \(v\) preserve it. Since the head coefficient
of \(v\) is constant and nonzero, we may choose
\(w=v-u_v\) in this complement for \(u_v\in U\).
The genuine products \(vwC^k\), \(0\le k\le2\),
are through grade eight. Leakage gives them head
coefficients only, as they lie in the complement.
Consecutive comparison gives the full numerical
\(vw=wG(c)\), \(\deg G\le3\). Off the one living
core clock, \(w=v\) on living heads, so these head
labels are singleton activity as before. The actual
\(b v c^j=0\) through \(j=8\) then force at least
nine distinct off-core living head labels: if there
were at most eight, the one further clock could not
prevent all first pools from vanishing.
They give \(F=GQ\) polynomially, and \(G\ne0\).

For clarity the first mismatch in this joint-block
case does not assume uniform ghost or core reads.
Put \(M=X\) if \(G(0)\ne0\), otherwise \(M=1\), and
consider \(z=M(c)(G(c)-v)\).
On every effective joint block of \(w\) its entire
contrast is zero, because \(v\) is constant on that
block and fits \(G\). On other blocks \(w=0\) and
\(v\in U\) locally. The first physical prefix where
\(z\) is not in the numerical restriction of \(U\)
exists by its separated nonzero model. Choose a
detector supported only on its offending block in
that prefix, killing \(U\), and normalize its constant
read to one (possible because the contrast is constant
on this joint block). It is a block with \(w=0\),
clock \(x\ne0\), \(G(x)\ne0\), and \(F(x)=0\) by the
true relation. Choose a true \(U\)-correction clearing
all strict predecessors, and its \(C\)-mark for the
second input. The detector kills \(F_6\), and both
advances vanish on its entire support by strictness.
Hence \(J[MG](x)=J[XMG](x)=0\), the same forbidden
Jacobi factors. No ghost is made into a quadrature node.

## 4. Hidden quadratic, aligned cubic

The preceding section leaves \(Bd=0\) and \(BAd\in L_3\).
Since \(d\in F_5\cap G=\mathbb R\chi\), it is supported
at a single ghost clock and \(d_2\ne0\).
The paid row \(h\odot d\in W\) is localized at that
clock. In \(W=BU\oplus hP_3\), the only localized rows
lie in \(BU\) (compare on at least four other active
\(h\) labels away from that clock and \(\eta\)).
Thus \(h\odot d\) is ghost-silent.
A mixed \(\chi\) would make \(h\) read both ghosts,
with nonzero \(d\) at both, contradiction. Therefore
\(\chi=e_2\) after normalization.
Let \(v=Ae_2\); \(v_3=A_{32}\ne0\) by origin nonduplication
and \(d_3=0\). Its living head read is nonzero in the
aligned case: if \(Bv=0\), then \(v\in\mathbb R e_2\)
since \(v\in F_3\); \(v_2=0\) would force \(v=0\).
Since \(L_3\cap V=\mathbb R h(C-a)\), now \(Bv\)
is proportional to the measured head. We may take
the actual \(w=v\), because any remaining difference
after scaling is in \(H_5=\mathbb R e_2\).
Take \(u_2=0\) by its own allowed core gauge.

If \(f_4=4\), \(BU\) is paid through \(E_7\),
so \(E_7=\mathcal E_7\).
Use the one-shift grade-seven leakage on each localized
product \(u'v\) for \(u'\in U\subset F_4\), and its actual
shift \((Cu')v\), to give \(vU\subset U\).
With the same joint complement, take the head
\(\widetilde w=v-u_v\). The two products
\(v\widetilde w=v^2-vu_v\) and
\(C(v\widetilde w)=Cv^2-vCu_v\) are both genuinely
through grade seven. Leakage gives pure head
coefficients of degree at most four; their consecutive
comparison on the measured labels forces degree at
most three for the first. The preceding section's
singleton count off the core clock, \(F=GQ\), and
joint-block first mismatch now apply verbatim with
this head. The actual \(E_8\) need not be its comparison room.

It remains \(f_4=3\). Keep \(w=v=Ae_2\) itself.
Its true square in \(F_6\) has
\[
               w^2=\alpha u+wG(c),\qquad 0\ne G\in P_3;
\]
the \(e_2\) coefficient is zero by the actual row-2
reads. Outside the one core clock \(\eta\), every
nonzero living head fits \(G\); repeated peers would
give a forbidden localized row. The same paid first
moments force at least nine distinct off-core living
head labels, at least ten if \(w\) is zero on all
living rows of clock \(\eta\).
Thus the actual first relation in \(\mathcal E_7\) again
gives \(F=GQ\) polynomially. The true marked row
\(h\odot w\in W\) gives
\[
                 h_i\big(w_i-G(c_i)\big)=\kappa b_i u_i
                 \quad\text{on all physical rows}.
\]
Indeed \(h\odot w\) has its \(hP_3\) coefficient forced
to be \(G\) by the same living head labels (the product
is paid because \(h\) is grade two and \(w\) grade three).
At the other actual ghost \(g\) this forces \(w_g=G(a)\)
since \(h_g\ne0\). If \(g=1\), in particular \(G(0)=0\).
No on-ghost inverse of \(b_i\) has been taken.

## 5. The last live-core contrast: either correction or at least thirteen used slots

Let \(S\) be the actual living support of \(u\)
at clock \(\eta\). It is nonempty.
The nonzero localized row \(Bu\) kills \(E_6\),
so on \(S\) its weights \(b_i u_i\) give a
nondegenerate diagonal form. It kills \(1,w,u\)
and the true \(w^2\). In particular the plane
spanned by \(1,w\) on \(S\), if it has rank two,
is isotropic and needs at least four actual rows.
If \(u\) varies on \(S\), its first and second
local moments need at least three rows, by
two-amplitude Vandermonde.

Every nonzero ghost or head mismatch of \(G-w\),
apart from the literal \(e_2\) correction, can
occur only on \(S\): the marked equality proves
the head fit at any \(w_i\ne0\) with \(u_i=0\)
(because \(Bw\parallel h(C-a)\)), and the raw
ghost \(g\) fits as just proved. If \(\eta\ne a\),
\(u_g=0\) by clock support. If \(\eta=a\) and
\(G(a)\ne0\), all living \(w\) at that clock are
zero, so \(h=-\kappa Bu/G(a)\) on the living
fibre. Paying \(h u=0\) and the local square
\((Bu)u=0\) forces \(h_g u_g=0\), hence \(u_g=0\).
If \(G(a)=0\) at \(\eta=a\), the entire living
contrast there is zero and needs no correction.

Here is the complete local census.

* If \(\kappa\ne0\) and \(\eta\ne a\), every row
  of \(S\) is head-active: \(h_i\ne0\) there, and
  \(b_iw_i\) is a nonzero multiple of \((\eta-a)h_i\).
  Also \(w_i(w_i-G(\eta))\) is a fixed nonzero
  multiple of \(u_i\). If \(u\) is uniform, \(w\)
  has at most two amplitudes on \(S\); if it varied
  it would need four rows by the preceding isotropy,
  whereas \(E_6|_S=\langle 1,w,u\rangle\)
  would have rank at most two, with one-dimensional
  annihilator (the only localized living row of \(W\)
  there is \(Bu\)). Thus \(w\) is uniform too,
  and \(G-w\) is clearable by \(u\).
  If \(u\) varies, so does \(w\), giving at least
  four living slots on \(S\) in addition to nine
  off-core heads.
* If \(\kappa\ne0\) and \(\eta=a\), \(w=0\) on
  the living core clock. Either uniform \(u\) clears
  the contrast or its variation costs three slots
  besides ten off-core living heads.
* If \(\kappa=0\), every living head fits \(G\).
  The actual square then has \(\alpha=0\)
  by reading any nonzero living \(u\) coordinate.
  On \(S\), \(w\) has only the two possible values
  \(0,G(\eta)\). If the contrast is identically
  zero or is constant on uniform \(u\), it clears.
  If both distinct states occur on \(S\), the
  tests by \(1,w\) make the \(\sum b_i u_i\) pool
  zero separately at each state, so each costs
  at least two physical living rows, in addition
  to nine off-core living heads.
  Otherwise the only nonclearable alternative is
  \(w=0\) on all of \(S\) with varying \(u\), costing
  at least three rows. If there is a separate
  living head at \(\eta\) it adds a fourth;
  otherwise ten off-core heads already suffice.

Thus either \(u\) clears the full supported contrast
without reintroducing any ghost read, or the union of
its living support and the living heads already uses
at least thirteen of the sixteen living physical slots.
In the first case correct \(e_2,u\) in the two first
anchored inputs, using their actual grades two and five,
and \(CU\subset U\) for shifts. The first nonzero corrected
input read off these supports, including any offmask
peer of clock \(\eta\), has \(F(x)=0,G(x)\ne0\) by
the measured relation. The two-primitive Jacobi factor
gate applies as in section 3.

## 6. The fixed omitted primitive in the thirteen-slot case

The exact signed scalar rule with weights \(b_i(G(c_i)-w_i)\)
integrates the density \(G\) through degree eight
because the true \(w\) is grade three.
Use \(S_l\) for the monic hull of all distinct
nonendpoint numerical labels with a nonzero **living**
contrast (nonendpoint means different from 0 and 1).
No sign, range or separate nonzero pooled-weight
premise is imposed. These labels can only occur at
\(\eta\) or among at most three living rows outside
head and live core support. If the physical origin
is living, it occupies one of these outside rows;
the actual terminal also occupies one unless
\(\eta=1\), which then cannot add a nonendpoint
label. The terminal is always head-zero from
\(Bw\parallel h(C-a)\) and \(h_{18}=0\).
Thus \(l\le2\) with a living origin,
and \(l\le3\) with a zero-weight physical origin.

With a living origin,
\(\int X(1-X)G S_l X^j=0\) for \(0\le j\le6-l\).
Positivity of the fixed weighted Gram kills all cases
unless \(l=2,\deg G=3\); then \(G S_2\) is the exact
fixed degree-five Lobatto interior polynomial \(D_5\),
up to nonzero scale. With a ghost origin, \(G=X\widehat G\)
as proved by the actual raw ghost read.
Now \(\int (1-X)G S_l X^j=0\) through \(j=7-l\),
and positivity for weight \(X(1-X)\) leaves just
\(l=3,\deg\widehat G=2\), with \(\widehat G S_3\sim D_5\).
In either case, if \(\eta\notin\{0,1\}\) it must be one
of these omitted labels by the slot count; \(\eta=0\)
would make the required maximum \(l\) impossible.

Use the actual grade-five input
\(X(X-\eta)(G(c)-w)\) with \(e_2\) cleared when the
origin is living, or \((X-\eta)(G(c)-w)\) with
\(e_2\) cleared when it is a ghost.
In the second case \(G(0)=0\) and every living
\(w\) at clock zero is zero since \(a=0\).
The raw ghost \(g\) fits and no ghost tap is merged.
There is a nonendpoint contrast outside the core
by \(l=2\) or 3; the first surviving read is there,
before the terminal. For \(\eta\ne1\) a nonterminal
off-head/core living clock-1 mismatch would have
identical \(E_6\) values to the literal terminal and
give a forbidden localized \(V\) row off \(\eta\).
For \(\eta=1\) that entire clock is masked.
Thus at the first mismatch \(x\ne0,1,\eta\)
all \(F_6\) vanish and the advance is zero by
actual strictness. This gives the one primitive
\(J[X(X-\eta)P](x)=0\), where \(P=G\) for a living
origin and \(P=\widehat G\) otherwise.
If \(\eta\ne1\), \((X-\eta)P\) is a factor of
\(D_5\) through degree four and \(x\) is an omitted
root. If \(\eta=1\) this is the fixed endpoint-masked
primitive for \(P\mid D_5\) through degree three.
Both are forbidden by the checked split-prime
omitted-factor gates (also replayed in this packet).
This finishes the last minimum-rank branch.

The stock companion checks the exact local two-amplitude
identity and the finite split-prime primitive tests.
It is not a native tableau-stage theorem.

