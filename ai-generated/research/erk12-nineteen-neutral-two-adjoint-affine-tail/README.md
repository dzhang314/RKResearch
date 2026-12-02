# Two protected neutral adjoint head marks are impossible at the affine tail

**Result.** No real strict nineteen-stage ordinary rooted
ERK12 tableau has all the original properties
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad q=2,\quad
 BF_6\subset K .
\]
Here \(B=\operatorname{diag}(b)\), and \(K\) is the
maximal clock-invariant part of \(L_5\), with
\(q=\dim(L_5/K)\). No premise about how early the
invariant primal core is visible is needed. The
full \(r=5,q=2,d\in U\) solitary case is included;
its genuine first-five core visibility follows
independently from the
[solitary chronology](../erk12-nineteen-five-head-solitary-failure-chronology/README.md#1-actual-first-five-debit-and-the-first-three-cutoffs).
Under exactly the displayed protected ranks and full
spread, the
[public automatic-neutrality lemma](../erk12-nineteen-full-spread-neutral-head-census/README.md)
gives \(BF_6\subset K\) if \(r\ge q+2\).
Thus as a corollary **all \(r\ge4,q=2\)** at these
flags are excluded, even with no assumption on
\(d\). The smaller \(r\) with nonneutral actual
\(BF_6\), other adjoint flags, and other width
nineteen families are outside the result.

## 1. Actual carrier and a causal retained test

Use \(C=\operatorname{diag}(c),\,Y=I-C\) and true
grade (size minus one). In the neutral census
\(U\) is the invariant core of \(F_6\), of
dimension \(7-r\), and
\(\mathcal H=K^\perp=\mathcal G+
\operatorname{span}\{\mathbf1^a:a\in\mathcal N\}\)
with \(\mathcal G\) the local pure carrier and
\(\mathcal N\) the seven fixed Lobatto nodes.
At \(q=2\) the actual flags are
\[
             L_4=K+\mathbb Rs,\qquad L_5=K+sP_1(Y),
 \qquad \dim K=3,\quad\dim\mathcal H=16 .
\]
The
[neutral fourth-failure result](../erk12-nineteen-neutral-fourth-failure-chronology/README.md)
excludes eighth rank sixteen and forces all
\(r+2\) effective head features visible strictly
before the fourth positive fixed failure.
These are physical prefix ranks, not counts of
distinct occupied clocks. Each actual rank
increment is either a core read, a new head,
or one of the fixed failures. Indeed on every
physical prefix the rank of \(\mathcal H\) is the
sum of restricted core rank, number of visible
heads modulo it, and prior fixed failures.
Each summand is nondecreasing and at most one
can increase at one physical stage.

Remove the three redundant local reads in the
restriction of \(\mathcal H\), retaining the physical
rank increments. The corresponding fill
\(\iota\) uses actual earlier same-clock proxies,
with projection \(\pi\) onto retained coordinates.
Indeed each redundant read is a combination of
earlier retained reads, and this can be done in
its own clock fibre since \(\mathcal H\) is invariant.
The three omitted-pivot normalized comparison
rows form a basis of \(K\). The fill commutes with
the clock and has image precisely \(\mathcal H\).
The comparison \(A_{\rm f}=\pi A\iota\) is strict:
replacing any omitted precursor uses only still
earlier retained coordinates. This is not a
rooted-order statement about \(A_{\rm f}\).

Choose \(b^*\) as in the
[actual reflected detector](../erk12-nineteen-neutral-reverse-failure-detector/README.md),
supported on each fixed fibre through its own
failure, with nonzero coefficient at that failure.
Reduce it by the three normalized \(K\) rows to
\(\bar b\) supported only on retained indices.
This keeps its support cutoffs and nonzero newest
fixed weights, since same-clock omitted proxies
only move coefficients to earlier coordinates.
Its endpoints carry only literal first and last
scores. Also \(\bar b-b\in K\).
Make \(s\) retained-supported by the same unique
representative. Its terminal read is zero because
the literal \(e_{19}\in E_6\); its localized
head and fixed detector reads are unchanged.
In particular \(s U=\bar b U=0\) in this comparison
(the first by genuine pure locality, the second
by the fixed-score construction).

For any \(P\) of degree at most four, the original
ordinary \(P\)-marked Fubini defect has true cost at
most five. Changing \(b\) to \(\bar b\) adds a row
in \(K\) and a marked \(K A\)-advance in \(L_5\),
since \(K\subset L_4\), \(L_4 A\subset L_5\).
Thus on the retained comparison
\(\bar b P(Y) A_{\rm f}-\bar b(JP)(Y)\)
has an affine multiplier of \(s\) by \(L_5=K+sP_1\).
Also \(sA_{\rm f}\) has an affine multiplier,
since the actual \(s\in L_4\).
These are original paid identities on the comparison,
with \(J\) integrating from zero.

## 2. Make every genuine core pivot individually silent

The coordinates here still retain their original
physical order. The projected invariant core has
a prefix-echelon basis chosen separately on each
numerical clock: each basis column \(u_i\) has
a distinct first nonzero read at some actual core
pivot \(p_i\). The positions \(p_i\) are exactly
its genuine core-rank increments, not failure or
head reveals by the rank formula in §1.

Process those pivots in increasing physical order.
If a basis column has nonzero pivot at \(p_i\),
clear its later read at an index \(\ell>p_i\)
of the same clock by the row operator
\[
           I-\frac{(u_i)_\ell}{(u_i)_{p_i}}e_\ell e_{p_i}^{\mathsf T}.
\]
This changes the **later** comparison row by the
earlier pivot, never the reverse. A later basis
column starts at a later pivot and has zero read
at \(p_i\), so is unaffected at this step.
Earlier processed columns are already coordinate
axes at their own earlier pivots and also unaffected.
The product \(S\) is lower unipotent, commutes with
the clock, and maps all \(U\) to the span of
those pivot axes. It fixes the terminal row of
the comparison because every \(U\) column is
terminal-zero. Strictness is preserved by the
comparison conjugation \(A_{\rm f}\mapsto S A_{\rm f}S^{-1}\)
since both changes of basis are lower triangular
and the old diagonal is zero.

Transform the retained rows \(s,\bar b\) by right
multiplication with \(S^{-1}\). Every original
paid identity just proved transforms by the same
right multiplication, since \(S\) commutes with
all polynomial marks. The transformed \(s,\bar b\)
are zero at each core pivot because they still
kill the transported \(U\). Each fixed comparison
score, transported as a row, has the same paired
reads on every transported localized detector.
The earlier support property is also preserved:
right multiplication by a lower triangular
same-clock matrix can only move that fixed fibre's
scores to earlier positions. This does **not**
assume \(S\) fixes a numerical vector of ones;
it is its exact pairing with each transported
column that is unchanged. Transformed columns
still have their first nonzero physical index
unchanged, because \(S\) is lower triangular
with diagonal one. Clocks of all single-clock
columns are unchanged.

One can now drop the silent pivot axes **from
the comparison only**. For every required
input \(\bar b P(Y)\) or \(s\), its transformed
row vanishes at all pivot axes; its advancing
row also vanishes there, by the just-transported
Fubini and \(sA_{\rm f}\) identities whose right
sides are marks on \(\bar b,s\).
Therefore its advance on the principal submatrix
of the noncore indices is exactly its full true
advancing row restricted to those indices.
The scalar model read and each fixed detector
pairing are unchanged on the transported and
then restricted columns for the same reason.
Those detectors' first indices are noncore
and remain their first physical indices.
Thus every needed donor equation, score and
strict support statement survives. This is not
a deletion claim about the original rooted
tableau. If the whole core was already visible
early, the same operation merely silences any
intervening early core pivots.

## 3. Exact two-node equations from the last true fixed donors

In the remaining ordered noncore comparison, the
last two nonterminal rows are the actual fifth
and fourth fixed failures \(j_5,j_4\): all heads
were visible before the fourth, and all core
pivots were silenced. Their genuine localized
detectors start at those same positions and see
no later nonzero same-clock retained row. Hence
the transformed \(s\)-reads there are nonzero,
and their transformed \(\bar b\)-reads are the
original nonzero detector pools divided by the
corresponding local detector coordinates.
Use \(u=Y_{j_5}>0,\ D=Y/u,\ w=Y_{j_4}/u\ne1\),
and divide the transformed score row by its
first true ratio \(\mu=\bar b_{j_5}/s_{j_5}\).
Call this normalized row \(\beta\) and denote
the remaining strict comparison, divided by \(u\),
by \(A_0\). The ratios at the first two reflected
donors are \(1,R\), with \(R\ne0\).

For any \(P\in XP_3\), subtract \(P(1)sA_0\)
from the true Fubini defect.
Its head multiplier is still affine.
The original primitive of \(P(Y/u)\) is
\(u(JP)(Y/u)\), so the scaling of \(A_0\) exactly
cancels that \(u\). The advancing input
\(\beta P(D)-P(1)s\) vanishes at the literal
terminal (since \(P(0)=0\), terminal \(s=0\))
and at the fifth donor at clock 1.
Consequently the advancing read is zero at
both fifth and fourth by strictness. Its two
normalized error values there are
\(-JP(1),-RJP(w)\). Thus the full row identity
is
\[
 (\beta P(D)-P(1)s)A_0
           =\beta(JP)(D)-s I_P(D),\qquad
 I_P=\operatorname{interp}_{1,w}(JP(1),RJP(w)).
                                                               \tag{1}
\]
The immediately preceding noncore rank reveal
before the fourth is either the third fixed
failure or the newest head. On its own genuine
single-clock localized detector, only the fourth
donor at \(w\) can have a nonzero advancing
contribution in (1).

## 4. Two impossible fixed gates

Write \(Q=X(X-1)\), \(T=X(X-1)(X-w)\), \(F=XT\)
for these normalized marks; \(T\) is distinguished
from the ordinary weight diagonal \(B\).
The \(T,F\) inputs in (1) vanish at the fourth
donor. If the candidate is a new head, its
genuine localized pure comparison has zero
\(\beta\)-pool and nonzero \(s\)-read by the
neutral census, preserved exactly in §2.
Hence both \(I_T,I_F\) vanish at its real clock.
They are affine and \(I_T(1)=JT(1)\ne0\).
Thus they are proportional, requiring
\(JT(1)JF(w)-JT(w)JF(1)=0\) by \(R\ne0\).
The complete fixed head guard in the replay
excludes this; the head clock is never tested.

If the candidate is the third fixed failure,
let \(z\) be its reflected normalized fixed
clock and \(Z\ne0\) its localized \(\beta/s\)
ratio. Both pools are nonzero by the genuine
fixed detector. With \(\alpha=(w-z)/(w-1)\),
\(\zeta=(z-1)/(w-1)\), (1) for \(T,F\) gives
\[
 Z JT(z)=\alpha JT(1)+R\zeta JT(w),\qquad
 Z JF(z)=\alpha JF(1)+R\zeta JF(w).
\]
Thus the actual two ratios are forced by
\[
 \begin{gathered}
 \Delta=\zeta(JT(w)JF(z)-JF(w)JT(z)),\\
 R=\alpha(JT(z)JF(1)-JF(z)JT(1))/\Delta,\qquad
 Z=\alpha\zeta(JT(w)JF(1)-JF(w)JT(1))/\Delta .
 \end{gathered}
\]
The pivot and both numerators are nonzero
by the fixed checks below. Let
\(H_P=ZJP(z)-I_P(z)\).
Equations (1) for \(Q,X\) on that same genuine
comparison require the same advancing coefficient
\(t\) on the fourth donor, hence
\(H_Q=R Q(w)t,\ H_X=(Rw-1)t\).
The necessary independent gate
\[
                        (Rw-1)H_Q-RQ(w)H_X=0                 \tag{2}
\]
is impossible under those fixed guards.

[replay.py](replay.py) checks all 60 ordered distinct
triples of the five reflected fixed interior roots
of \(132X^5-330X^4+300X^3-120X^2+20X-1\), before
division by the fifth clock \(u\). With columns head,
\(\Delta\), both ratio numerators, gate (2), and
\(JT(1)JT(w)JT(z)\), the products are
\[
 (453,208,208,453,257,48)\bmod479,\qquad
 (44,93,93,44,405,260)\bmod491 .
\]
Each factor is individually checked nonzero.
At a place above either split prime in the
original fixed field, 132 and \(u\) are units,
all roots are integral, and the five reductions
are distinct and exhaust the fixed list.
All fixed rational denominators and the
Cramer pivot are units. Thus a vanishing
original gate gives an excluded zero, without
reducing any unknown real tableau coefficient.
There is no condition on ordinary individual
weight signs or repeated clocks.

This is a written proof with standalone exact
arithmetic. It does not modify the unrestricted
real stage interval **19–21** and does not
assert a native Lean tableau theorem.
