# Unit-repeat folding closes the late fifth surplus ERK12 two-head one-escape chart

**Result.** At real strict width nineteen and ordinary rooted order
twelve, suppose \(f_5=5,f_6=6,\ r=2,f_4=4\), at least seven
active numerical labels of \(\ell=bA-b(I-C)\ne0\), and the
localized one-escape form \(W=\operatorname{Ann}(E_6)
=\ell P_4+\mathbb R\sigma\) with \(\sigma\) supported at unit.
If the actual \(L_4\) has its minimum rank four and \(L_5\)
its full rank six, the tableau is impossible, allowing
all actual repeated active unit peers.
Together with the
[nonunit repeat exit](../erk12-nineteen-minimal-sixth-r2-one-escape-full-fifth-repeat-nonunit/README.md),
the [other first-fifth surplus exit](../erk12-nineteen-minimal-sixth-r2-one-escape-full-fifth-late/README.md)
and the
[minimum fifth closure](../erk12-nineteen-minimal-fifth-repeat-quiet/README.md),
this removes both many-label one-escape normal forms for
\(r=2,f_4=4\) whenever actual \(L_4\) is minimum.
It does not remove a surplus already active by grade four
or change the real **19–21** interval.

Use actual rooted grades and \(Y=I-C\).
The [head fit proof](../erk12-nineteen-minimal-sixth-r2-one-escape-quiet-tail/README.md)
gives a true grade-four \(g=G(c)-h\) of nonzero
model \(G\in P_4\), supported only at quiet sites
or the exceptional numerical fibre. The positive
test \(g(C-1)^2 G(c)\) forces at least one quiet
living row: otherwise its numerical weight is zero
while its integral is positive.
All active off-exception clocks are individually
distinct, by the local \(E_6\) fit, and the true
\(\ell P_{10}\mathbf1=0\) requires at least twelve
original nonzero pools since there are off-exception
singletons. We retain that original count, not a count
of artificially assigned comparison weights.

## 1. Fold all active unit peers, repairing only the first advance

Drop only original \(b=\ell=0\) positions first.
The true \(L_d=\ell P_{d-1}\) for \(d\le4\) makes
every positive-cost \(b\)-word through four
\(\kappa bY^d+\ell P_{d-1}\).
All intermediate states restrict exactly.
Normalize the strict reverse comparison by \(\ell_i\)
at active positions and by \(b_i\) at quiet living
positions. On active unit peers the normalized
positive-cost read is polynomial in \(y=0\), since
the nominal part \(\kappa (b_i/\ell_i)y_i^d\)
vanishes. Thus every such state copies on the whole
active unit fibre, without assuming equal \(b_i/\ell_i\).
So do the true inputs and outputs of \(N y^m\),
\(0\le m\le2\), where this notation at active rows
means the normalized \(\ell\)-advance.
The two true fifth generators \((\ell Y^3)A\) and
\(\ell_5=bY^4A-bY^5/5\) also retain their individual
reads at every quiet position: their inputs
\(\ell Y^3,bY^4\) copy, even if their output does not.
No full fifth-word budget after folding is claimed.

Keep the earliest reverse active unit peer and copy
its normalized read to the other peers. The folded
reverse operator is \(\pi N S\), which is strict
because no copy lies earlier in reverse order than
its representative. Its exact positive-cost states
unnormalize with any nonzero amplitude \(\ell_*\) at
the new unit representative and the unchanged other
normalization amplitudes. Marks used in the
four-cost tail proof are unaffected at unit, so
\[
    \ell Y\mathbf1=0,\quad bY\mathbf1=1/2,\quad bY^2\mathbf1=1/3
\]
remain exact. All positive-cost words starting \(Y\)
transfer exactly. Words starting \(A\) must use the
transported first row \(B_1=bY+\ell=bA+e\),
then the exact subsequent operations.
Choose the normalized unit ratio \(\bar r\) below;
it has no effect on the positive-cost states
or on those scalar sums, because the altered unit
has \(y=0\).

## 2. The early error can always be calibrated when four active slots remain

Let \(j\) be the original last quiet living row, still
retained. If at least four active positions follow
it after the fold, the first four reverse positions
are all active, with distinct clocks.
The literal terminal of this tail is original, living,
and has \(T=y_{\rm term}\ne0\) and \(r_{\rm term}=-1/T\);
it is not removed in the unit collapse.
We can arrange \(e=0\) on the first three reverse
positions, and on the first four unless the unit
representative is second.

If that unit representative has reverse position
four or later (or there is no active unit), just
keep the earlier rep's original ratio; no removed
unit donor affects the first four receives.
If the unit is second or third, the only possible
early change comes at the very next distinct active
receiver \(q\). If it precedes all other original
unit peers, the same choice of ratio already
preserves that read. Otherwise we match the actual
\(N r\) read at \(q\) by the folded unit ratio;
it is possible because the aggregate normalized
unit tap into \(q\) is nonzero.

For completeness the aggregate assertion does not
require exactly two unit peers.
If unit is second, the two genuine first rows \(T,0\)
give \(D_1=Y-T,\ R_1=T-Y/2\) from the true
\(N1=D_1,\ N(r y)=r y^2/2+R_1\) formulas as in
[the two-row unit calibration](../erk12-nineteen-minimal-sixth-two-escape-r2-nonpoly-complete/README.md#3-the-unit-pair-clears-the-accessory-and-admits-the-first-advance-repair).
If the aggregate unit tap into \(q\) vanished,
only the terminal would contribute to \(N1(q)=q-T\),
and the actual \(N(r y)(q)\) would give \(r_q q=-1\).
Then \(g_0=y(\ell+by)\) is zero on the whole reverse
prefix through \(q\), at every unit peer as well.
The exact unnormalized relation
\(N g_0=y g_0/3+\ell(D_2+R_2-y^2/3)\)
on three distinct active sites \(T,0,q\) removes the
polynomial error. Strictness forces \(g_0=0\),
contradicting its actual sum \(1/3\).

If unit is third, the first two nonunit clocks are
\(T,p\), and the first four distinct retained clocks
are \(T,p,0,q\). If the aggregate unit tap to \(q\)
vanished, affine interpolation of the two inputs
\(r y,r y^2\) on the only two nonunit donors
\(T,p\) gives actual equal advances on those four
distinct receiving rows. At the chosen first unit
row there is no unit predecessor; at \(q\) all their
affine reads have aggregate zero and their marked
\(r y^m\) reads are each zero.
Subtract \(R_1,R_2\) from the respective affine-input
advances to obtain \(Z_1,Z_2\in P_2\) with
\(Z_m(y_i)=r_i y_i^{m+1}/(m+1)\) on those four rows.
Thus \(3Z_2=2Y Z_1\) exactly.
So \(Z_1\) is affine, \(Z_1(0)=0\) and
\(Z_1(T)=-T/2\), forcing \(r_i y_i=-1\) at
all nonzero clocks of that prefix.
This is the same forbidden strict equation for
\(g_0=y(\ell+by)\).
Hence the aggregate unit tap is nonzero.
The ratio can be matched at \(q\), and none of
the earlier retained receiving rows changes
from that ratio choice by strictness.
This proves precisely the required first-error support.

## 3. The true fifth generator makes a nonzero inlet already unit

If after these folds at least five active positions
follow \(j\), the five-position
[repaired four-cost tail](../erk12-nineteen-minimal-sixth-two-escape-r2-nonpoly-complete/README.md#4-the-distinct-five-slot-calculation-survives-the-permitted-first-error)
applies and contradicts. Its first-error support was
just earned (first three zero; first four zero unless
second reverse clock is zero). Thus at most four
distinct active positions follow \(j\).

Suppose \((\ell Y^3)A e_j\) is nonzero.
All its retained actual one-step reads were preserved.
It lies in the true original \(W=\ell P_4+\mathbb R\sigma\);
since \(j\) is quiet, its original \(\sigma_j\ne0\)
and hence \(j\) is already at unit.
The other three advance marks vanish by minimum \(L_4\),
so exactly four later distinct active positions are
required and \(A e_j\) there is their nonzero
four-node barycentric column.
The actual first two reverse polynomial pivots are
nonzero (the first three exact \(N r\) reads and
global marked identities suffice).
The [four-inlet Newton path](../erk12-nineteen-minimal-sixth-two-escape-r2-unit/README.md#3-a-four-site-tail-with-a-true-quiet-inlet-is-impossible-even-at-a-repeated-clock)
therefore has a nonzero full advance into the actual
last \(b\)-read, giving \(bA^4 e_j\ne0\).
Its lower pivot propagation uses corrected cost-three
reads on the barycentric inlet; these are identical
here since the relevant error evaluations occur
on later slots where \(e=0\).
But \(B_4e_j=bA^4e_j\) because \(A^3 e_j\)
is on the last position with \(e=0\), and the genuine
fourth ordinary word at unit quiet \(j\) is zero.
Contradiction. No same-clock first-successor
commutator case is needed: this nonzero fifth inlet
has already made \(Y_j=0\).

Hence the true fourth inlet vanishes at \(j\),
and all four lower/upper \(\ell\) marks give
zero outgoing column into later active positions
in the comparison. There are no later quiet living
rows. In particular the *true* marked \(bY A\) read
is zero; it gives \(b_jY_j^2/2=0\), so \(j\)
is unit. The entire true \(\ell_5\) read is zero
there as well, by the proved single-step retention
and \(bY^4\) on that zero outgoing column.
Because \(L_5\) is full, both fifth generators
cannot vanish at a quiet \(\sigma\)-active slot.
Thus the actual original \(\sigma_j=0\), and
\(e_j\in E_6\) literally.

If exactly four active positions remain after it,
remove the quiet unit \(j\) for the same four-cost
word purposes. Its contribution to any extra
first \(A\)-error begins before those four physical
positions, so the calibrated first-error support
there is unchanged (the active unit fold was already
performed). If there is a fifth active position,
the exact repaired tail contradiction applies as before.
Otherwise there is a penultimate quiet living
stage \(i\) with precisely those four active successors
in the comparison after deleting \(j\).
Apply the fourth-inlet argument there: nonzero
inlet implies \(\sigma_i\ne0\) by the original row
and forces \(Y_i=0\), conflicting with the paid
nonzero fourth chain. All relevant marked and
fifth single-step inputs were zero at deleted \(j\).
Thus its fourth inlet is zero, the true \(bY A\)
makes \(i\) unit and the true \(\ell_5\) at \(i\)
vanishes (including the original deleted \(j\), where
\(bY^4=0\)). Again full fifth rank makes \(\sigma_i=0\).
These two original \(e_i,e_j\in E_6\) at unit
have all actual \(U,h\) reads zero by their
nonzero \(b_i,b_j\) and the pure grade-four
products against literal \(E_6\) axes.
Their \(E_6\) reads agree, giving a nonzero local
contrast in \(W\) on two coordinates where all
of \(W\) vanishes. This is impossible.
Thus at most three original active labels have
any member later than \(j\), since every folded
label retains its latest physical representative.

## 4. The earlier original nonzero pools supply the actual marker budget

Of at least twelve original nonzero pooled
\(\ell\)-labels, at least nine occur wholly before
\(j\). At each earlier nonzero off-exception label
there is a genuine effective reveal, since \(U\)
has pointwise zero active read there.
If the unit exceptional label is counted with
nonzero pooled amplitude, use the actual weighted
\(\ell\)-pool of **its original active coordinates**:
for localized \(u\in U\), \(\ell\odot u\) is a multiple
of \(\sigma\), with zero constant; it is supported
within that active pool if nonzero.
Thus the combined read kills \(U\) there and has
nonzero constant, an effective reveal.
As in the
[nonunit folded reveal proof](../erk12-nineteen-minimal-sixth-r2-one-escape-full-fifth-repeat-nonunit/README.md#3-the-actual-nonzero-pools-restore-the-forward-reveal-count),
remove at most one numerical origin, leaving at least
eight actual earlier reveals.
This contradicts the true delayed \(XD\) marker
condition on the original \(e_j\in E_6\) at unit.
No graded assertion was made on a synthetic full
fifth comparison tableau.

[RepeatUnitFullFifth.lean](RepeatUnitFullFifth.lean)
checks the exact phase and chronology arithmetic
on stock Lean. The rooted and real tableau arguments
are written.
