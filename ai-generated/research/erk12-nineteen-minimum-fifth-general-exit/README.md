# Paid positive-state folding and a second shift exclude the many-label minimum fifth adjoint

**Result.** Let a real strict tableau have ordinary rooted order
twelve and nonzero first reflected residual \(\ell=bA-b(I-C)\).
Assume the true adjoint flag is
\[
                L_d=\ell P_{d-1}(Y)\quad(1\le d\le5),\qquad Y=I-C.
\]
If its individually \(\ell\)-active physical stages have at least
six distinct numerical labels, this is impossible. The number of
stages, the pure ranks, the terminal clock or weight, the individual
multiplicities, and the (possibly zero) pooled \(\ell\)-sums are
not hypotheses.

In particular, this completes the real width-nineteen nonaligned
cyclic \((f_5,f_6)=(5,7)\) chart, including the seven balanced
labels, the numerically unit terminal, and genuinely nonpassive
active repeats. It also excludes the remaining many-label
**minimum** fifth-adjoint alternative in the \((5,6)\) backward
dispatch. It does not cover an earlier adjoint surplus,
an at-most-two-label minimum flag, or first-adjoint alignment.
The unrestricted real interval remains **19–21**.

Use rooted grade equal to size minus one, and
\(P_j=\mathbb R[Y]_{\le j}\).
The argument acts on a strict bank of actual reverse word states
and its scalar functional. Its shortened bank is **not** an
ordinary rooted tableau.

## 1. Exact positive states after removing all quiet coordinates

For right words of cost \(1\le d\le5\) on \(b\) in \(A,Y\),
the original actual state has the form
\[
                   \kappa bY^d+\ell p_d(Y),\qquad \deg p_d\le d-1,       \tag{1}
\]
where \(\kappa\) is its reflected upper-primitive scalar factor.
Appending \(Y\) multiplies the model by \(Y\), and appending \(A\)
takes its primitive from zero. This is the
[actual word recurrence](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md#1-true-word-states-and-why-all-intermediate-applications-still-transfer):
ordinary primitive differences and one extra genuine mark or
advance lie in the next true adjoint room. Also any word on
\(\ell Y^j\) lies in the actual \(L_{j+1+d}\) if its additional
cost \(d\) satisfies \(j+1+d\le5\).

The
[minimum-fifth quiet theorem](../erk12-nineteen-minimal-fifth-repeat-quiet/README.md)
implies that every \(\ell\)-quiet original stage has either \(b_i=0\)
or \(Y_i=0\), with repetitions permitted. The theorem needs only
four distinct active labels, supplied here. Every state (1), every
state on the marked \(\ell\) input just described, and every positive
mark \(bY^j\), vanish on all such original quiet coordinates.
For those words restrict the reverse strict transpose \(N\) to
the active coordinates; each intermediate input has zero reads
at the deleted positions. The first positive \(A\) state from \(b\)
is the already known \(B_1=bY+\ell\), not necessarily the
advance of the restricted \(b\) under this \(N\).
Every subsequent advance is exact. The first \(Y\) state is
the actual mark \(bY\). This distinction is retained throughout
the first-repeat proof.

On these coordinates conjugate \(N\) by
\(\operatorname{diag}(\ell_i)^{-1}\) and write its ordinary row
data as \(a_i=b_i/\ell_i\).
After conjugacy the normalized \(\ell\) column in reverse order
is the all-one vector, and the positive state (1) has reads
\(\kappa a_i y_i^d+p_d(y_i)\).
The normalized scalar evaluation of any such state \(u\) is
\(\omega^{\mathsf T}u\), initially with \(\omega_i=\ell_i\).
This is not the normalized all-one vector. In particular the
bank retains the original true sums
\[
 \begin{gathered}
                \omega^{\mathsf T}Y^j\mathbf1=0\quad(0\le j\le10),\\
                \omega^{\mathsf T}(a y^j)=1/(j+1)\quad(1\le j\le 4).
                                                                    \tag{2}
 \end{gathered}
\]
All entries \(a_i y_i^j\) are pointwise reads; all sums here
are original ordinary moments after the indicated transport.
No sum of the unmarked normalized \(a\) is required.

## 2. Fold even balanced active fibres without introducing new weights

Suppose a clock still repeats; choose the first repeat in the
**current reverse physical order**. Let \(i<j\) be its two
reverse positions with common reflected clock \(t\). The other
positions strictly earlier in reverse order than \(j\) all have
distinct clocks, and all are normalized active sites.

At nonunit (\(t\ne0\)), \(a_i=a_j\). To verify this use the
published
[five-cost same-clock contrast test](../erk12-nineteen-minimal-fifth-repeat-quiet/README.md#1-the-quiet-tail-test-applies-to-a-same-clock-contrast-as-well)
on \(v=e_j-e_i\) in the dual **primal** test space of this reverse
bank. It is an actual clock eigenvector, kills all normalized
\(\ell\) marks, and its \(a\)-read is \(a_j-a_i\).
Its strict primal successor suffix is exactly the reverse
positions strictly earlier than \(j\), including \(i\), at
individually distinct active clocks. The cited test needs no
quiet stage elsewhere; it applies to this same-clock contrast.
In detail, if \(a_j-a_i\ne0\) then its projected first primitive
and four \(\ell\)-advance marks force at least five successors.
The five-successor two-dimensional commutator gives the
nonzero factorial discrepancy, also when the first successor
itself is the other member of the repeat. For more successors,
the \(B_4\)-vanishing propagation applies to the distinct
successor suffix and kills the nonzero \(B_5v\).
These assertions use the corrected positive \(B_1\), actual
\(B_k=B_1 A^{k-1}\) within the comparison, and exactly the
nonzero scalar sums \(\ell Y=0,\ell Y^2=0,bY^2=1/3\)
against the comparison constant. Thus they apply with the
functional \(\omega^{\mathsf T}\) in (2), including zero or
negative entries of \(\omega\). No step in the test divided by
an entry of that functional; its nonzero active factor here
is the normalized \(\ell\) input, with each read **one**.

Consequently all positive-cost states (1) copy on the pair.
They also copy at unit (\(t=0\)), without any equality of the
unmarked \(a\) reads, since \(d>0\). Every marked \(\ell\)-state
copies on the pair by its polynomial form. Keep the earlier
reverse position \(i\), restrict via \(\pi\), and let \(S\)
copy this retained read to the discarded position \(j\).
In the new ordering \(\pi N S\) is strict: each pre-fold donor
copied from a representative is no earlier in reverse order
than its representative, and every actual pre-fold donor of
a retained receiver was strictly earlier than that receiver.
Thus all possibly overlapping and interleaved repeats are
allowed. The maps commute with the clock marking, and
\(S\pi\) fixes every incident paid input and output just listed;
advances on them transport exactly. Set the new dual moment
vector to \(S^{\mathsf T}\omega\). If \(u\) is one of these
copying states, then
\[
                (S^{\mathsf T}\omega)^{\mathsf T}\pi u
                     =\omega^{\mathsf T}S\pi u
                     =\omega^{\mathsf T}u.                            \tag{3}
\]
In particular (2) persists with \(\omega_i+\omega_j\) at the
representative. A zero resulting \(\omega_i\) presents no
problem; it is an entry of the **moment functional**, not
the nonzero normalization factor for any state. We never
unnormalize by the pooled amplitude or perturb it. At unit
keep the earliest \(a_i\), but use it only in positive powers
of the clock. These are enough for all subsequent word tests.

Repeat until all represented clocks are different. Each fold
keeps the whole label set, every paid positive state through
five and all of (2). This folds no primal rooted vector and
asserts no primal quotient. If all separate \(\ell\)-pools
were initially zero, the final \(\omega\) is zero, already
contradicting the true \(bY^2=1/3\) read. The remaining shifted
argument permits arbitrary mixtures of zero and nonzero pools.

## 3. Two shifted truncations always give a contradiction

Switch to row notation in primal order for the final **comparison**
(the transpose of its normalized strict reverse operator).
Write \(b\) now only for the row of representative ratios
\(a_i\), \(e\) for the normalized marked generator (all ones),
and \(\omega\) for the primal-ordered moment column. In this
notation (2) refers to \(eY^j\omega,bY^j\omega\).
The first advance of this comparison's unmarked \(b\) is
still not used. Put
\[
                         \beta_1=bY+\alpha e
\]
with \(\alpha\) chosen to kill its last coordinate. Its
already-paid positive states and all their legal operations
are exactly transported from the original bank by (1)–(3).
For \(m=1,2\), on a row of the form
\(\beta_m=bY^m/m!+eS_m(Y)\), \(\deg S_m\le m-1\), a
zero-density right word difference of further cost
\(1\le d\le3\) is in \(eP_{m+d-1}\).
Indeed the original \(b\)-part has total cost \(m+d\) and
the marked \(e\)-part starts at cost at most \(m\).
Everything through those terms is paid since \(m+d\le5\).
The two terms may be combined before acting or evaluating
because the direct transported comparison is linear.

After the terminal zero of \(\beta_1\), strictness and the
clock diagonal keep **every** right word on \(\beta_1\)
zero there. Any zero-density polynomial representing such
a difference thus has a root at that clock. The same holds
for a second dropped coordinate once the actual \(\beta_2\)
below vanishes on the last two. If \(m\) distinct late roots
are dropped, the differences, on the retained coordinates,
lie in
\[
                    e\prod_{a=1}^m(Y-t_a)\,P_{d-1}.
                                                                    \tag{4}
\]
Retain the strict prefix, restricting \(\omega\) as well.
For \(h_m=(m+1)\beta_m A-\beta_m Y\), (4) in cost one
makes it either zero or a nonzero multiple of its displayed
generator. The latter is active at **all remaining** distinct
clocks, hence in the last four (there were at least six,
and at most two have been dropped). Its true marked sum
\(h_mY\omega\) is zero, since it is the transported read of
an original \(\ell P_{m}\) row marked once and all these
scalar moments vanish in (2). The two moments
\(\beta_mY\omega\) and \(\beta_mY^2\omega\) are respectively
\[
                       \frac1{m!(m+2)},\qquad \frac1{m!(m+3)};
\]
the correction \(eS_m\) adds zero by (2).
These evaluations are unchanged by truncation: all relevant
states are zero at discarded positions, not merely at their
weighted sum.

Thus if \(h_m\ne0\) the
[weighted three-cost terminal veto](../erk12-nineteen-five-pure-distinct-active-exit/README.md#1-the-weighted-three-cost-obstruction)
applies to this bank. Its proof uses (4), the genuine low
three moment reads just checked, and a strictly causal operator;
no weighted rooted tableau is a premise of those algebraic
steps. In particular strictness supplies the terminal relation
\(h_m=-(\beta_m)_s y_s\) on its nonzero terminal read, regardless
of whether the **original** terminal was unit, raw, or eliminated.
This is a contradiction, forcing \(h_1=0\).

Because \(\beta_1\) and \(\beta_1A\) already vanish at the
first dropped coordinate, \(h_1=0\) holds on the whole
comparison as well. Put
\[
             \beta_2=\beta_1 A=\beta_1Y/2=bY^2/2+\alpha eY/2 .
\]
It vanishes at the last two comparison sites: the first as
before, the second by the actual strictly earlier support of
the \(A\)-advance. Its two clock roots are distinct. Apply
(4) with \(m=2\) and the same veto to obtain \(h_2=0\).
Then \(3\beta_2 A=\beta_2Y\) globally. A last nonzero read
of \(\beta_2\) would have to be at clock \(Y=0\) by strictness.
But the displayed formula vanishes at every such coordinate.
The nonzero paid \(\beta_2Y\omega\) rules out \(\beta_2=0\).
This is the final contradiction.

## 4. Width-nineteen dispatch and verification scope

For exact nonaligned cyclic \(W=\ell P_4=\operatorname{Ann}(E_6)\)
with \(f_6=7\), it follows from the genuine consecutive marks
and inclusion \(L_5\subset W\) that the adjoint ranks and rooms
are as in the theorem; one uses five or more distinct
active labels to get the required rank five. Exactly five
would make \(L_5\) invariant. Its true next gain is at most
two but the
[lagged invariant Hermite detector](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md#2-invariance-at-genuine-minimum-grade-five-is-impossible)
gives three, using the ordinary reflected moments.
Thus the six-label threshold holds. This argument is
independent of \(f_5\), the terminal clock, and whether
earlier primal folds were possible. In particular it completes
all the cyclic \((5,7)\) cases of the previous ingress.
The many-label minimum \((5,6)\) alternative is already
exactly \(L_d=\ell P_{d-1}\) with at least seven distinct
active labels by the
[backward dispatch](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md#3-exact-consequences-for-the-minimum-rank-census).
The theorem needs no numerical equality \(W=L_5\), so it
also closes that alternative, without trying to interpret
its unused noncyclic accessory as grade five.

[PositiveFoldBudget.lean](PositiveFoldBudget.lean) checks
the representative-order implication, exact additive dual
update, positive mark copying at unit, and final physical
and paid degree budgets over stock Lean. The general word,
support, and rooted-order argument is written.
