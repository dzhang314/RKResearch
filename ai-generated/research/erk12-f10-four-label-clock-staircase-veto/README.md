# The four-label two-mean F10 tail also fails

For the genuine [four-contact F10 bank](../erk12-f10-four-contact-two-means),
a strict compensated nine-row tail of ordinary order 12 cannot
have exactly four distinct noncontact labels. We use the two
literal actual size-six source directions, not just the scalar
quadrature. Along with the prior label exclusions this leaves
only three noncontact labels in this topology. There is no
assertion about arbitrary 19-stage methods.

## 1. A general true low-rank staircase veto

Use the definitions of \(M,C,\lambda,U,L,S_j,D,\Delta\) from
the [five/six-label proof](../erk12-f10-six-and-five-label-closures).
We first prove an auxiliary statement which also applies at
three labels: assume the first primitive is exact \(D=0\),
every actual through-five deviation pools to zero, and its
true span has
\[
               \bigl(\dim S_2,\dim S_3,\dim S_4,\dim S_5\bigr)
                                =(1,2,3,4).              \tag{1}
\]
Assume some pooled ordinary weight at a nonzero clock is
nonzero, and in the rank-one pure triple argument below use
the available two distinct nonzero live group masses (the
actual scalar rule here guarantees at least three live
noncontact groups). These are enough to contradict (1).

Neither \(S_3\) nor \(S_4\) can be \(C\)-invariant. If \(V\)
is one of these invariant subspaces, take its strict
earliest-pivot baseline \(\pi M J\), which preserves the
actual pooled ordinary weights. The true \(M V\) lies in
the next span, of rank only one more, so the correction to
each projected pure equation is a multiple of one column.
The pure errors of grades two and three are already
removed, and the grade-four error in that projection is
at most that same one column. Thus the three actual pure
powers \(j=1,2,3\) satisfy the rank-one pure triple of the
five/six-label proof, impossible.

If \(\Delta\) is supported on just one clock, \(C\Delta\)
stays on its line. Then \(h=M\Delta\) supplies the second
direction: otherwise the line would be invariant and
the strictly projected quotient would pay two primitives
exactly. Since \(S_3,S_4\) are not \(C\)-invariant,
\[
 S_3=\langle\Delta,h\rangle,\quad
 S_4=\langle\Delta,h,Ch\rangle,\quad
 S_5=\langle\Delta,h,Ch,C^2h\rangle .
\]
The first raw nonzero weighted clock is the first support
of \(\Delta\). In its units, the true grade-three pure defect
is \(g=\alpha h+2\Delta/3\), as evaluated at that row.
Thus the strict one-pivot construction and all the original
normalized receipts in Sections 1–3 of the
[seven-label finish](../erk12-f10-seven-label-single-hidden-veto)
apply unchanged. We do not need \(Uh\ne0\): the three
independent \(h,Ch,C^2h\) have at least three distinct
raw \(h\)-clocks, preserved by the pivot because \(h_A=0\).
This supplies the third actual rough clock. The regular
determinant and both early-zero equations fail. In the
singular case its exact propagation gives
\((U\lambda)_i u_i^2=\kappa\,u_i (Uh)_i=0\)
for every group, since \(Uh=0\) here. This contradicts
a nonzero-clock live group. No extra scalar degree or
cardinal integration is needed.

If \(\Delta\) has more than one clock, \(S_3\) is exactly
\(\langle\Delta,C\Delta\rangle\). Noninvariance successively
forces \(C^2\Delta\) and \(C^3\Delta\) into the next new
rung. Thus
\[
        S_j=\langle\Delta,C\Delta,\dots,C^{j-2}\Delta\rangle,
                         \qquad j=2,3,4,5.               \tag{2}
\]
There are at least four distinct raw rough clocks
(\(\Delta\ne0\)), at least three of them nonzero.
True through-five relative equations now have exactly
degree \(|w|-2\) against \(\Delta\). In particular the
five initial normalized equations of Section 3 of the
[eight-label proof](../erk12-f10-eight-label-two-mean-veto)
are earned, and the true grades three through five give
all the three marked reads \(M C^i\Delta,\ i=0,1,2\).
Before a deciding early receipt with at most three distinct
rough predecessors, these three reads eliminate any
nonrough sensor's effective taps on rough data. Its next
pure \(MC\lambda\) receipt then forces zero ordinary mass
at a nonzero clock. They also make any rough equal-clock
repeat identical in its *summed normalized taps* on these
same histories: subtract the earlier normalized row padded
by zeros and invert the three marks on the distinct older
labels. At a nonzero repeat this gives equal \(\lambda/\Delta\)
by the first pure equation, and at a repeated rough zero
the tested positive pure inputs \(Y^j\lambda/\Delta\)
are zero regardless. Alternating these arguments is an
induction from the first actual rough donor, not an assumption
of equal original rows.

We can therefore use the original four-receiver and
rough-zero algebra pinned in the eight-label proof.
If the first four distinct rough clocks are nonzero,
the regular \(k\ne0,1/2\) fourth determinant fails.
If the first rough zero arrives after one, two, or three
distinct nonzero donors, the respective first- or next-row
zero checks fail: after one they use the next **two** fresh
nonzero labels; after two they need the next **one**; after
three the regular two residuals already reject zero.
These labels are available since (2) gives three distinct
nonzero rough clocks even if zero is among the first four.
If regular \(k\) has more nonzero rough histories before
zero, the fourth nonzero has already failed.
For the exceptional \(k=0,1/2\) outside those early-zero
failures, the original propagated law \(r=-2/Y^p\),
\(p=2,1\), holds on every nonzero rough row. Its marked
version propagates through every later rough zero and kills
any later nonzero sensor by its exact next pure read.
These are the literal exceptional equations of the earlier
proof, with no condition on the sign of a mass. Pooling
\(\lambda T^{p+e}=\mathrm{const}\,T^e\Delta\), with
one extra \(T\) if there was a rough zero, now gives zero
at every group because \(U\Delta=0\). Again this contradicts
a live ordinary nonzero clock. This proves the auxiliary
staircase veto.

## 2. Four labels force the forbidden staircase

The five/six-label proof shows that any remaining four-label
tail must have \(US_5=0\), \(D=0\), \(\dim S_4=3\), and
\[
                  \operatorname{rank}(UM|_L)=2 .
\]
Here \(\dim L=5\), and \(S_5\) has rank at least four
by strict growth. It remains to rule out rank five.
Suppose \(S_5=L\). All deviations vanish before and at
the first live raw coordinate, whose reflected clock is
zero by \(D=0\). Thus \(L\) is supported strictly later
than that coordinate. In particular the coordinate is
a single noncontact group at zero: a raw contact or
repeat would have a vector of \(\ker U\) nonzero there.
That group's row of \(UM|_L\) is zero by strict chronology.

For each **actual** size-six source \(f\) in the two-dimensional
head space \(H_6\), the real paired high covector is
\[
              \eta_f=M^{\mathsf T} E f-E(J_X f-\ell_f).
\]
The cubic \(\ell_f\) interpolates the true primitive at all
four contacts, so the last vector kills \(L\), as does every
clock-based evaluation vanishing on the contacts. Hence
\(\eta_f|_L\) is exactly the pairing of \(UM|_L\) with the
grouped values of \(f\). Both \(\eta_f\)'s kill \(S_5=L\).
On the other three noncontact groups the evaluation of
\(H_6\) has rank two: each \(f\in H_6\) is divisible by
\(K_4\), the quotient has degree at most two, and evaluation
at three distinct points is injective for that quotient.
It follows that the image of \(UM|_L\), already zero at the
origin group, has rank at most one. Contradiction.
Thus \(\dim S_5=4\), and actual strict growth from
\(S_2=\mathbb R\Delta\) forces \(\dim S_3=2\).
This is precisely (1), already excluded.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use Python 3 and SymPy, and set RK_RESEARCH_DIR to the
canonical research directory if needed. The checker pins
the three exact earlier algebra packets and independently
checks the clock-mark determinant and the literal paired
restriction on a signed example. The arguments here are
exact mathematics, not an unrestricted width-19 claim.
