# Raw and earlier-anchored scored missing-head pairs can be shortened

**Result.** Retain all hypotheses of the [invariant eighth latest-head
localization](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-missing-head/README.md).
Suppose the missing head shares its clock \(\xi\) with exactly one
redundant coordinate \(i\in\{j,18\}\). Then its physical pair \(t<i\)
cannot be raw, and it cannot be scored at a fixed **nonunit** clock.
More generally in the scored case it is impossible if any original
stage \(a<i\), different from \(t\), has clock \(\xi\) and genuine
quadratic defect \(d_a=0\). Thus with one matched redundancy the
necessary alternative is a scored pair at a nonfixed clock, or a
scored unit pair with \(i=j\); in either situation every earlier
same-clock anchor outside the pair must have nonzero \(d\).
Two matched redundancies remain outside this result. The
unrestricted real interval remains **19–21**.

Grades below are rooted size minus one. All actual comparisons at the
missing pair use the original \(E_8\), not assumed order-equivalence
through the last weighted windows.

## 1. An affine re-anchor for an actual inert pair

The following row operation is useful independently of this chart.
Take actual stages \(t<i\) whose numerical Butcher weight vectors
agree through grade \(k\), and an anchor \(a<i\), \(a\ne t\).
Write \(S\) for the identity with row \(i\) replaced by
\[
                   e_a^{\mathsf T}+\beta(e_i-e_t)^{\mathsf T},
                   \qquad\beta\ne0 .                           \tag{1}
\]
The matrix \(S\) is invertible lower triangular, fixes the constant
and satisfies \(S^{-1}e_i=\beta^{-1}e_i\).
The modified \(A'=SAS^{-1},\ b'=bS^{-1}\) are actual strict explicit
coefficients and satisfy \(b'S=b\). Their actual clock is \(Sc\);
it need not equal \(c\) in the raw version of this operation.
For arbitrary columns \(u,v\), put
\(\Delta u=u_i-u_t,\ \Delta v=v_i-v_t\). The sole possible product
transport discrepancy is on row \(i\), with exact formula
\[
 (S(u\odot v)-(Su)\odot(Sv))_i=
 \beta\bigl[\Delta u(v_t-v_a)+\Delta v(u_t-u_a)
                      +(1-\beta)\Delta u\,\Delta v\bigr].     \tag{2}
\]
This is an identity on original vectors, including grade zero.
Unary extension has exact linear conjugacy on any vector.

**Raw version.** If \(k\ge1\) and \(b_i=bAe_i=0\), every
actual rooted vector transports exactly through grade \(k+1\).
Indeed at any nontrivial rooted product of total grade at most
\(k+1\) both factors have grade at most \(k\), and both differences
in (2) vanish. At grade \(k+2\), all child errors are zero and
(2) gives at most \(e_i\). At grade \(k+3\), a unary root can
propagate this sole earlier error into \(A'e_i\); a nontrivial
product propagates any earlier error only on \(e_i\), since
entrywise multiplication keeps that coordinate support.
The fresh product error is also on \(e_i\) by (2). A grade-zero
factor is the constant and does not count as a new operation.
Induction proves these are all cases. The actual weighted reads
\(b'_i=0\) and \(b'A'e_i=\beta^{-1}bAe_i=0\) therefore give
identical elementary weights through order \(k+4\), regardless
of the anchor's clock. In this raw case \(b'=b\), since \(bS=b\).

**Scored version for this application.** If the three original
rows \(a,t,i\) agree on actual profiles through grade two, and
\(t,i\) agree through grade eight, every actual profile through
grade eleven transports exactly. At a nontrivial product split,
either both factors are through grade eight and both differences
in (2) vanish, or one factor has grade at least nine and the
other has grade at most two. In the latter case that low factor
has identical reads at all three used rows, so all three terms
in (2) again vanish. This covers grade ten against grade one,
and grade nine against grade two, among all lower splits.
Unary extensions and the constant are exact, so the rooted
induction gives the assertion and all elementary weights through
order twelve.

If moreover \(A(e_t+e_i)=0\) and \(b_t+b_i=0\), then
\(S(e_t+e_i)=e_t\) by (1); hence \(A'e_t=0\) and
\(b'_t=b'S(e_t+e_i)=b_t+b_i=0\). In either version, actual
stage \(t\) is now inert and unweighted, so deleting it gives
a strict real tableau of one fewer stage with the proved order.
No elimination by a higher-order scalar proxy is used.

## 2. The genuine two-coordinate raw alternative is impossible

Use the actual missing head \(x=w^\xi\) from the localization
result. Its equal-clock support is precisely \(t,i\), and
\(Ax=0\). A raw pair here can only have \(i=j\), since physical18
is protected. If \(x_t=x_i\), the two rows agree on all
of \(\mathcal H=E_8\): off \(p\), the only possible extra pure
feature on their clock is \(d\), which is zero on both because
its support is disjoint from \(w\). All other local features
are \(w^\xi\) and the common constant. Thus the raw version of
(1) with \(k=8\) applies using physical 1 as the anchor, even
if its abscissa differs. Original alignment pays \(bAe_i=0\).
Since \(x\) is a nonzero multiple of \(e_t+e_i\), the deleted
stage gives order twelve at real width eighteen, impossible.

If \(x_t\ne x_i\), the original \(R(\xi)=0\): away from \(p\)
the actual cubic defect is \(v=R(\xi)w^\xi\) on nondirty-core
peers, and its true grade-six square lies in \(F_6\). On the
nonzero \(w^\xi\) reads with \(d=0\), this square is proportional
to \(w^\xi\) by the local pure carrier. If \(R(\xi)\ne0\), dividing
by the two nonzero \(w^\xi\) values gives equal amplitudes,
contrary to the premise. This uses the ordinary original square,
not a condition on a transformed tableau. Now both original
\(t,i\) have zero \(d\)- and \(v\)-reads, with the same clock.
The [first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md)
gives \(F_4=\mathbb R d+v P_1(C)\); thus the original stages
agree through grade four. Use the [refunded equal-clock
shear](../erk-lagged-zero-score-same-clock-shear/README.md)
at the later raw \(i\), anchored at \(t\), with diagonal
\(\beta=-x_t/(x_i-x_t)\ne0\). The new row value of \(x\)
is zero there, so \(Sx=x_t e_t\). By conjugacy and the
original \(Ax=0\), the actual new \(t\) column is zero;
its output score is still zero. That shear keeps the true
order through \(2\cdot4+4=12\), so deletion again contradicts
the real width-eighteen floor.

## 3. Scored pairs at fixed nonunit clocks have a true anchor

In the scored alternative, the localization lemma already
proved \(x=x_t(e_t+e_i)\), opposite scores and actual
through-eight equality. If any distinct earlier anchor of the
same clock has \(d_a=0\), the pair also has \(d_t=d_i=0\)
by disjoint original supports. At grades through two, actual
profiles are in the span of \(\mathbf1,c,c^2,d\), so these
three reads truly match on all those grades. The scored
version of (1) therefore deletes a raw inert stage while
preserving full order twelve, impossible.

At a fixed interior clock \(\xi\) the original first fixed
failure there supplies such an anchor. It is one of the first
four failures because \(\xi\ne a_5\), hence it precedes physical
\(t\). Its true \(d\)-read is zero: on any \(d\)-supported row the
only pure component that can read there is the localized indicator
\(d/d_2\), by the actual \(d\)-support separation. If an earlier
same-clock \(d\)-peer exists, any pure correction matching the
strict prefix already has the requisite indicator coefficient.
If not, add a multiple of the indicator without changing the
strict prefix. Thus a \(d\)-supported row cannot be the first
failure of constant matching. At fixed zero literal physical 1
has \(c_1=d_1=0\) and is an earlier anchor. These are all fixed
nonunit cases. Unit is different: the first failure there is
physical19, too late for (1). Protection prevents \(i=18\)
from being unit; no earlier unit anchor is assumed.

Use the [established real width-eighteen
floor](../erk12-eighteen-real-coverage-join/PROOF.md) only on
the genuinely shortened strict tableaux in the above arguments.
The two originally matched same-clock redundancies and the
remaining nonfixed scored pairs are not removed by this proof.
All new identities are exact written algebra.
