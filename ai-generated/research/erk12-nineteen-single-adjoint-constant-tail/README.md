# One protected adjoint head is impossible even without neutrality

**Result.** No real strict nineteen-stage ordinary rooted
ERK12 tableau has the original flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad
 q=\dim(L_5/K)=1 .
\]
Here \(K\) is the maximal clock-invariant part of
\(L_5=\operatorname{Ann}(E_6)\). No assumption on
\(BF_6\subset K\), the forward head length, \(d\),
individual ordinary weight signs, or the number of
same-clock physical peers is needed. In particular
this excludes the possibly nonneutral \(r=2,q=1\)
case. The unrestricted real ERK12 interval remains
**19–21**.

Use true grade (rooted size minus one),
\(C=\operatorname{diag}(c)\), \(Y=I-C\).
The
[actual terminal and rank ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md)
and
[actual dual head ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank)
give \(L_5=\operatorname{Ann}(E_6)=K+\mathbb R s\)
and \(L_4=K\) at \(q=1\). One can also see the latter
directly: the actual \(L_4\) and its first clock
mark lie in \(L_5\). Since \(\dim K=4\), a member
outside \(K\) with its mark in \(L_5\) would make
all of \(K+\mathbb Rs=L_5\) clock-invariant, a
contradiction. Thus \(KA\subset L_5\) by the true
adjoint grade. The following proof uses no neutral
census or fixed-node quadrature.

## 1. A causal comparison retaining the actual ordinary scalar moments

Put \(\mathcal H=K^\perp\). It is clock-invariant
and contains every clock mark of the constant,
because \(K\subset\operatorname{Ann}(E_6)\) and
the constant is genuine. Retain precisely the
physical prefix-rank increments of \(\mathcal H\).
An omitted literal read is a combination of
earlier retained reads, and the combination can
be taken on its own clock by localization in
the invariant \(\mathcal H\).
Write \(\pi\) for restriction to the retained
positions and \(\iota\) for its inverse lift onto
\(\mathcal H\). The fill commutes with the clock
and sends the retained constant to the actual
original constant. Thus it respects all clock
powers of the constant. The reduced test matrix
\(A_{\rm f}=\pi A\iota\) is strictly triangular:
any filled precursor is replaced by its own
strictly earlier retained reads.

Use the actual transported ordinary score
\(\bar b=b\iota\) on the retained coordinates, and
also write \(\bar b\) for its zero extension to
full width when comparing original rows. This
extension differs from \(b\) by a row in \(K\)
because they agree on all of \(\mathcal H\).
Similarly take \(s\) retained-supported by the
unique representative modulo \(K\).
In particular the retained score \(\bar b\)
still has **all original scalar moments**,
including
\[
                \bar b\,P(Y)\mathbf1=\int_0^1 P(x)\,dx
                         \quad(\deg P\le11).
\]
There is no claim that the reduced score and
matrix are a shortened ordinary order-twelve
tableau.

For a polynomial \(P\) of degree at most four,
its original Fubini defect
\(bP(Y)A-b(JP)(Y)\) belongs to \(L_5\)
(\(J\) integrates from zero). The advancing
change from \(b\) to \(\bar b\) is in \(KA\subset L_5\)
by clock invariance, and the primitive change
is in \(K\). On the retained comparison,
every such actual defect is therefore a constant
multiple of \(s\):
\[
              \bar b P(Y)A_{\rm f}-\bar b(JP)(Y)=\lambda_P s .
                                                               \tag{1}
\]
This is the only head-degree input.

## 2. Two genuine reflected scores contradict the constant defect

There are at least two distinct nonzero reflected
clocks among the nonzero retained scores. Indeed,
if their nonzero reflected clocks consisted of at
most a single \(u\), the true ordinary test
\(x(x-u)^2\) would give zero quadrature but strictly
positive integral. In particular there is some
such clock: if none existed, use \(P=X\).

Let \(i\) be the last physical retained position
with a nonzero score at a nonzero reflected clock
\(u\). Let \(j\) be the last such position whose
reflected clock \(v\) is different from \(u\).
Then \(j<i,\ u,v\ne0,\ u\ne v\).
Use the two actual polynomial marks
\(P=X(X-u)\), \(Q=XP\).
At both positions \(i,j\), their advancing
reads from later scored positions are zero:
after \(i\) only clock-zero scores remain,
and after \(j\) the only remaining scored
clocks are zero and \(u\), both killed by
both marks. Strictness allows no same-row
contribution. This argument includes all
actual repeated scores at the surviving clocks.

At \(i\), the defect of \(P\) has true read
\(-\bar b_i JP(u)\ne0\), since \(JP(u)=-u^3/6\).
In particular \(s_i\ne0\) in (1).
The actual combination of the two rows (1)
for \(Q-(u/2)P\) has zero read at \(i\),
because \(JQ(u)=-u^4/12=(u/2)JP(u)\).
As it is a constant multiple of \(s\), it must
vanish everywhere. Evaluate it at the original
retained position \(j\), where the same marked
advances are zero. This forces
\[
       0=JQ(v)-(u/2)JP(v)=\frac{v^2(v-u)^2}{4},
\]
using its nonzero retained score. That contradicts
the two distinct nonzero actual clocks.

This is a written causal comparison and exact
polynomial proof without finite-field or native
Lean arithmetic. Its ordinary score is the
original scalar-moment row under its actual fill,
not the neutral fixed-failure score.
