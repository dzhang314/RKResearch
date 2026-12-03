# The invariant actual quartic room is impossible in the protected nonneutral four/three chart

**Result.** No real strict nineteen-stage ordinary rooted ERK12 tableau satisfies
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad
 (r,q)=(4,3),\quad BF_6\not\subset K,\quad F_4=U .
\]
Here \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), and \(U,K\) are the
invariant pure and adjoint cores. This slice does not assume
that the three core blocks have distinct clocks or that any
of their weights are nonzero. The case \(Ad\in U,\ F_4\ne U\)
remains separate. It does not change the unrestricted real stage bound.

The key independent statement is a firstness obstruction:
if the true fourth-grade pure room is a clock-invariant
three-dimensional coordinate algebra, and the true
third-grade pure room has dimension at least two, then
a strict ordinary tableau of real order at least eleven
cannot have a nonzero clock on a row where all fourth-grade
pure reads vanish. We prove this first and then earn the
coordinate-algebra hypothesis in the claimed chart.

## 1. A genuine two-primitive firstness obstruction

Use grade equal to rooted size minus one, and write
\(J\) for integration from zero. Suppose \(F_4\) is
a clock-invariant coordinate algebra of dimension three,
with \(\dim F_3\ge2\).
A finite-dimensional coordinate algebra on a finite
real index set is the span of its nonzero evaluation-block
indicators. Indeed partition by the linear evaluation
functionals on the algebra, including the zero functional.
Choose a single algebra element whose values distinguish
all these functionals, by avoiding finitely many proper
hyperplanes. Interpolation polynomials with zero constant
term extract each of its distinct nonzero value indicators
as true elements of the algebra. All algebra elements
are constant on each block by definition. There are
therefore exactly three nonzero blocks.
Since \(C\) preserves the algebra, multiplication of
each indicator by \(C\) shows that its clock is constant.
The three block clocks may repeat and may include zero.
A row outside all three blocks has zero evaluation on
every member of \(F_4\); call it silent here.

For \(f\in XP_2\), define \(u_f\in F_4\) by the
block values of \(f(c)\) on these three blocks,
and zero elsewhere. The linear condition
\(u_f\in F_3\) costs at most one dimension since
\(F_3\subset F_4\) has codimension at most one.
Thus there are at least two independent such
polynomials. For each the actual input
\[
                         V_f\coloneqq f(c)-u_f
\]
has genuine grade at most three, model \(f\),
and is zero on every core block. On a silent row
its actual value is \(f(c_i)\). The actual error
\(A V_f-(Jf)(c)\) belongs to \(F_4\), at grade
at most four. Hence the actual advance on every
silent row is exactly \((Jf)(c_i)\).

Let \(x\ne0\) be the clock of the first physical
silent row with a nonzero clock, if one exists.
Every previously constructed \(V_f\) is zero
on its strict predecessor prefix: it is zero
on the core blocks, and the only previous
silent clock is zero. Strictness gives
\((Jf)(x)=0\). Since \(Jf\in X^2P_2\),
the space of possible primitives now has
dimension at most two and is exactly
\[
                     X^2(X-x)P_1 .
\]
It is exactly this room because there were
at least two independent \(f\) and integration
is injective. In particular the genuine
compensated inputs \(V_1,V_2\) with primitive
models
\[
                      X^2(X-x),\qquad X^3(X-x)
\]
both exist with the stated original grade.
On every core predecessor they are both
zero. On a silent zero clock they are both
zero; on a silent clock \(x\) their values
are the derivatives of the displayed
polynomials, respectively \(x^2,x^3\).

If \(y\notin\{0,x\}\) is the first such later
silent clock in physical order, its whole
strict prefix therefore satisfies \(V_2=xV_1\).
The actual advance and the two paid pure
errors then force
\[
                       0=y^2(y-x)^2,
\]
which contradicts the choice of \(y\).
Thus every silent clock is \(0\) or \(x\).
The whole tableau has at most five distinct
numerical clocks, including those possibly
carrying zero output weights. Its squared
monic full clock hull then has degree at most
ten, vanishes at every tableau row, and has
strictly positive integral on \([0,1]\).
The original ordinary scalar moments through
degree ten exclude this over the reals.
No numerical ordering of \(x\) or of any of
the block clocks and no positivity of \(b\)
were used.

## 2. Earn the algebra on the original grades

In the protected chart the
[actual terminal alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
gives \(f_4=3\), \(c_{19}=1\),
and
\[
  F_7=U+wP_4(C)+\mathbf R(JF)(c),\qquad
  F_6=U+wP_3(C),\qquad (JF)(1)=1/42\ne0 .
\]
The first two summands of \(F_7\) have zero
literal terminal read. As before \(F=XD_5\)
is the fixed simple terminal polynomial.
The [pooled-neutral transfer](../erk12-nineteen-three-adjoint-pooled-neutral-transfer/README.md#3-exact-completion-with-no-change-to-the-earlier-arithmetic)
excludes the identically zero marker \(Q\).
So the [exact Cauchy rank census](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row)
gives \(N=13-g\ge10\) effective head labels,
where \(g\le3\) is the number of shared
roots of \(F,Q\). At an effective label \(a\),
by definition \(w^a\notin U^a\).
This count concerns original numerical
fibres, not individual weights or a reindexed tableau.

The [invariant-\(Ad\) ingress](../erk12-nineteen-nonneutral-four-three-invariant-ad-ingress/README.md)
gives \(f_3=2\): indeed \(F_4=U\) implies
\(Ad\in U\). For completeness the last required
step from this ingress is a real grade-four
rank argument. If \(F_3\) were \(C\)-invariant,
put the genuine invariant intermediate equal to
\(F_3\) in the
[forward invariant-intermediate lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=4\). It would force
\(f_4-f_3\ge2\), but that gain is one.
Here the required order/ordinary payment is
available, and the intermediate lies in the true
\(F_4\). Thus
\[
                       F_3+CF_3=U .
\]

We show that multiplication by every \(v\in F_3\)
preserves \(U\). Since \(F_4=U\) is invariant,
every actual localization \(u^a\) of a member of
\(U\) is itself genuinely pure at grade four.
The pointwise product \(v u^a\) is therefore
genuinely pure at grade at most seven, not merely
a clock-projected comparison. It has zero terminal
read, so the independent \((JF)(c)\) direction
in \(F_7\) has coefficient zero. Its remaining
head polynomial has degree at most four.
At each effective head label other than \(a\)
the product is identically zero. By the definition
of an effective label its head polynomial vanishes
there. There are at least nine such labels, so
that polynomial is zero and \(v u^a\in U\).
Summing actual localizations proves \(vU\subset U\).
For a marked generator \(Cv\), the product with
\(u\in U\) is \(C(vu)\in U\) by invariance.
Together with \(F_3+CF_3=U\), this proves that
the actual \(U=F_4\) is a coordinate algebra.

Finally the literal unit at physical nineteen is
a silent nonzero clock, since every actual \(F_6\)
read there is zero. Section 1 gives the desired
contradiction. The only positivity used in that
section is the integral of a nonzero squared
polynomial. The imported ordered-field and width
hypotheses are not broadened here. This is a written
proof and has no numerical search or Lean premise.
