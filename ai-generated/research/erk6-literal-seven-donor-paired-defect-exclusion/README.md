# An exact order-six seven-donor flag excludes the literal doubled second clock

**Result.** There is no real ordinary strict seven-stage
order-six tableau with all of the following actual conditions.
Use rooted grade size minus one, \(C=\operatorname{diag}(c)\),
\(d=Ac-c^2/2,\ v=Ad,\ m=A(Cv)\).
Assume
\[
 d=d_2e_2,\ d_2\ne0,\qquad
 F_3=\mathbb Rd+\mathbb Rv,\qquad
 F_4=\mathbb Rd+vP_1(C).
\]
Let \(t=c_3\ne0\) and \(p=c_4=c_5=2t\).
The original \(v,m\) pair reads on 4,5 are independent
and \(v_4\ne v_5\).
Writing \(\{j,\ell\}=\{4,5\}\), assume \(b_j\ne0\)
and that the four actual representatives \(3,\ell,6,7\)
have distinct numerical clocks and nonzero \(v\)-reads.
One of these four clocks **may** be zero.
No other output weights or distinctness are assumed.
This is a conditional seven-stage order-six obstruction,
not an unrestricted order-six stage bound.

The same argument applies to a genuine through-grade-six
honest receiver at any nonzero abscissa \(x\) when its
actual strict incoming taps are supported within those
first seven physical rows: truncate to the seven-row
lower triangular bank and normalize its \(A,c\) and
receiver weights by \(x\). Every original primitive
through grade six evaluates at that honest receiver
as its scalar model, so the normalized bank has true
ordinary order six. The physical tap to \(j\) must
be nonzero to apply the lemma; it is **not** the
ordinary output weight of \(j\) in any larger tableau.
The scaling preserves \(v,m\) independence, the
clock relation \(p=2t\) and the ranks and supports
of the displayed genuine pure spaces on the seven rows.
The reduced rooted grading is inherited by restriction
because the first seven rows are strict predecessors of
any omitted rows. No premise of lower order than six
at that receiver is substituted for the full primitive.

## 1. Four genuine tap pools, then original alignment

Work in the normalized through-six tableau, so \(c_1=0\)
by strictness. The true \(v,Cv,C^2v\) have grades 3,4,5,
and their ordinary \(b\)-reads vanish. On the four
distinct representative clocks, pool \(b_iv_i\),
including the separate actual \(b_jv_j\) contribution
at \(p=c_\ell=c_j\). The first three scalar moments
of these four pools vanish. They are not all zero:
if they were, \(b_3,b_6,b_7\) would vanish by their
nonzero separate \(v\)-reads, and at \(p\) one gets
\(b_jv_j+b_\ell v_\ell=0\). The true pure grade-five
\(m\) has \(m_1=m_2=0\) by strictness, and \(bm=0\)
would then give \(b_jm_j+b_\ell m_\ell=0\).
The actual pair determinant forces both weights zero,
contrary to \(b_j\ne0\).
The nonzero Vandermonde kernel line on four distinct
clocks has no zero entry. Thus in particular
\(b_6,b_7\ne0\).

The genuine order-through-four numerical room
\(E_4=P_4(c)+\mathbb Rd+vP_1(C)\) is full on the
seven physical rows. To check the possible zero clock,
first consider the five representatives formed by
row 1 and the four indicated rows. If all five
clocks are distinct, scalar \(P_4\) freely spans
these five numerical reads. The literal \(d\) adds
one independent direction because an interpolating
polynomial zero on all five clocks is zero. The
actual \(v\) adds one more by its different literal
reads on the \(p\)-pair at the same clock, where
\(d\) vanishes. If instead one active representative
has clock zero, begin with scalar \(P_3\) at their
four distinct clocks. It has rank four, and \(v\)
separates row 1 from the active zero because \(v_1=0\)
and the latter has nonzero \(v\). The literal \(d\)
adds its independent second coordinate. Interpolate
\(Cv\) on the four true representative clocks with
a polynomial in \(P_3\). The resulting difference
also vanishes at row 1 because both zero-clock reads
of \(Cv\) equal zero. Its raw \(j\) read is
\(p(v_j-v_\ell)\ne0\), since the \(p\)-clock is
nonzero. Removing the possible row-2 read with
\(d\) gives an actual independent seventh
direction. This proves full rank also with the
additional numerical zero, irrespective of the
numerical clock of the second axis.

The true row \(bA-b(1-C)\) annihilates \(E_4\):
for every actual grade-four-or-less combination with
model \(Q\), both means are paid by ordinary order
six at \(4+1=5\), and
\(\int JQ=\int(1-X)Q\).
Full rank therefore gives the actual equality
\(bA=bY,\ Y=I-C\).
The literal seventh column of \(A\) is zero;
\(b_7\ne0\) forces \(c_7=1\).
Distinctness of the four active representatives
then gives \(c_6\ne1\).

## 2. A real terminal axis, including the zero-clock case

The genuine \(E_3=P_3(c)+\mathbb Rd+\mathbb Rv\)
has rank six on the actual seven rows:
scalar \(P_3\) is injective on the four distinct
representative labels, \(d\) is independently
supported at row 2, and the \(v\) pair contrast
at \(p\) adds the last rank.
The true row
\[
                         \ell_2=bYA-bY^2/2
\]
annihilates \(E_3\) by the genuine Fubini identity
\(\int(1-X)JQ=\frac12\int(1-X)^2Q\)
through total grade \(2+3=5\).
Its sixth read is \(-b_6(1-c_6)^2/2\ne0\)
because the only possible later donor to that
column is 7, where \(Y_7=0\).
Its seventh read is zero by strictness and \(Y_7=0\).
It is therefore the whole one-dimensional actual
annihilator of \(E_3\), and the literal \(e_7\)
is genuine \(E_3\).

Choose its real lift
\[
                         e_7=G(c)+a d+g v,\qquad G\in P_3 .
\]
The actual \(p\)-pair in rows 4,5 has two zero
reads in \(e_7\) and two equal scalar reads;
their different \(v\)-reads force \(g=0\).
The scalar model \(G\) vanishes at \(0,t,p,c_6\)
and gives \(G(1)=1\).
Four distinct roots would be impossible.
Thus \(c_6=0\), because \(t,p,c_6\) are
individually distinct, \(t,p\ne0\), and
the seventh clock is already nonzero.
We must actually have
\(G(X)=\kappa X(X-t)(X-2t)\) with \(\kappa\ne0\).

For \(j=0,1\) the actual score \(bYC^j e_7\)
is zero and its exact scalar model gives
\[
         \int_0^1 X(1-X)(X-t)(X-2t)X^j\,dX=0 .
\]
These are true tests at grade at most \(3+2=5\).
The monic quadratic orthogonal to \(1,X\)
for the positive real density \(X(1-X)\)
is \(X^2-X+1/5\), by direct integration.
Uniqueness follows by taking the difference
of two solutions, of degree at most one,
and testing against itself in the positive Gram form.
Consequently \(3t=1,\ 2t^2=1/5\), contradictory
to \(2/9\ne1/5\).
This explicitly excludes the zero-clock
orientation, rather than assuming every
original clock is different from origin.

[SevenDonorCosts.lean](SevenDonorCosts.lean) checks the
scalar fixed integral arithmetic and true grade budgets
in stock Lean. The original support and rank arguments
above are the written proof.
