# Two literal comparisons at arbitrary positions can share one corrected helper

**Reusable result.** In the
[two-comparison one-helper repair](../erk-two-late-comparisons-one-helper-refund/README.md),
the two omitted indices need not be consecutive
or be last. Let \(A,b\) be strict explicit with
\(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(bA=b(I-C)\), \(c_s=1\), \(b_s\ne0\).
Take two arbitrary nonterminal indices \(I=\{j_1,j_2\}\).
For each \(j\) let \(i_j<j\) be a **retained** actual
peer of the same clock with identical genuine rooted
profiles through grade \(k\ge1\). Require at least one
omitted clock different from 1. With
\[
 r_j=e_j^{\mathsf T}-e_{i_j}^{\mathsf T},\qquad
 R=\sum_{j\in I}e_jr_j,\qquad P=I_s-R,
\]
assume an actual row \(\ell\) annihilates \(E_{k-1}\),
has \(\ell_s=0\), and \(r_j A P=\sigma_j\ell P\).
Then a strict tableau of width \(s-1\) preserves
every original elementary weight through order \(k+3\).
The copied prototype may see an earlier omitted
column in the **original** matrix. It is essential to
copy its **folded** row, not its original padded row.

Use rooted grade equal to size minus one.
The construction works over a field, or over a
commutative unital ring when \(b_s\) and the chosen
\(1-c_*\) below are units. No sign or higher order
is assumed for the result, and both comparisons
must be literal here.

## 1. Actual strictness and the full numerical copy identity

Let \(\pi\) retain the original order minus \(I\),
and \(\iota\) fill each omitted coordinate from
its own retained earlier peer.
Then \(\iota\pi=P\) and \(\pi\iota=I\).
The folded tableau \(\pi A\iota,b\iota\) is strict:
any redirected input from an omitted coordinate
reaches only a receiver later than that omitted
coordinate, and the substituted donor is earlier
than both. This holds for every retained row,
including those strictly between the omissions.

Choose an omitted clock \(c_*\ne1\) and its
retained prototype \(i_*\).
Insert the helper \(H\) immediately before the
literal terminal \(T\) and after **all**
retained nonterminal rows.
Use the prototype's row of the folded tableau,
padded with zero at the helper and terminal,
as the base incoming helper row.
Every nonzero entry of that folded row is at
a donor earlier than the prototype in the
retained chronology, so it is earlier than
the inserted helper. This justifies strictness
even when the prototype followed one of the
old omissions and used it as a donor.

Let \(\Pi\) be the coordinate-copy map from
full old columns to these new positions: retain
the nonomitted rows and copy the actual \(i_*\)
coordinate at \(H\).
For any nonzero \(\omega\) (a unit over a ring)
move \(\omega\) of the folded \(i_*\) weight
to \(H\); the new base score is \(b_0\).
Also move \(\tau\) of the folded terminal
tap from \(i_*\) to \(H\); the base matrix
with this transfer is \(A_0\).
Both transfers cancel on equal copy values.
The exact identities on **every full old column**
are therefore
\[
              b_0\Pi=bP,\qquad A_0\Pi=\Pi A P .
\]
For rows other than \(H,T\), the second identity
is the definition of the folded submatrix; at
\(H\) it is precisely the folded prototype's
output, and at \(T\) the transfer cancels.
No agreement on the higher old omitted
coordinate values is needed for this identity.

The row \(q\) on the new positions is the
restriction of \(\ell P\) to retained
nonterminal indices, zero at \(H,T\).
Because the proxies are retained and are
not terminal, \(\ell P\) is zero on \(I\)
and on the terminal. Thus \(q\Pi=\ell P\).
It is a strictly earlier row than both
new correction recipients. It kills copied
original profiles through grade \(k-1\),
including the constant.

## 2. All original weights through order \(k+3\)

Set \(D_0=\sum_{j\in I}b_j\sigma_j\),
\(D_1=\sum_{j\in I}b_j(1-c_j)\sigma_j\), and
\[
 \tau=\omega(1-c_*)/b_s,\qquad
 \alpha=D_1/(\omega(1-c_*)),\qquad
 \epsilon=(D_0-\omega\alpha)/b_s.
\]
Take \(A'=A_0+(\alpha e_H+\epsilon e_T)q\)
and \(b'=b_0\).
The correction is strict and has zero row sums.
The actual new clock is thus the copied
\(c'=\Pi c\). Its helper clock is \(c_*\);
the terminal remains unit.
The weighted identities, including the unary
refund, are
\[
 \omega\alpha+b_s\epsilon=D_0,\qquad
 \omega c_*\alpha+b_s\epsilon=D_0-D_1,\qquad
 b_s\tau\alpha=D_1 .
\]

Through grade \(k\) every actual rooted vector
is exactly copied by \(\Pi\).
At a unary root its earlier child is
unchanged by \(P\) and the added \(q\)
kills it; use \(A_0\Pi=\Pi AP\).
Products commute with coordinate copy.
The same-clock peer equality and
\(b_0\Pi=bP\) also give the original
elementary weights through this grade.

For a true original column \(x\)
of grade \(k+1\) put \(t_x=\ell y\)
if the tree is unary with actual child \(y\);
otherwise put \(t_x=0\).
For a unary root, \(P y=y\) and
the actual \(r_j A P\) identity gives
\(r_j x=\sigma_j t_x\); the new profile
is exactly \(\Pi x+(\alpha e_H+\epsilon e_T)t_x\).
For a nontrivial root product all
its factors have grade at most \(k\),
so all copied values are exact and
each comparison kills the actual product.
A constant factor can be ignored.
Thus those same formulas hold in
every case. The first weighted identity
restores the lost \(b R x=D_0t_x\).

At grade \(k+2\), any nontrivial product
either has both factors at most \(k\),
or uses one grade-\((k+1)\) factor
against the actual grade-one clock.
In the latter case \(\Pi\) copies the
clock and \(r_jC=c_j r_j\), so its
weighted loss is exactly
\((D_0-D_1)t_x\).
The second weighted identity restores it.
There is no product of two inexact
factors in this budget.

For a genuine grade-\((k+2)\) unary root,
its actual original child \(x\) has
grade \(k+1\). The old-minus-base weight
on the copied child obeys the **full**
identity
\[
 \begin{aligned}
 bAx-b_0 A_0\Pi x
    &=bAx-bPAPx\\
    &=bARx+bRAPx\\
    &=D_1t_x+D_0\ell P x .
 \end{aligned}
\]
The first summand uses original \(bA=b(I-C)\),
and the second the actual comparison advances
on the filled input. These are all old terms,
including outcomes on retained rows between
the omissions and after both omissions.
The new correction rows on \(\Pi x\)
contribute \(D_0q\Pi x=D_0\ell P x\).
They see none of the child corrections at
\(H,T\), since \(q\) vanishes there.
The helper has only its \(\tau\) outgoing
tap to the terminal and the terminal
has no outgoing tap, so the child
corrections contribute \(b_s\tau\alpha t_x=D_1t_x\).
This pays the full grade-\((k+2)\) unary
budget. The width drops by one: two omitted
positions, one inserted helper.

[replay.py](replay.py) checks all 17 rooted
weights through order five in four rational
examples with omissions at 4 and 7,
an actual nonterminal after both,
and a helper prototype at 5 with
a nonzero original tap to omitted 4.
It checks the cases of both corrections
nonzero, either zero, and both zero.
These are illustrations of the algebra,
not order-twelve tableaus or a native proof.
