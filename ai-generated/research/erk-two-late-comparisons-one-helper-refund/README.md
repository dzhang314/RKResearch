# Two literal late comparisons can share one corrected helper

**Reusable result.** Let \(A,b\) be a strict explicit
Runge–Kutta tableau over a field, with \(s\) physical stages,
\(c=A\mathbf1,\ C=\operatorname{diag}(c)\), and
\[
                  bA=b(I-C),\qquad c_s=1,\qquad b_s\ne0.
\]
Use rooted grade equal to size minus one, and take \(k\ge1\).
For each \(j\) in the two consecutive late positions
\(I=\{s-2,s-1\}\), suppose there is an actual earlier position
\(i_j<s-2\) with the same clock and equal Butcher weight
vectors through grade \(k\). Set
\[
 r_j=e_j^{\mathsf T}-e_{i_j}^{\mathsf T},\qquad
 R=\sum_{j\in I}e_j r_j,\qquad P=I_s-R.
\]
Suppose at least one of those two late clocks differs from 1.
Let \(\ell\) be an actual row with \(\ell_s=0\), annihilating
the original \(E_{k-1}\), and suppose there are scalars
\(\sigma_j\) satisfying
\[
                         r_j A P=\sigma_j\ell P
                              \qquad(j\in I).                   \tag{1}
\]
Then a genuine strict \((s-1)\)-stage tableau has the same
elementary weights through order \(k+3\). No nonzero
\(\sigma_j\), nonzero combined discrepancy, or sign
hypothesis is needed. Literal peer equality through
grade \(k\), not merely a first-coordinate or affine
proxy at the two omitted stages, is used for products.

The argument also works over a commutative unital ring
if \(b_s\) and the chosen nonunit clock difference \(1-c_*\)
are units, with the same actual identities (1).
It is a written algebraic construction; no preservation
of all higher weights or of alignment in the result is
asserted.

## 1. Strict replacement and its correction row

Let \(\pi\) retain the original prefix through \(s-3\)
and the terminal, and let \(\iota\) fill both omitted
coordinates by their individual earlier peers.
Thus \(\pi\iota=I,\ \iota\pi=P\).
The image of \(P\) is the joint equal-peer room
\(\ker r_{s-2}\cap\ker r_{s-1}\).
The strict tableau of size \(s-2\) before repair
has matrix \(\pi A\iota\) and weights \(b\iota\).
Its retained early rows are unchanged and its
terminal taps to either omitted row are redirected
to the appropriate earlier peer.

Choose one omitted clock \(c_*\ne1\) and use its
earlier literal peer \(i_*\) as a prototype.
Add a single helper \(H\) between the retained
early prefix and the retained terminal \(T\), with
padded incoming row the prototype's actual row.
Let \(\Pi\) copy original columns to this new set
of \(s-1\) positions, adding the \(i_*\) value
at \(H\). Choose any nonzero scalar \(\omega\)
(a unit in the ring version). For the base weights
\(b_0\), move \(\omega\) of the folded weight of
\(i_*\) to \(H\), leaving the terminal weight \(b_s\).
For the base matrix \(A_0\), move \(\tau\) of the
terminal tap from \(i_*\) to \(H\); its row sum
does not change. For any full original vector \(x\)
the literal copy gives the exact identities
\[
                b_0\Pi x=bPx,\qquad
                A_0\Pi x=\Pi A P x.                            \tag{2}
\]
Indeed at the terminal the two transferred taps
cancel on equal \(i_*,H\) values, and the early
rows and helper do not see the omitted coordinates.
The result is strict for any \(\tau\).

The row \(\ell P\) has zero coefficients at the
two omitted positions and terminal (\(\ell_s=0\)
and each proxy is on the early prefix). Denote its
restriction by \(q\), an actual row supported
only on the retained earlier positions, with
zero entries at \(H,T\). Then
\(q\Pi x=\ell P x\) for all full \(x\).
Since \(\ell\) annihilates \(E_{k-1}\) and those
vectors already have \(P x=x\), \(q\) kills their
copied values, including the constant.

Write
\[
 D_0=\sum_{j\in I}b_j\sigma_j,\qquad
 D_1=\sum_{j\in I}b_j(1-c_j)\sigma_j .
\]
Use
\[
 \tau=\frac{\omega(1-c_*)}{b_s},\qquad
 \alpha=\frac{D_1}{\omega(1-c_*)},\qquad
 \epsilon=\frac{D_0-\omega\alpha}{b_s},
\]
and set the final \(A'=A_0+(\alpha e_H+\epsilon e_T)q\),
\(b'=b_0\). These rows are strict since \(q\) is
earlier than both recipients. Their clock additions
are zero because \(q\mathbf1=0\). Thus the new
actual clock vector is \(c'=\Pi c\). Explicitly, in the new order (earlier prefix, \(H,T\)),
let \(A_P\) be the original earlier strict submatrix,
\(a_*=A_{i_*:}|_P\), and \(a_T\) the earlier portion of
the folded terminal row \((\pi A\iota)_{T:}\). In this
display only, \(q_P\) is the earlier part of the new row
\(q\) and \(e_{i_*}\) is in the earlier coordinate space.
Then the full construction is
\[
 A'=\begin{pmatrix}
 A_P&0&0\\
 a_*+\alpha q_P&0&0\\
 a_T-\tau e_{i_*}^{\mathsf T}+\epsilon q_P&\tau&0
 \end{pmatrix},
 \qquad
 b'=\bigl((b\iota)|_P-\omega e_{i_*}^{\mathsf T},\
              \omega,\ b_s\bigr).
\]
The three weighted correction identities are
\[
 \begin{aligned}
  \omega\alpha+b_s\epsilon&=D_0,\\
  \omega c_*\alpha+b_s\epsilon&=D_0-D_1,\\
  b_s\tau\alpha&=D_1 .
 \end{aligned}                                                  \tag{3}
\]
They continue to hold if either or both \(D_0,D_1\)
are zero. The last identity is the unary refund,
not a third independent solvability constraint.

## 2. Actual grade accounting through the final two windows

Through grade \(k\), the new genuine rooted vectors
are exactly the copied original ones under \(\Pi\).
For unary extension with a child of grade at most
\(k-1\), that child is unchanged by \(P\), and
the \(q\)-addition vanishes; use (2).
The map \(\Pi\) is a coordinate copy, so it
commutes with all entrywise products. This
proves the claim by induction and gives unchanged
elementary weights through order \(k+1\).

For any rooted tree \(u\) of grade \(k+1\), let
\(x=\Phi_u(A)\). If \(u=[v]\) is unary, put
\(t_x=\ell\Phi_v(A)\); otherwise put \(t_x=0\).
Then
\[
          r_j x=\sigma_j t_x\quad(j\in I),
          \qquad
          x'=\Pi x+(\alpha e_H+\epsilon e_T)t_x.                 \tag{4}
\]
For a unary root the original child is in \(E_k\)
and unchanged by \(P\), so (1) gives the first
formula and the added \(q\) gives the second.
For a nontrivial root product its factors have
grades at most \(k\). Their actual original reads
agree at each pair, so the product is also killed
by \(r_j\). The copied factors were exact, which
gives the second formula with zero addition.
A degree-zero factor is the constant and contributes
no additional tree operation. The ordinary loss of
the uncorrected copy at (4) is
\(bR x=D_0t_x\); the first line of (3) restores it
exactly.

Now consider grade \(k+2\). At a nontrivial root
product, either both factors have grade at most
\(k\), where their pair reads agree and their
copied values are exact, or one factor has grade
\(k+1\) and the other is the grade-one clock.
In the latter case \(r_j(Cx)=c_j r_j x\) by the
same-clock hypothesis. The old-minus-base weight
of that product is therefore \((D_0-D_1)t_x\).
The second line of (3) gives exactly the new
weighted correction, including the terminal's
actual clock 1. These are all product splits.

For a unary root at grade \(k+2\), its actual
original child \(x\) has grade \(k+1\), so (4)
applies. By (2), the difference between the old
weight \(bA x\) and its uncorrected copied advance is
\[
 \begin{aligned}
 bA x-b_0 A_0\Pi x
   &=bA x-bP A P x\\
   &=bA R x+bR A P x\\
   &=D_1t_x+D_0q\Pi x.                                         \tag{5}
 \end{aligned}
\]
The first term uses the original alignment
\(bA e_j=b_j(1-c_j)\) and (4). The second uses
\(bR=\sum b_j r_j\) and (1). There is no missing
cross-term: \(bRAPx\) is applied to the *filled*
actual proxy value.

The new \(q\)-rows add \(D_0q\Pi x\) on the copied
child by (3). On the two added child coordinates
in (4), \(q\) vanishes because it is supported on
the retained earlier prefix. The base helper's
only outgoing tap is its \(\tau\) into \(T\), and
terminal has no outgoing tap. Hence the contribution
from those altered child coordinates is
\(b_s\tau\alpha t_x=D_1t_x\), the rest of (5).
This verifies every grade-\((k+2)\) unary weight
with the genuine new matrix on the genuine new
child, not a proxy substituted for that child.

This gives the advertised strict actual width
\(s-1\) and preservation through order \(k+3\).
No arithmetic certificate, higher-grade profile
claim, or native Lean theorem is asserted.


[replay.py](replay.py) is a rational illustration at \(k=2\):
it checks all 17 rooted profiles' elementary weights through
order five in the single-zero and double-zero discrepancy cases
and in a case where both corrections are nonzero. Neither
the general proof nor any order-twelve specialization depends
on the illustration.
