# One corrected helper can refund two levels of late comparison errors

**Reusable result.** Let \(A,b\) be a strict explicit
Runge–Kutta tableau over a field in which \(2\ne0\).
Use actual rooted grade equal to size minus one and fix
\(k\ge2\). Write \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(d=Ac-c^2/2\), and \(h=2bYA-bY^2\).
Assume actual alignment \(bA=bY\), literal terminal
\(T\) with \(c_T=1,\ b_T\ne0\), and take two omitted
nonterminal positions \(j\in I\).
Each omitted row has a retained earlier same-clock
peer \(i_j\) matching all genuine rooted vectors
through grade \(k\). Use their literal comparisons
\[
 r_j=e_j^{\mathsf T}-e_{i_j}^{\mathsf T},\qquad
 R=\sum_{j\in I}e_jr_j,\qquad P=I-R,\qquad H=\operatorname{im}P .
\]
The retained positions other than \(T\) have a last
one \(m\), at clock \(a=c_m\ne1\).
Let \(\pi\) delete the two rows, and let \(\iota\) fill
them by the retained peers, so \(\iota\pi=P\).
Suppose \((b\iota)_m\ne0\).
The further actual hypotheses are:
* \(h\) annihilates \(H\) and the genuine \(E_{k+1}\).
* There is an actual row \(s\) with \(s_T=0\),
  \(sE_k=0,\ sCE_{k-1}=0\), and
  \[
               r_j A P=\bigl(\alpha_j s+
                             \beta_j s(C-aI)\bigr)P\quad(j\in I).
                                                                    \tag{1}
  \]
* The weighted \(\beta_j\) data admit the indicated two-site
  moment fit. Write \(D_i=\sum_{j\in I} b_j c_j^i\beta_j\)
  for \(i=0,1,2\), and determine \(U_a,U_1\) by
  \(U_a+U_1=D_0,\ aU_a+U_1=D_1\).
  Require the two identities
  \[
            a^2U_a+U_1=D_2,\qquad
            d_m U_a+d_T U_1=\sum_{j\in I}b_j d_j\beta_j .        \tag{2}
  \]
  Equivalently the scalar-clock guard is
  \(\sum_j b_j\beta_j(c_j-a)(c_j-1)=0\).

Then there is a genuine strict tableau with one fewer
stage and identical elementary weights through order
\(k+4\). The output quantities in (2) may be zero.
The shorter tableau is also aligned. This is a
two-level counterpart of the
[one-level construction](../erk-two-late-comparisons-one-helper-refund/README.md),
but the additional square and quadratic-defect
conditions in (2) are not automatic there.
If the genuine first residual \(s(C-aI)\) additionally
kills \(E_k\), neither condition of (2) is needed;
the separate zero-residual case is described at the end.

## 1. Exact strict helper and the two row identities

First make the ordinary linear fold
\(A_f=\pi A\iota,\ b_f=b\iota\), which is strict
because each proxy is earlier than its omitted donor.
Add one helper \(J\) between retained \(m\) and \(T\)
with the incoming row of \(m\) of the folded matrix.
In the base weights \(b_0\), move any nonzero amount
\(\omega\) of \(b_f(m)\) to \(J\).
In the base matrix \(A_0\), move a terminal tap
\(\tau=\omega(1-a)/b_T\) from \(m\) to \(J\).
Both operations leave values of a copied column
unchanged at the output. Let \(\Pi\) restrict and copy
original columns onto the resulting indices,
using the original \(m\) read at \(J\). The two
exact identities on any full old column \(x\) are
\[
                   b_0\Pi x=bPx,\qquad
                   A_0\Pi x=\Pi APx .                           \tag{3}
\]
These hold even if the original \(m\) row tapped one
of the omitted stages: its prototype is the actual
strict **folded** row of \(m\). The transfer at \(T\)
cancels on \(\Pi x\) since this copy has equal \(m,J\).

The actual row \(sP\) is zero on omitted and terminal
coordinates. Define \(q_1\) to be its row on retained
coordinates with zero at \(J\), and \(q_0\) likewise
from \(s(C-aI)P\). The comparisons are at same clocks,
so \(P\) commutes with \(C\). In particular \(q_0\)
has zero coefficient at \(m\); it is supported
strictly before \(m\), even if the omitted stages
precede or follow \(m\). The row \(q_1\) is supported
through \(m\) only, before \(J,T\).
For comparison with the old full coordinates,
\[
             q_0\Pi x=s(C-aI)Px,\qquad q_1\Pi x=sPx.
\]
Both kill the constant; on the true copied profiles
\(q_0\) kills \(E_{k-1}\) and \(q_1\) kills \(E_k\).

Put \(A_i^{\rm mom}=\sum_{j\in I}b_j c_j^i\alpha_j\) for \(i=0,1\).
Choose columns
\[
 \begin{split}
 Z_0&=\frac{U_a}{b_f(m)}(e_m+e_J)+\frac{U_1}{b_T}e_T,\\
 Z_1&\in\langle e_J,e_T\rangle,\qquad
 b_0 Z_1=A_0^{\rm mom},\quad b_0 C' Z_1=A_1^{\rm mom},
 \end{split}                                                     \tag{4}
\]
where \(C'=\operatorname{diag}(\Pi c)\). The two coefficients
of \(Z_1\) are uniquely determined by its distinct
clocks \(a,1\) and nonzero scores \(\omega,b_T\).
The notation \(A_0\) without the superscript refers
only to the base matrix below.
The final tableau has
\[
                          A'=A_0+Z_0q_0+Z_1q_1,\qquad b'=b_0.   \tag{5}
\]
Both corrections respect strictness by their respective
supports. Their row sums are zero, so \(C'\) is its
actual clock diagonal. Notice \(r_J Z_0=0\) for
\(r_J=e_J^{\mathsf T}-e_m^{\mathsf T}\).
Also
\(b_0(C')^i Z_0=D_i\) for \(0\le i\le2\), by
(2) and the combined weight \(b_f(m)\) at \(m,J\).
Writing \(D'=\operatorname{diag}(\Pi d)\), condition
(2) gives \(b_0D'Z_0=\sum_j b_j\beta_j d_j\).

The two exact weighted rows of the actual shorter
matrix are
\[
 \begin{aligned}
  b'A'&=b'(I-C'),\\
  b'C'A'&=\tfrac12 b'(I-(C')^2)
                    +\tfrac12\omega(1-a)^2r_J .                \tag{6}
 \end{aligned}
\]
Here is the direct matrix verification. Since \(P\)
and \(R\) commute with \(C\), on the full copy image
in (3) alignment gives
\[
 \begin{split}
 b_0A_0\Pi
    &=bPAP=bY P-bRAP,\\
 b_0C'A_0\Pi
    &=bCPAP=\tfrac12 b(I-C^2)P-bCRA P .
 \end{split}
\]
The second identity uses the actual
\(bCA=\tfrac12 b(I-C^2)-h/2\) and \(hP=0\).
Equation (1) determines \(bRAP\) and \(bCRAP\):
after applying to a copied column they are
\(A_0^{\rm mom}q_1+D_0q_0\) and
\(A_1^{\rm mom}q_1+D_1q_0\), respectively.
Thus the first base row differs from
\(b_0(I-C')-A_0^{\rm mom}q_1-D_0q_0\) only by
a multiple of \(r_J\). Its coefficient is zero:
on the actual helper axis it is
\(b_T\tau-\omega(1-a)=0\).
The second base row differs from
\(b_0(I-(C')^2)/2-A_1^{\rm mom}q_1-D_1q_0\)
by a multiple of the same \(r_J\). On the helper
axis the difference is
\(b_T\tau-\omega(1-a^2)/2=\omega(1-a)^2/2\).
Indeed the only base outgoing helper tap is
into the actual unit terminal. Finally (4)–(5)
restore both correction rows with exactly the
stated coefficients, proving (6) for the actual
new matrix.

## 2. The actual grade windows, including every branching split

For all rooted vectors through grade \(k\) the new
ones are exactly their copies under \(\Pi\).
At a true unary extension the child has grade at
most \(k-1\), so \(P\) acts identically there and
both new row functions kill it. A rooted sum is
an entrywise product and \(\Pi\) copies coordinates,
so induction is exact. In particular the actual new
degree-two discrepancy is \(\Pi d\), because \(k\ge2\).

At grade \(k+1\), if the original vector \(x\) is
a unary root on true grade-\(k\) child \(u\), put
\(t_x=s(C-aI)u\), and otherwise put \(t_x=0\).
Then the actual residual and the new vector are
\[
                R x=t_x\sum_{j\in I}\beta_j e_j,\qquad
                x'=\Pi x+Z_0t_x .                              \tag{7}
\]
For unary roots this follows from (1) since
\(P u=u,\ su=0\) and \(q_1\Pi u=0\).
For branching roots every nontrivial product uses
factors of grade at most \(k\), with literal equal
reads at each omitted comparison. Both statements
in (7) then hold with zero correction.

Consequently the weighted evaluations of \(x'\)
and \(x\) against every true profile of grade at
most two agree: such old profiles are in the span
of \(\mathbf1,c,c^2,d\), and their counterparts
are copied exactly. For any of these diagonal
marks, \(P\) and \(\Pi\) commute with the actual
marked reads because of equal earlier degree-two
profiles. The difference from \(b_0\Pi\) is
\(b\) applied to the marked residual in (7);
the three scalar-clock moments and the \(d\) moment
of \(Z_0\) match this exactly by (2)–(4).
Also \(r_J x'=0\) for every true grade-\((k+1)\)
profile, from the copy and \(r_JZ_0=0\).

At grade \(k+2\), both ordinary elementary weights
and their **clock-marked** versions agree.
For a branch split with both factors at most
grade \(k\), the copied factors are exact and the
original comparison reads of the product, even
after a clock mark, are zero. Otherwise a factor
of grade \(k+1\) is multiplied by a clock, and
(7) already matches it against both \(c,c^2\).
For a true unary root on a grade-\((k+1)\) child,
ordinary weights agree by the two actual alignment
identities and the matching of weight and clock
mark at this child. Clock-marked unary weights
agree by (6): the actual new \(r_J\)-term is zero
on this child, and the original \(h\)-term is
zero on its actual \(E_{k+1}\). The two remaining
polynomial rows \((1-C^2)/2\) have matched values
by (7). This pays the genuine grade-\((k+2)\)
clock-marked outputs without claiming vector
equality there.

At grade \(k+3\), a unary root is covered by actual
alignment and the ordinary and clock-marked matches
at grade \(k+2\). A nontrivial rooted product splits
into factors at most \(k\), or has a grade-\((k+1)\)
factor multiplied by a true degree-two factor,
or has a grade-\((k+2)\) factor multiplied by the
clock. The first split has exact copied factors
and equal old comparison reads; the second is
precisely the four marked tests in (7); the third
is the just-proved clock-marked grade-\((k+2)\)
equality. Two factors exceeding \(k\) cannot occur
because \(k\ge2\). A grade-zero factor is simply
the constant. These exhaust every true rooted tree
through grade \(k+3\).

**Zero genuine first residual.** If \(s(C-aI)\)
kills \(E_k\), the scalar \(t_x\) in (7) is zero
on every true degree-\((k+1)\) unary child, so all
grade-\((k+1)\) numerical vectors are copied exactly.
In this case choose \(Z_0\) on \(J,T\) alone,
solving \(b_0 Z_0=D_0,\ b_0 C'Z_0=D_1\) there,
just as for \(Z_1\). The two exact row identities
(6) require only these first two moments of \(Z_0\)
and still hold. The actual \(r_J x'\) in the
grade-\((k+1)\) unary test is zero because the
child is copied, irrespective of \(r_J Z_0\).
There is no numerical first residual to pay
against a degree-two factor or against \(c^2\),
so the square and \(d\) hypotheses are not needed.
The final two grade windows follow exactly as above.

Thus the new strict tableau preserves all
elementary weights through order \(k+4\).
There is no order or rank assertion beyond those
windows and no native Lean claim.
