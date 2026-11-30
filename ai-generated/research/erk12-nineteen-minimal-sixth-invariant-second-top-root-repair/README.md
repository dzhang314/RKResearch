# Exact top-root repairs remove the entirely-unit invariant second adjoint in ERK12

**Result.** At real strict width nineteen and ordinary
rooted order twelve, the \(f_5=5,f_6=6,\ r=2,f_4=4\),
nonaligned minimum invariant-second chart is impossible
if its actual rank-two \(K=L_2\) is supported entirely
at unit. This includes **nonstationary** \(KA\not\subset K\):
no same-phase late stage, zero weight, or grade-eleven
pair agreement is needed. More generally the first-residual
deletion can be repaired whenever \(K^\perp\) is an actual
coordinatewise algebra and either the residual is a clock
eigenrow with a later living stage, or there are two
distinct-clock living stages strictly after its support.
The latter is a separate chronology guard, not an
unrestricted two-label theorem. The real interval remains
**19–21**.

Use true grade equal to rooted size minus one,
\(Y=I-C\), \(\Phi(t)\) for the actual Butcher weight
vector, and \(\ell=bA-bY\).
For the two-head entirely-unit chart, the
[real invariant-second unit proof](../erk12-nineteen-minimal-sixth-invariant-second-stationary-complete/README.md#1-the-literal-terminal-is-a-free-comparison-coordinate-at-unit)
identifies the blocked marker with the literal terminal,
whose ordinary weight is nonzero and whose \(\ell\)-read
is zero. It also proves that \(K^\perp\) is a genuine
coordinatewise algebra using local grade-four products
on \(\operatorname{supp}K\). Both assertions there are
independent of \(KA\subseteq K\). We will apply the
eigenrow repair, since \(\ell C=\ell\).

## 1. What a single exact rank-one reconstruction loses at the top grade

Consider any tableau in the stated real order with
\(\ell\ne0\), \(K=L_2\) and \(K^\perp\) a coordinatewise
algebra. The true adjoint grades give
\[
 \ell E_{10}=0,\quad K E_9=0,\quad
 \ell A,\ell C\in K,\quad (\ell C A)E_8=0 .
\]
The last identity follows also directly from
\(A E_8\subseteq E_9\). Let \(j\) be the latest original
physical position with \(\ell_j\ne0\), let \(\pi\) delete
this one coordinate, and let \(S\) reconstruct it from
the actual equation \(\ell z=0\).
All of its donors are earlier than \(j\) by definition.
Hence \(A_0=\pi A S\) is strict and it uses the copied
constant \(S\mathbf1=\mathbf1\), since \(\ell\mathbf1=0\).
Its clock is the original retained clock \(\pi c\);
no arbitrary clock-equivariance of \(S\) is needed.
Use \(\bar b=bS\) and denote retained clock operators
by \(\bar C,\bar Y\).
Every later original coordinate \(q>j\) has literal
\(S e_{\pi q}=e_q\), with
\(\bar b_q=b_q\).

The exact right inverse \(S\pi\) fixes every genuine
vector through grade ten.
Inducting on trees using strict restriction and
the exact child copies shows \(\Phi_0(t)=\pi\Phi(t)\)
for all stages through grade eleven.
In grade eleven its elementary weight deficit is therefore
\[
 b\Phi(t)-\bar b\Phi_0(t)
             =\lambda\,\ell\Phi(t),\qquad
                        \lambda=b_j/\ell_j.                  \tag{1}
\]
Indeed \(I-S\pi\) has only the \(j\)-th output
and there equals \(\ell/\ell_j\). No defect occurs
at any lower grade. Recall
\(\Phi(t)=\prod_k A\Phi(t_k)\), with root factor
grades summing to the grade of \(t\).
At grade eleven the only possibilities in which (1)
can be nonzero are:
* a unary root with child of grade ten, giving
  \(\lambda\ell A\Phi(t_1)\);
* a grade-ten factor and exactly one grade-one
  leaf factor, giving
  \(\lambda\ell C A\Phi(t_1)\) with \(t_1\) of grade nine.

If every factor has grade at most nine, each is a
genuine rooted unary extension through grade nine;
their product belongs to the actual \(K^\perp\)
algebra, so \(\ell\) kills it. This uses no
\(A\)-invariance of that algebra.

## 2. The eigenrow repair needs only one later living stage

If \(\ell C=\eta\ell\), the second case above contributes
zero, by genuine \(\ell E_{10}=0\).
Let \(s>j\) be a later physical stage with \(b_s\ne0\).
Modify a single retained row of \(A_0\), namely \(s\),
by adding
\[
                         \frac{\lambda}{b_s}(\ell A)S.        \tag{2}
\]
This row correction has support wholly before \(s\)
because \(\ell A\) is supported strictly before \(j\),
and deleted-coordinate reconstruction only copies from
earlier coordinates. It has zero row sum since
\(\ell A\in K\) kills the true constant.
Every stage vector through grade ten is unchanged:
children in every such advance have grade at most nine,
and the true \(\ell A\) annihilates them after exact
reconstruction. Consequently nonunary grade-eleven
vectors are unchanged (their factors have grade at
most ten).
At a grade-eleven unary root the actual difference
in the terminally repaired elementary weight is exactly
\[
                     b_s\frac{\lambda}{b_s}
                              (\ell A) S\pi\Phi(t_1)
                          =\lambda\ell A\Phi(t_1),
\]
since its actual grade-ten child still reconstructs.
This supplies precisely (1), with no further conditions.
Thus (2) yields an ordinary strict tableau one stage
shorter and preserving exact order through twelve.

In the entirely-unit chart take \(s=19\).
The actual original terminal has \(b_{19}\ne0\)
by the real width-eighteen floor and lies after \(j\)
as proved in the cited unit ingress.
Thus the repaired ordinary tableau has eighteen stages,
contradiction. This does not use \(\ell A=0\),
\(\ell A^2\in K\), or equality of any last phase.

## 3. Two later distinct living clocks also repair the mixed root

This independent extension does not assume the eigenrow
condition. Suppose that two later indices \(q,s>j\) have
nonzero original weights and different numerical clocks.
Their reconstruction is literal and their retained
ordinary weights equal the originals.
Choose a reduced column \(d\) supported on those two
coordinates so that
\[
                    \bar b\,d=0,\qquad \bar b\,\bar C\,d=\lambda .
\]
The coefficient matrix has determinant
\(b_q b_s(c_s-c_q)\ne0\).
Write \(Q=(\ell C A)S\) and \(R=(\ell A+\ell C)S\).
They are both supported strictly before the later two
receivers: original \(\ell,\ell C\) are supported through
\(j\), original \(A\)-advances move left, and \(S\)
copies the \(j\)-read only from earlier stages.
Thus \(Qd=Rd=0\). Also \(Q\mathbf1=R\mathbf1=0\)
by their true grades.
Make the two strict edits
\[
             A_2=A_0+d Q+
                        e_{\pi s}\frac{\lambda}{b_s}R .       \tag{3}
\]
Here \(Q\) kills original grade eight, \(R\) kills
original grade nine. Both preserve \(c\).
All stage vectors through grade nine are unchanged.
At grade ten the only possible change is at a unary
root \(q'=[u]\) with child of grade nine. It is
\(d Q\pi\Phi(u)\). Equivalently, for **every**
grade-ten tree \(q'\) the change is \(d \alpha(q')\),
where
\[
                      \alpha(q')=(\ell C)\Phi(q').
\]
For a unary root this is exactly the advance identity.
For any nonunary grade-ten root all factors are of
grade at most nine and belong to the \(K^\perp\)
algebra, so \(\alpha=0\).
The new elementary weights through grade ten are
unchanged because \(\bar b d=0\).

At a grade-eleven mixed root with a grade-ten factor
and a leaf, (3) supplies
\(\bar b\bar C d\,\alpha=\lambda\alpha\) from the
altered factor, exactly its deficit (1).
All other nonunary roots are unaffected.
For a grade-eleven unary root with true child \(q'\),
the \(dQ\) term directly on its child has ordinary
read zero by \(\bar b d=0\), even on the modified
child. The indirect term from advancing \(d\alpha(q')\)
by \(A_0\) has read \(-\lambda\alpha(q')\).
To verify that sign without commuting \(S\) with \(C\),
use the exact rank-one deficit and the later support:
\[
 \begin{split}
 \bar b A_0 d
   &=b S\pi A S d=(b-\lambda\ell) A S d\\
   &=(bY+\ell-\lambda\ell A) S d
      =bY S d
      =\bar b\bar Y d
      =-\lambda .
 \end{split}
\]
The \(\ell,\ell A\) terms vanish since \(Sd\) is literal
on the two selected later indices.
Finally the row at \(s\) supplies
\(\lambda R\pi\Phi(q')=\lambda(\ell A+\ell C)\Phi(q')\);
there is no extra input term \(R d\,\alpha\).
Thus the combined net change is
\(\lambda\ell A\Phi(q')\), precisely its unary deficit.
This proves true ordinary order on the shortened
strict tableau, not just on its scalar moments.
It need not apply when the last support is terminal,
or when there is only one later scored clock.

[TopRootRepair.lean](TopRootRepair.lean)
checks the grade split, the two-target exact scalar
balance, and the unary cancellation on stock Lean.
The discrete root transfer and real tableau deduction
are written.
