# Exact two-clock repairs for the minimum invariant second ERK12 adjoint

**Result.** Work at real strict width nineteen, ordinary rooted
order twelve, \(f_5=5,f_6=6,\ r=2,f_4=4\), nonalignment and
clock-invariant \(K=L_2\) with minimum \(\dim L_5=5\). Suppose
the nonzero first residual \(\ell=bA-b(I-C)\) has exactly two
active numerical clocks. All such tableaux are excluded if
neither clock is unit, if the blocked unit marker is literal,
if the compressed \(W/K\) has no nonzero localized row, or if
the original \(E_6\) reads are constant on the support of the
unit part of \(K\). No \(KA\subseteq K\) assumption is made.
After the
[single-clock exclusion](../erk12-nineteen-minimal-sixth-invariant-second-eigenrow-complete/README.md),
the only remaining case of this minimum invariant-second
two-head chart has **one unit \(\ell\)-clock, a nonliteral
blocked unit marker, a localized accessory at unit, and four
unit \(K\)-support coordinates with nonconstant \(E_6\) reads**.
Other forward/backward ranks and the overall **19–21** interval
are unchanged.

Use grade equal to rooted size minus one, actual \(Y=I-C\),
ordinary row \(b\) and numerical Butcher weight vectors \(\Phi(t)\).
The known [blocked chronology](../erk12-nineteen-minimal-sixth-backward-surplus/README.md#3-blocked-rank-five-accessory-a-true-early-dense-decoder)
leaves an actual reconstructed unit column \(T=S_K e_i\)
with \(AT=0\) and \(bT\ne0\), where \(S_K\) is exact
earliest-coordinate reconstruction of the genuine \(K^\perp\).
It also gives \(K\) of rank two. In the present two-clock
case \(K=\ell P_1\), spanned by the two localized parts of
\(\ell\). The compressed \(W/K\) has at most one independent
localized row, which can only be at unit and then reads \(T\)
nonzero. The proof is the
[local image argument](../erk12-nineteen-minimal-sixth-invariant-second-product-fold/README.md#1-local-actual-grade-four-fills-the-comparison-except-at-one-possible-unit-fibre),
using the true six-label lower bound for the other backward
direction and the nonzero accessory read. In particular all
nonunit fibres of \(K^\perp\) are coordinatewise algebras by
the actual \(E_4=E_6\) local image and paid grade-eight
products. These facts do not require \(KA\subseteq K\).

Below the exact product premise is that for any rooted
factorization at total grade at most eleven with each factor
through grade nine, its actual pointwise product is killed
by \(K\). This holds if \(K^\perp\) is an algebra. It also
holds if that is true off unit and all actual \(E_6\)
reads on the unit \(K\)-support are constant:
each factor comes from \(E_9\subset K^\perp\), and
on the unit support all but at most one factor have
grade at most six and hence are constant there.
We never use full algebra closure where only this paid
root-product statement holds.

## 1. A mixed two-target repair with a free lower-grade weight

We first give an exact rank-one deletion lemma.
Use an actual nonzero two-clock row \(\ell=u+w\),
with \(u,w\) its localized parts at distinct
clocks \(c_u,c_w\).
Its assumptions are numerical and graded, not a
renaming of the actual backward generators after a change:
\[
 \begin{gathered}
  K=\langle u,w\rangle,\qquad K E_9=0,\qquad
  \ell E_{10}=0,\qquad bA-bY\in\mathbb R\ell,\\
  \ell A\in K,\qquad K\text{ has the preceding paid product premise}.
 \end{gathered}
\]
Let \(p=\max\operatorname{supp}u\) and
\(j=\max\operatorname{supp}w\) with \(p<j\).
Strictness and the disjoint clock supports give
\(\ell A=\gamma u\), since its \(j\)-read is zero.
Set \(\delta=c_u-c_w\ne0\).
Delete \(j\) by the exact rank-one reconstruction \(S\) of
\(\ker\ell\) from the retained coordinate restriction \(\pi\).
Then \(A_0=\pi A S\) is strict, \(\bar b=bS\), and
\(\bar c=\pi c\). Every rooted numerical vector through
grade ten reconstructs; thus all retained grade-eleven
vectors are still exactly \(\pi\Phi(t)\).
Set \(\lambda=b_j/\ell_j\).
By the one-coordinate reconstruction formula, the sole
ordinary deficit at grade eleven is \(\lambda\ell\Phi(t)\).
For root factors all through grade nine this is zero by
the product premise. The possible other top roots are
unary, with read \(\lambda\gamma u\) on the grade-ten
child, or one grade-ten factor times the grade-one clock
factor, giving \(\lambda\delta u\) on that factor
because \((\ell C)|_{E_{10}}=\delta u|_{E_{10}}\).

Let \(s\) be an inert stage of \(A_0\) with
\(\bar b_s\ne0,\ \bar c_s\ne c_u\).
It can be moved to the end of the strict comparison,
since its column is zero. We use the permuted
retained comparison and reconstruction below.
Write \(U=uS,\ Q=(u A)S\).
The row \(U\) is the literal retained \(u\), since \(u_j=0\).
It has support through \(p\), and \(Q\) is strictly
before \(p\): the original \(uA\) has this support and
its read at the deleted \(j\) is zero. Moving \(s\)
to the end preserves this support of \(Q\): from
\(A_0 e_s=0\) we have \(A S e_s\) supported just at \(j\),
so \(Q e_s=0\). Also \(Ue_s=0\) by the distinct target
clock. Assume \(s\) is not the \(p\) coordinate, as is
automatic from its clock.

Choose a real \(\eta\) with
\(b^\eta_p=\bar b_p+\eta U_p\ne0\), where
\(b^\eta=\bar b+\eta U\).
Then \(b^\eta_s=\bar b_s\ne0\). Choose \(d\) supported
just on \(p,s\) so that
\[
               b^\eta d=-\eta,\qquad
               b^\eta\bar C d=\lambda\delta-\eta c_u .
\]
This is an exact two-by-two solve with nonzero determinant
\(b^\eta_p b^\eta_s(c_s-c_u)\).
Apply the strict corrections
\[
  A_1=A_0+d Q + e_s\,\frac{\zeta}{b^\eta_s}U,
             \qquad \zeta=\lambda(\gamma+\delta)+\eta(1-c_u).
                                                               \tag{1}
\]
Here \(Q\) kills the genuine \(E_8\) inputs by
\(u\in K\) and \(A E_8\subset E_9\); \(U\) kills \(E_9\).
Both corrections preserve the row sum and introduce no
unpaid rooted grade.

For each grade-ten tree \(q\), the correction to its
retained stage vector is \(d\,\alpha(q)\), with
\(\alpha(q)=u\Phi(q)\). In a unary root this follows
from \(Q\) on the exact grade-nine child. In a nonunary
root it is zero, since every factor is through grade nine
and the product premise kills \(u\).
The weight change \(\eta u\Phi(q)\) cancels
\(b^\eta d\,\alpha(q)\) exactly.
Every lower stage and weight is unchanged through grade nine.
At a grade-eleven mixed root, the original elementary
deficit \(\lambda\delta\alpha\) is restored by the
weight change \(\eta c_u\alpha\) plus
\(b^\eta\bar C d\,\alpha\).
All other nonunary roots are unaffected, using
the product premise for the direct weight shift also.

For the unary root with child \(q\) of grade ten,
write \(\rho=Ud\). The direct \(dQ\) read is
\(-\eta\,uA\Phi(q)\) because \(Qd=0\) by strictness.
This cancels the standalone change in top weights
\(\eta u\Phi([q])\), since \(u S\pi=u\).
The additional advance of \(d\alpha(q)\) from the
child contributes \((b^\eta A_0d)\alpha(q)\).
The rank-one reconstruction gives the exact identities
\[
        \bar b A_0=\bar b\bar Y
                      -\lambda(\ell A+\ell C)S,\qquad
        (\ell A+\ell C)S=(\gamma+\delta)U .
\]
Indeed \(b S\pi=b-\lambda\ell\) and
\(bY S-\bar b\bar Y=-\lambda(\ell C)S\).
The latter follows at each retained coordinate from the
substitution of the deleted coefficient at clock \(c_w\);
it does not assume \(S\) commutes with the clock.
Since \(U\) is supported at \(c_u\), \(Qd=0\), and
\(b^\eta A_0=\bar b A_0+\eta Q\),
\[
 \begin{split}
 b^\eta A_0 d
    &= -\lambda\delta-\eta(1-c_u)(1+\rho)
                        -\lambda(\gamma+\delta)\rho\\
    &= \lambda\gamma-\zeta(1+\rho).
 \end{split}
\]
The final correction in (1) on the modified grade-ten
child adds \(\zeta(1+\rho)\alpha(q)\); no division by
\(1+\rho\) is needed. Thus the remaining unary correction is
\(\lambda\gamma\alpha(q)\), exactly the original deficit.
This proves exact order twelve on the shortened strict
ordinary tableau even when the initial weight at \(p\)
or the transported \(1+\rho\) vanishes.

## 2. Put the nonunit group earlier without weakening true order

Suppose first that the earlier support group \(u\) is
nonunit. The actual reconstruction \(S_K\) of \(T\)
is literal if \(K\) has no unit part or if its
representative is outside the unit constraint support.
Otherwise the sole omitted unit coordinate is the last
support of the unit \(K\)-row, which is the **later**
group \(w\) here. In the rank-one deletion of \(j\) via
\(\ell\), the retained representative of \(T\) is also
literal in the reduced chart: \(S e_{\pi i}=T\),
since the extra copied read lies at \(j\) and uses
the very same unit constraint ratio.
Thus \(A_0 e_{\pi i}=\pi AT=0\) and its weight is
\(bT\ne0\). The unit is a suitable inert target \(s\)
for §1, whose earlier clock \(c_u\) is nonunit.

Now suppose the earlier support group \(u\) is unit.
We earn a genuinely equivalent order-twelve tableau in
which the unit support ends last instead.
In the original width-nineteen tableau clear the \(p\)-th
column by the strict update \(A\mapsto A+d_0 u\),
where \(d_0=-A e_p/u_p\).
It is strict since \(d_0\) is supported after \(p\)
and \(u\) through \(p\). It fixes the constant and all
actual rooted stage vectors through grade ten using
\(u E_9=0\). At grade eleven only unary outputs can
change, by \(d_0 u\) on the actual grade-ten child.
Here \(b d_0=-1\): \(p\) is unit, so the original
\(bA e_p=\ell_p=u_p\).
Also \(\ell d_0=-\gamma\) by the true \(\ell A=\gamma u\).
This leaves the actual first residual \(w\) and gives
zero advance of the original test row \(\ell\).

If \(T\) is literal, its coordinate remains inert,
since the update uses \(uT=0\).
If \(T\) is nonliteral, it is \(e_i+a e_p\) because the
unit \(K\)-constraint has rank one and all other clock
fibres copy separately. Both \(e_i,e_p\) are now inert:
their combination remains inert by \(uT=0\), and
the \(p\)-column was cleared. At least one of
\(b_i,b_p\) is nonzero since \(bT\ne0\).
Move a chosen inert living unit \(s\) to the end
and add \(-w/b_s\) to its actual row.
Use the literal \(T\) if available; otherwise use
\(p\) when \(b_p\ne0\), or \(i\) when \(b_p=0\).
Moving an inert actual stage preserves strictness and
all rooted weights under permutation; adding this row
is strict since \(w\) is nonunit.
It does not restore the cleared \(p\)-column or other
inert unit columns, since \(w\) vanishes there.
It also fixes actual rooted vectors through grade ten.
On unary top outputs, the combined weight change of
both edits is \(-u-w\) on the original grade-ten child,
zero by \(\ell E_{10}=0\). Nonunary outputs are
unchanged as before. Thus actual order twelve is preserved.
The new actual \(bA-bY=0\), and the advancing old test
row is a multiple of \(w\) (from the added row and the
zero \(\ell A\) after clearing).
The old \(K,\ell\) still have their actual grade-nine
and grade-ten annihilations respectively, and the
product premise is preserved, since all root factors
through grade nine are numerically unchanged.

If \(b_p=0\), delete that inert zero-weight stage
directly, contradicting the real width-eighteen floor.
Otherwise move the inert \(p\) to the end of the old
test row's supports, after all nonunit coordinates.
Now the earlier support group is the nonunit one.
The literal inert \(T\), if present, survives the
rank-one deletion of \(p\); if not, the retained
\(i\)-read again lifts to \(T\) and has nonzero
ordinary score. The latter remains inert since
both original columns in \(T\) were inert after
the edits. This provides exactly the target used
in §1. That proof did not require identifying
the old test \(\ell\) with the new (zero) first
residual, only that the new residual be a multiple
of it and the explicit actual read grades hold.
Thus §1 again gives a strict ordinary width-eighteen
contradiction.

## 3. Exact extent of the paid product premise in this chart

If \(K\) has no unit part the whole comparison is
a product algebra by local grade-four lifts off unit.
If \(T\) is literal, its coordinate is outside the
support of \(K\), and every extra localized accessory
reads it nonzero. Therefore a unit-local \(W\)-row
supported on the unit \(K\)-support has no extra
component; the original grade-four projection to
that support fills its \(K\)-kernel and gives product
closure, as in the
[literal-terminal local product proof](../erk12-nineteen-minimal-sixth-invariant-second-stationary-complete/README.md#2-grade-four-local-reads-fill-the-entire-support-of-k).
If there is no localized accessory, local grade-four
images fill every corresponding full comparison fibre.
Finally constant \(E_6\) reads on the unit support
give the weaker paid root-product premise directly,
as explained before §1. In the exceptional one-unit
clock case, the actual unit support has size at most
four by the
[real isotropic support count](../erk12-nineteen-minimal-sixth-invariant-second-product-fold/README.md#3-the-exceptional-unit-support-bound);
on at most three it is automatically constant.
The four-coordinate variable-phase, nonliteral marker
case is the only one not discharged here.

[TwoLabelRepair.lean](TwoLabelRepair.lean) checks the exact
weighted cancellations, the crossing clock identity,
and true grade budgets on stock Lean. The actual rooted
quotient and phase-relocation argument are written.
