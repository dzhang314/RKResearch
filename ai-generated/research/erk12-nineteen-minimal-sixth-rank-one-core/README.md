# A one-dimensional real ERK12 minimal-sixth core must be the uniform quadratic-defect mask

**Result.** In a real strict width-nineteen tableau of ordinary
rooted order twelve with \(f_5=5,f_6=6\), suppose its maximal
clock-invariant forward pure core \(U\) has dimension one
(\(r=4\)). Then the true quadratic defect \(d=Ac-c^2/2\)
must span \(U\), and all its nonzero reads equal \(d_2\)
at the single numerical clock \(c_2\). This is a genuine
uniform mask with zero total ordinary weight, not asserted
to consist of zero weights. The actual \(v=Ad\in F_3\)
vanishes on that mask and has \(v_3\ne0\). Its head
coefficient can be affine. When a full normalized
head is already genuine in \(F_3\), it admits a
polynomial fit of degree at most four (at most
three if \(f_3=3\)); such a fit cannot have degree
at most one, and if its degree is at most three
its constant is nonzero. These deductions require
no alignment, backward rank, or weight-sign assumption.
The unrestricted real interval stays **19–21**.

Use actual grade (rooted size minus one), \(C\) the actual
diagonal clock, \(P_j\) the scalar polynomial rooms, and
\(JQ(X)=\int_0^X Q\). The
[minimal-sixth ingress](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
gives \(F_5=U+wP_3,F_6=U+wP_4\) with at least six
effective head labels modulo \(U\). Every single-clock
genuine \(F_6\) pure is already in \(U\), since its
degree-at-most-four head coefficient would need at least
five other distinct roots. The one-dimensional \(U\)
is supported at one numerical clock \(\theta\); choose
a nonzero actual \(u\in U\).
As usual \(d_2=-c_2^2/2\ne0\):
otherwise original row 2 is the literal origin copy
and full ordinary deletion contradicts the real width
floor. No assumption is made on the weights at \(u\).

## 1. The branch \(d\notin U\) gives a genuine quadratic fit

The actual \(d,Cd,C^2d,C^3d\in F_5\) force the polynomial
head coefficient of \(d\) to be constant. Indeed
successive shift comparisons raise degree by one and
agree on at least six effective labels; the representative
degrees in \(F_5\) are at most three. Thus \(d\notin U\)
permits replacing the head by the actual \(d\):
\[
                  F_5=U+dP_3,\qquad F_6=U+dP_4 .
\]
The same comparison with \(CF_4\subset F_5\) gives
\(F_4\subset U+dP_2\); it contains \(dP_2\) by genuine
clock marks, and these marks are independent modulo \(U\).
Hence \(f_4=3\) or 4, with respectively
\(F_4=dP_2\) or \(F_4=U+dP_2\).
Apply this to the genuine square \(d^2\in F_4\):
\[
                 d^2-dG(c)=\beta u,\qquad G\in P_2 .
\]
Here \(G\ne0\) because there are nonzero effective
\(d\) reads outside \(\theta\). Away from the support
of \(u\) this gives \(d_i=0\) or \(G(c_i)\).
Put \(g=G(c)-d\), with true grade two and model \(G\).

At \(f_4=3\), \(\beta=0\). There is a first off-\(\theta\)
nonzero-clock \(d\)-dormant mismatch \(x\), for if there
were no such row then \(g\) would be supported only at
\(0,\theta\), and its actual product with the model
\(X(X-\theta)^2G\) would contradict the strict positive
ordinary integral \(\int_0^1 X(X-\theta)^2G^2\).
This receiving row is truly \(F_6\)-silent.
If no nonzero \(\theta\) discrepancy precedes it, the
three actual inputs \(C^k g,\ k=1,2,3\), vanish on
the strict prefix and their true grade-six advances
give three zero primitives \(J[X^kG](x)=0\).
This contradicts \(\int_0^x XG^2>0\) by rescaling.
Otherwise at the first preceding \(\theta\) discrepancy
the actual \(Cg\) vanishes on its strict predecessors.
Its advance has grade four and is exact there because
\(d=0\) on that row and \(F_4=dP_2\).
This gives \(J[XG](\theta)=0\).
The two actual inputs \(C^k(C-\theta I)g\), \(k=1,2\),
clear all earlier peers at \(x\). Their true primitives
at \(x\) give precisely the remaining two rows of
the
[positive two-end determinant](../erk12-nineteen-minimal-sixth-zero-core/README.md#2-actual-causal-entrances-and-the-ordered-field-scalar-test).
That determinant is nonzero for any nonzero
\(\theta/x\); this excludes the \(f_4=3\) branch.

## 2. Rank four: the first actual failure to clear by the real core

At \(f_4=4\) we have \(u\in F_4\). Thus \(du\) really is
a grade-six localized pure, hence \(du=q u\) for some
scalar \(q\). In particular \(d_i=q\) on the support of
\(u\). If \(\beta\ne0\), the square relation shows that
\(u_i=q(q-G(\theta))/\beta\) is constant on its nonzero
support. Hence the constant \(g\)-read there can be
cleared by one genuine \(U\) correction. Outside that
support \(g\) can be nonzero only where \(d=0\).
If instead \(\beta=0\), \(d=0\) or \(G(c)\) everywhere.
Either \(q=G(\theta)\), so \(g=0\) on \(\operatorname{supp}u\),
or \(q=0\) and \(G(\theta)\ne0\), in which case
\(\operatorname{supp}u\) is entirely in the \(d\)-dormant
part of the \(\theta\) fibre. These cases also cover
\(\theta=0\); origin-clock terms are killed by the first
mark used below.

Take the earliest original prefix ending at index \(i\)
on which the actual vector \(Cg\) is not in the restriction
of \(U\). This must happen, as its nonzero scalar model
\(XG\) cannot be matched globally by a pure in grade four
by real scalar separation. Some actual \(h\in U\) matches
\(Cg\) on the strict predecessors \(1,\ldots,i-1\).
There is a row \(\rho\) supported on the first \(i\) physical
positions, **at a single clock \(x\ne0\) and only on actual
\(d\)-dormant reads**, such that \(\rho U=0\) and
\(\rho\mathbf1=1\).
Here is the precise support argument. If a whole uniform
mask can be cleared (\(\beta\ne0\)), or the contrast
already vanishes on its support (\(\beta=0,q=G(\theta)\)),
the first failure occurs off that support where \(d=0\);
take the literal row. In the last case, \(\beta=0,q=0\)
and \(G(\theta)\ne0\), both \(Cg\) and \(U\) have zero
reads on the active \(d\)-part of the \(\theta\) fibre.
Any failure at \(\theta\) can therefore be detected on
its actual dormant coordinates alone. A row killing
the restricted \(U\) and not \(Cg\) exists by linear
separation. There \(Cg=xG(x)\mathbf1\), so \(xG(x)\ne0\)
and its constant read can be normalized to one. Off
\(\theta\) the literal argument again applies.

The three genuine inputs
\[
                  C^k g-C^{k-1}h,\qquad k=1,2,3
\]
have grades at most five since \(C^{k-1}h\in U\)
by actual invariance with a true grade-four lift.
They vanish on every strict predecessor of every
site in \(\rho\)'s support. Thus \(\rho\) kills their
actual \(A\)-advance by strictness. It also kills all
true \(F_6=U+dP_4\) because of the stated \(d\)-dormant
support and \(\rho U=0\). It follows that the three
primitive models have \(J[X^kG](x)=0\), since
\(\rho\mathbf1=1\) on a single clock. The positive
\(X\,dX\) square after rescaling forces \(G=0\),
a contradiction. No higher-grade local correction
or fitted numerical stage weight is used. This
finishes every \(d\notin U\) branch.

## 3. The remaining literal quadratic mask and genuine fit

Now \(U=\mathbb R d\). The true localized \(d^2\)
belongs to \(U\), and evaluating at original 2
gives \(d^2=d_2d\).
Thus \(d=d_2\mathbf1_T\) on an actual support set
\(T\) at clock \(\theta=c_2\ne0\); ordinary \(bd=0\)
gives exactly zero pool \(\sum_{i\in T}b_i=0\).
Physical row 3 is not in that mask: if \(d_3=d_2\),
then \(c_3=\theta\) and its exact quadratic gives
\(A_{32}=0\), so it is a literal duplicate of row 2.
Nor can \(c_3=0\): then \(d_3=0\) and the same true
quadratic would make it literally duplicate origin.
Hence \(d_3=0,c_3\ne0,A_{32}c_2=c_3^2/2\ne0\);
the actual \(v=Ad\in F_3\) has \(v_3\ne0\), off \(U\).
The product \(dv\) is genuine grade five, localized
at \(\theta\), and in \(U\). Its row-2 read is zero
by strictness of \(Ad\), so the product is zero.
In particular \(v=0\) on the entire dirty mask.
This localization uses true \(F_6\), not \(W\), and
does not drop any raw or living clock peer.

For a canonical \(F_5,F_6\) head \(w\), the same true
degree comparison gives \(v=u_0+wR(c)\), \(R\in P_1\),
with \(R\ne0\). It does not force \(R\) to be constant.
Without choosing a gauge for \(w\), the true
\(v^2\in F_6=U+wP_4\) gives \(v^2=wS_4(c)\) off the
mask, so \(v=S_4(c)/R(c)\) at every off-mask nonzero
\(v\)-read. The affine case at \(f_3=2\) is retained;
we do not assume its coefficient's root is absent
from the actual canonical head.

## 4. The conditional full-head fit

If \(f_3=3\), the true head degree bound gives
\(F_3=U+wP_1\), so \(w,Cw\) are both genuine through
grade three. The genuine \(dw\in F_5\) is localized
and belongs to \(U\), hence \(w\) is constant on
the dirty mask and can be gauged to zero there.
This shift by \(U\) keeps both \(w,Cw\) genuine.
If instead \(R\) is a nonzero constant, simply
choose \(w=v\), already genuine in \(F_3\) and
zero on the mask. In either case \(F_6=U+wP_4\)
and \(w^2=wP(c)\) for some \(P\in P_4\):
the \(U\) part is zero by reading the mask.
Thus \(P\) is nonzero and fits on all actual
nonzero \(w\). When \(f_3=3\), the same true
\(w(Cw)\in F_6\) and the comparison of its
polynomial coefficient with \(XP\) on at least
six distinct head labels give \(\deg P\le3\).

Let \(g_0=P(c)-w\) cleared on the entire dirty mask
by a multiple of actual \(d\). Its true model is
\(P\); the mask correction is a genuine grade-two
pure. If \(P(0)=0\) and \(\deg P\le3\), \(g_0\)
vanishes at every zero clock, and its nonzero model
forces a genuine first off-mask, off-head mismatch
at some \(x\ne0\). The \(k=0,1,2\) marked contrasts
have grades at most five and clear all strict
predecessors. Their advances are exact at \(x\),
since \(F_6\) is silent there. Their three zero
primitives give a positive contradiction for
\(P=XQ,\ \deg Q\le2\), by the square \(XQ^2\)
on the interval from 0 to \(x\) after rescaling.
If \(P(0)\ne0\) and \(\deg P\le1\), use instead
\(Cg_0,C^2g_0\); they likewise cost at most five,
and the first nonzero marked mismatch gives
the positive square \(XP^2\) by the two
primitive moments. Neither statement silently
assumes \(w\) is a grade-two pure or pays a
third mark on a grade-three head.

Thus the rank-one reduction has three precise
forward residual descriptions: \(f_3=3\) with
a fitted quadratic or cubic having nonzero
constant; \(f_3=2\) and nonzero constant
coefficient \(R\) with that same lower option
or a quartic fit; \(f_3=2\) and nonconstant
affine \(R\), for which only the displayed
rational fit is asserted. Further backward
hypotheses are separate.

[RankOneForwardBudget.lean](RankOneForwardBudget.lean)
checks the genuine product and first-failure grade
budgets on all supported stock Lean releases.
The real tableau argument is written, and the
only reused scalar determinant is the published
positive two-end check linked above.
